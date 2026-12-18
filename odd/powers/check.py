"""Compile proof modules using a local Lean 4.34.0 installation and built Mathlib."""
from pathlib import Path
import os,subprocess,sys,re,tempfile,hashlib,json,datetime
base = Path(__file__).resolve().parent
def source(mod):
    src=[d/(mod+'.lean') for d in (base,base.parent,base.parent/'review') if (d/(mod+'.lean')).exists()]
    if len(src)!=1:raise ValueError(mod)
    return src[0]
home = Path(os.environ.get('CUBE_TOOLCHAIN', Path.cwd()))
lean = Path(os.environ['CUBE_LEAN']).resolve()
math = Path(os.environ['CUBE_MATHLIB']).resolve()
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def build(mods,dst,checked,record='checked.json'):
    libs = [dst, math/'.lake/build/lib/lean']
    libs += [p/'.lake/build/lib/lean' for p in sorted((math/'.lake/packages').iterdir())]
    env = dict(os.environ, LEAN_NUM_THREADS='2', LEAN_PATH=os.pathsep.join(str(p) for p in libs if p.is_dir()))
    log = dict(time=datetime.datetime.now().astimezone().isoformat(),files={},
               lean=subprocess.check_output([lean,'--version'],text=True).strip(),
               mathlib='CUBE_MATHLIB', options=['-j2','-DwarningAsError=true'])
    def run_one(mod):
        p = source(mod)
        code = p.read_text(encoding='utf-8')
        proc=subprocess.run([lean,*log['options'],'-o',dst/(mod+'.olean'),p.name],
             cwd=p.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8')
        print(p.name,proc.returncode,flush=True)
        if proc.returncode:
            print(proc.stdout,flush=True)
            sys.exit(proc.returncode)
        reports=re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",proc.stdout,re.M)
        commands=re.findall(r'^#print axioms\s+(\S+)',code,re.M)
        if checked and (len(reports)!=len(commands) or (not commands and mod!='Question') or
              any(name!=q and not name.endswith('.'+q) for (name,_),q in zip(reports,commands)) or
              {a.strip() for _,axs in reports for a in axs.split(',') if a.strip()}-{'propext','Classical.choice','Quot.sound'} or
              re.search(r'\b(sorry|admit|unsafe|native_decide|axiom)\b',code,re.M)):
            raise SystemExit('Review '+p.name+'\n'+proc.stdout)
        log['files'][p.name]=dict(sha256=sha(p),checks=len(commands),output=proc.stdout)
    if checked:
        from concurrent.futures import ThreadPoolExecutor
        jobs = {}
        def gated(mod, deps):
            for dep in deps:
                jobs[dep].result()
            run_one(mod)
        with ThreadPoolExecutor(max_workers=1) as pool:
            for mod in mods:
                p=source(mod)
                deps=[name for name in re.findall(r'^import (\w+)',p.read_text(encoding='utf-8'),re.M) if name in mods]
                if not all(dep in jobs for dep in deps):
                    raise ValueError('module order: '+mod)
                jobs[mod]=pool.submit(gated,mod,deps)
            for job in jobs.values():
                job.result()
        log['files']={mod+'.lean':log['files'][mod+'.lean'] for mod in mods}
    else:
        for mod in mods:
            run_one(mod)
    if checked:
        print(sum(t['checks'] for t in log['files'].values()),'axiom reports')
        (base/record).write_text(json.dumps(log,indent=2,ensure_ascii=False)+'\n',encoding='utf-8')

def main():
    names=['Question','Amplification','Counts','Iid','TargetBounds','AllSigns','Probability',
           'Encode','Product','Scalar','Law','Unbounded','Seal','Joint']
    if set(names)!={p.stem for d in (base,base.parent) for p in d.glob('*.lean')}|{'Question','Seal'}:
        raise ValueError('review module list')
    checker=Path(os.environ.get('CUBE_CHECKER',lean.with_name('leanchecker'+lean.suffix)))
    from contextlib import nullcontext
    if len(sys.argv)>1:
        dest=Path(sys.argv[1]).resolve()
        dest.mkdir(parents=True)
    with (nullcontext(str(dest)) if len(sys.argv)>1 else tempfile.TemporaryDirectory()) as tmp:
        dst=Path(tmp)
        before={mod+'.lean':sha(source(mod)) for mod in names}
        build(names,dst,True,record=dst/'initial.json')
        check=json.loads((dst/'initial.json').read_bytes())
        libs=[dst, math/'.lake/build/lib/lean']
        libs+=[p/'.lake/build/lib/lean' for p in sorted((math/'.lake/packages').iterdir())]
        env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p) for p in libs if p.is_dir()),LEAN_NUM_THREADS='2')
        result=subprocess.run([checker,'-v',*names],cwd=tmp,env=env,encoding='utf8',
                              stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
        print(result.stdout,flush=True)
        if result.returncode or sorted(re.findall(r'^replaying (\S+)',result.stdout,re.M))!=sorted(names):
            raise ValueError('kernel replay discrepancy')
        check['kernel']=dict(checker=sha(checker),lean=sha(lean),output=result.stdout,exit=result.returncode)
        if before!={mod+'.lean':sha(source(mod)) for mod in names}:
            raise ValueError('input changed')
        check['objects']={p.name:sha(p) for p in dst.glob('*.olean')}
        check['runner']=sha(Path(__file__))
        (dst/'checked.json').write_text(json.dumps(check,indent=2,ensure_ascii=False)+'\n',encoding='utf8')
if __name__=='__main__': main()
