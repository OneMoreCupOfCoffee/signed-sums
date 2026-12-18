"""Re-export the combined theorem from the objects produced by powers/check.py."""
from pathlib import Path
from check import base,home,source,sha,lean,math
import json,os,subprocess,sys,re
obj=Path(sys.argv[1]).resolve()
out=Path(sys.argv[2]).resolve()
out.mkdir(parents=True)
def guard(p,msg):
    if not p:raise ValueError(msg)
def dump(name,data):
    (out/name).write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
ext='.exe' if os.name=='nt' else ''
exporter=home/'exporter/.lake/build/bin'/('lean4export'+ext)
nanoda=home/'nanoda/target/release'/('nanoda_bin'+ext)
receipt=json.loads((obj/'checked.json').read_bytes())
def verify():
    guard(sha(lean)==receipt['kernel']['lean'],'Lean compiler')
    guard(receipt['kernel']['exit']==0 and receipt['runner']==sha(base/'check.py'),'Lean replay')
    guard({p.name:sha(p) for p in obj.glob('*.olean')}==receipt['objects'],'objects')
    guard(set(receipt['objects'])=={Path(p).stem+'.olean' for p in receipt['files']},'modules')
    for p,r in receipt['files'].items():
        guard(sha(source(Path(p).stem))==r['sha256'],p)
verify()
tools=json.loads((base.parent/'review/tools.json').read_bytes())
for tool in [lean,nanoda,exporter]:
    shape=tool.stem+'.exe'
    print(tool.stem,'matches recorded local binary',sha(tool)==tools['executables'][shape])
libs=[obj,math/'.lake/build/lib/lean',*(p/'.lake/build/lib/lean' for p in sorted((math/'.lake/packages').iterdir()))]
env=dict(os.environ, PATH=str(lean.parent)+os.pathsep+os.environ['PATH'],LEAN_PATH=os.pathsep.join(map(str,libs)),LEAN_NUM_THREADS='2')
with (out/'proof.ndjson').open('wb') as proof,(out/'export.log').open('wb') as log:
    subprocess.run([exporter,'Joint','--','Review.both'],cwd=obj,env=env,stdout=proof,stderr=log,check=True)
config=json.loads((base.parent/'review/nanoda.json').read_bytes())
config['pp_declars']+=['Amplification.separation','OddPower.pack','OddPower.code','OddPower.factor',
                        'OddPower.scalar_signed','OddPower.scalar_better','OddPower.unbounded','Review.both']
dump('nanoda.json',config)
(out/'readback.txt').touch()
with (out/'nanoda.log').open('wb') as log:
    subprocess.run([nanoda,'nanoda.json'],cwd=out,stdout=log,stderr=log,check=True)
status=(out/'nanoda.log').read_text(encoding='utf8').strip()
print(status,flush=True)
guard(re.fullmatch('Checked [1-9][0-9]+ declarations with no errors',status),'Nanoda status')
read=(out/'readback.txt').read_text(encoding='utf8')
guard(all(name in read for name in config['pp_declars']),'readback')
verify()
dump('receipts.json',dict(compiler=sha(lean),exporter=sha(exporter),nanoda=sha(nanoda),
     script=sha(Path(__file__)),sources=sha(obj/'checked.json'),control=sha(base.parent/'review/portable.py')))
dump('hashes.json',{p.name:sha(p) for p in out.iterdir() if p.is_file()})
v=subprocess.run([sys.executable,'-I','-B',base.parent/'review/portable.py',nanoda,out],
    stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8')
print(v.stdout)
(out/'control.log').write_text(v.stdout,encoding='utf8')
v.check_returncode()
guard('self.def_eq(u, v)' in v.stdout,'inspect rejection of altered control')
