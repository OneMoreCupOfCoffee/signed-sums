"""Audit the signed-sums supplement and rerun purely integer checks."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ALLOWED_AXIOMS = {"Classical.choice", "propext", "Quot.sound"}
PROOF = "9cd4469217e6fe66aa5ca49da56074972ac49939be427dd4d8a848b9d2432cd9"


def require(ok, subject):
    if not ok:
        raise SystemExit("Check failed for " + subject)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def check_manifest(root, name):
    files = set()
    for row in (root / name).read_text(encoding="utf-8").splitlines():
        expected, sep, rel = row.partition("  ")
        p = root / rel
        require(sep and rel not in files and p.resolve().is_relative_to(root.resolve()), row)
        require(p.is_file() and digest(p) == expected, rel)
        files.add(rel)
    print(f"Verified {len(files)} file digests in {name}.")
    return files


def audit(evidence):
    files = check_manifest(ROOT, "PROOF-SHA256SUMS")
    sources = {p.name: p for p in (ROOT / "odd").rglob("*.lean")}
    inventory = {p.relative_to(ROOT).as_posix() for p in sources.values()}
    require(len(inventory) == 14 and inventory == {p for p in files if p.endswith(".lean")},
            "Lean source inventory")
    require(sum(p.read_text(encoding="utf-8").count("#print axioms") for p in sources.values()) == 61,
            "axiom report count")
    if evidence is None:
        print("Source audit complete. To include the release records, pass --evidence evidence.")
        return
    files = check_manifest(evidence, "SHA256SUMS")
    exp = evidence / "export"
    required = {"export/" + p for p in (
        "proof.ndjson", "hashes.json", "receipts.json", "control.log",
        "nanoda.json", "nanoda.log", "readback.txt", "export.log")}
    require(required | {"checked.json"} <= files, "evidence inventory")
    check = read(evidence / "checked.json")
    require(set(sources) == set(check["files"]), "sources in receipt")
    for name, p in sources.items():
        module = check["files"][name]
        require(module["sha256"] == digest(p), name)
        reports = re.findall(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",
                             module["output"], re.MULTILINE)
        require(len(reports) == module["checks"] == p.read_text(encoding="utf-8").count("#print axioms"), name)
        for theorem, axioms in reports:
            require({a.strip() for a in axioms.split(",") if a.strip()} <= ALLOWED_AXIOMS, theorem)
    modules = sorted(p.stem for p in sources.values())
    require(check["kernel"]["exit"] == 0 and
            sorted(re.findall(r"^replaying (\S+)", check["kernel"]["output"], re.MULTILINE)) == modules,
            "Lean kernel replay")
    require("version 4.34.0" in check["lean"], "Lean version")
    for name, expected in read(exp / "hashes.json").items():
        require("export/" + name in required and digest(exp / name) == expected, name)
    require(digest(exp / "proof.ndjson") == PROOF, "combined proof export")
    receipts = read(exp / "receipts.json")
    require(receipts["sources"] == digest(evidence / "checked.json"), "export and source receipts")
    require(receipts["compiler"] == check["kernel"]["lean"], "compiler")
    require(check["runner"] == digest(ROOT / "odd/powers/check.py"), "source-checking script")
    require(receipts["script"] == digest(ROOT / "odd/powers/export.py"), "export script")
    require(receipts["control"] == digest(ROOT / "odd/review/portable.py"), "negative control script")
    tools = read(ROOT / "odd/review/tools.json")["executables"]
    require(receipts["compiler"] == tools["lean.exe"] and receipts["exporter"] == tools["lean4export.exe"]
            and receipts["nanoda"] == tools["nanoda_bin.exe"], "recorded executable hashes")
    cfg = read(exp / "nanoda.json")
    require(cfg["unpermitted_axiom_hard_error"] is True and
            set(cfg["permitted_axioms"]) == ALLOWED_AXIOMS, "Nanoda axiom policy")
    require((exp / "nanoda.log").read_text(encoding="utf-8").strip() ==
            "Checked 22057 declarations with no errors", "checker record")
    readback = (exp / "readback.txt").read_text(encoding="utf-8")
    require("theorem Review.both : And (Not Review.question) Amplification.separation" in readback,
            "joint theorem")
    controls = (exp / "control.log").read_text(encoding="utf-8")
    require(PROOF in controls and "self.def_eq(u, v)" in controls and
            "Original accepted, modified temporary copy rejected." in controls,
            "negative control")
    print("Local records agree with 14 project modules, 61 axiom reports and 22,057 exported declarations.")
    print("This check reads stored results. Use the replay commands to repeat the proofs.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("operation", choices=["audit", "integer"])
    parser.add_argument("--evidence", type=Path, help="release evidence folder for audit")
    args = parser.parse_args()
    if args.operation == "audit":
        audit(args.evidence)
    else:
        for script in ("odd/ie_recount.py", "odd/powers/recount.py"):
            subprocess.run([sys.executable, "-I", "-B", ROOT / script], check=True)


if __name__ == "__main__":
    main()
