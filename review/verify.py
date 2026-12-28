"""Verify the release inputs, or replay the supplement against a clean main build."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"Classical.choice", "Quot.sound", "propext"}
AXIOMS = re.compile(
    r"'([^'\n]+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
)


def read_json(name):
    return json.loads((ROOT / name).read_bytes())


def require(ok, message):
    if not ok:
        raise ValueError(message)


def check_inputs(manifest, expected):
    for name, digest in manifest["inputs"].items():
        raw = (ROOT / name).read_bytes().replace(b"\r\n", b"\n")
        require(hashlib.sha256(raw).hexdigest() == digest, f"Source changed: {name}")
    extras = [n for names in manifest["extraChecks"].values() for n in names]
    require(len(extras) == len(set(extras)) == 58, "Invalid extra audit list")
    require(len(expected) == 2054 and set(extras) <= expected.keys(), "Missing declarations")
    for name, deps in expected.items():
        require(set(deps) <= ALLOWED, f"Unexpected axiom for {name}")
    print("Verified 191 input digests and the recorded axiom inventory.", flush=True)
    return expected.keys() - set(extras)


def check_log(log, names, expected):
    seen = set()
    for name, deps in AXIOMS.findall(log):
        require(name in names and name not in seen, f"Unexpected or repeated name: {name}")
        actual = sorted(x.strip() for x in deps.split(",") if x.strip())
        require(actual == expected[name], f"Axiom mismatch: {name} {actual}")
        seen.add(name)
    require(seen == set(names), f"Missing axiom output: {set(names) - seen}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=Path, help="Output directory from replay-clean.ps1")
    parser.add_argument("--fresh", action="store_true", help="Also run leanchecker on all four groups")
    args = parser.parse_args()
    if args.fresh and not args.base:
        parser.error("--fresh requires --base")
    manifest = read_json("review/manifest.json")
    expected = read_json("review/axioms.json")
    main_names = check_inputs(manifest, expected)
    if not args.base:
        return
    base = args.base.resolve()
    for name in manifest["inputs"]:
        if name.endswith(".lean") and name.startswith(("Passive", "Audit.")):
            require((base / name).with_suffix(".olean").is_file(), f"Missing object for {name}")
    check_log((base / "Audit.txt").read_text(encoding="utf-8-sig"), main_names, expected)
    print("Matched all 1,996 main audit entries.", flush=True)

    # Use the repository toolchain even when the object directory is elsewhere.
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
    suffix = ".exe" if os.name == "nt" else ""
    lean = prefix / "bin" / ("lean" + suffix)
    checker = prefix / "bin" / ("leanchecker" + suffix)
    version = subprocess.check_output([lean, "--version"], text=True)
    require("version 4.31.0," in version, version)
    packages = [
        ROOT / ".lake" / "packages" / p["name"] / ".lake/build/lib/lean"
        for p in read_json("lake-manifest.json")["packages"]
    ]
    libraries = [p for p in packages if p.is_dir()]
    require(any((p / "Mathlib").is_dir() for p in libraries), "Build the locked Lake packages first")

    def environment(paths):
        search = os.pathsep.join(map(str, [*paths, *libraries]))
        return dict(os.environ, LEAN_PATH=search, LEAN_SYSROOT=str(prefix), LEAN_NUM_THREADS="1")

    def compile_group(src, modules, target, deps):
        target.mkdir()
        for module in modules:
            name = f"{src}/{module}.lean"
            print("Compiling", name, flush=True)
            result = subprocess.run(
                [lean, "-j", "1", "-DautoImplicit=false", "-DwarningAsError=true",
                 module + ".lean", "-o", target / (module + ".olean")],
                cwd=ROOT / src, env=environment([target, *deps]),
                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8",
            )
            require(result.returncode == 0, f"{name}\n{result.stdout}")
            check_log(result.stdout, manifest["extraChecks"].get(name, []), expected)

    with tempfile.TemporaryDirectory(prefix="passive-review-") as tmp:
        tab, tests, extra = [Path(tmp) / d for d in ("tables", "main-tests", "table-tests")]
        consumers = [Path(n).stem for n in manifest["extraChecks"] if n.startswith("review/main/")]
        with ThreadPoolExecutor(max_workers=2) as workers:
            job = workers.submit(compile_group, "review/main", consumers + ["AllChecks"], tests, [base])
            compile_group("tables/source", manifest["tableOrder"] + ["TableAudit"], tab, [base])
            compile_group("review/tables", ["TableChecks", "AllChecks"], extra, [tab, base])
            job.result()
        print("Matched 30 supplement entries and 28 consumer checks.", flush=True)
        if args.fresh:
            for module, paths in [("Audit", [base]), ("TableAudit", [tab, base]),
                                  ("AllChecks", [tests, base]), ("AllChecks", [extra, tab, base])]:
                subprocess.run([checker, "--fresh", "-v", module], cwd=paths[0],
                               env=environment(paths), check=True)
            print("All four fresh kernel checks passed.")


if __name__ == "__main__":
    main()
