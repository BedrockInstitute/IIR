#!/usr/bin/env python3
"""Check the registry package and the transitive axioms of its seven entries.

Use a clean checkout of the reviewed project. On Linux, --compare also runs
Lake Comparator in its own sandbox with the two additional registry checkers.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
THEOREMS = ["classification", "unbounded", "inclusion", "shape", "separation"]
DEFINITIONS = ["tables", "target"]
TOOLCHAIN = "leanprover/lean4:v4.36.0"
APACHE = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def names(group):
    return ["LevelTests." + name for name in group]


def preflight():
    config = json.loads(read("comparator.json"))
    require(config == dict(challenge_module="Challenge", solution_module="Solution",
                           theorem_names=names(THEOREMS), definition_names=names(DEFINITIONS),
                           permitted_axioms=AXIOMS), "check the compared names and axiom policy")
    require(read("lean-toolchain").strip() == TOOLCHAIN, "wrong Lean version")
    require(json.loads(read("lake-manifest.json"))["packages"] == [], "unexpected dependency")
    license_hash = hashlib.sha256((ROOT / "LICENSE").read_bytes()).hexdigest()
    require(license_hash == APACHE and '  license: "Apache-2.0"' in read("formalization.yaml"),
            "check the project licence")
    files = [ROOT / n for n in ("IIR.lean", "Solution.lean", "Challenge.lean")]
    files += sorted((ROOT / "IIR").rglob("*.lean")) + sorted((ROOT / "tools").rglob("*.lean"))
    for source in files:
        require(source.is_file() and not source.is_symlink(), f"check {source.name}")
        code = read(source)
        require(code.splitlines()[0] == "module", f"missing module header in {source.name}")
        require(len(code.splitlines()) <= 10_000, f"oversize module {source.name}")
        if source != ROOT / "Challenge.lean":
            core = re.sub(r'/-.*?-/|--[^\n]*|"(?:\\.|[^"\\])*"', "", code, flags=re.S)
            require(not re.search(r"\b(?:sorry|sorryAx|admit|native_decide|axiom)\b", core),
                    f"unexpected proof escape in {source.name}")
            require(not re.search(r"^.*\bimport\s+(?:all\s+)?Challenge\b", core, re.M),
                    f"Challenge reaches {source.name}")
    challenge = read("Challenge.lean")
    size, lines = len(challenge.encode()), len(challenge.splitlines())
    require(size <= 100 * 1024 and lines <= 1000, "Challenge too large")
    imports = re.findall(r"^(?:public )?import (.*)$", challenge, re.M)
    require(imports == ["Std"], "Challenge must import Std alone")
    slots = re.findall(r"^(?:theorem|def)\s+(\w+)\b(?:(?!\n(?:theorem|def|abbrev)\b).)*"
                       r":= by sorry$", challenge, re.M | re.S)
    require(slots == DEFINITIONS + THEOREMS and challenge.count("sorry") == len(slots),
            f"check the open statements in Challenge {slots}")
    print(f"{len(files)} Lean sources. Challenge has {lines} lines and {size} bytes.")
    print(f"Comparator permits {AXIOMS}. Checking the actual dependencies now.", flush=True)
    return config


def audit(env):
    run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "tools/Statements.lean"],
                         text=True, cwd=ROOT, env=env, stdout=subprocess.PIPE)
    print(run.stdout, end="", flush=True)
    run.check_returncode()
    rows = re.findall(r"^'(LevelTests\.\w+)' depends on axioms: \[([^\]]*)\]$",
                      run.stdout, re.MULTILINE)
    expected = {name: set(AXIOMS) for name in names(THEOREMS)}
    expected.update({name: {"propext", "Quot.sound"} for name in names(DEFINITIONS)})
    actual = {name: set(re.split(r",\s*", uses)) for name, uses in rows}
    require(len(rows) == len(expected) and actual == expected, "inspect the changed axiom report")


def check_pair(env, output):
    """Compare exports of the local build. This assumes a trusted checkout."""
    lean = ["lake", "env", "lean", "-DwarningAsError=true", "--run", "tools/Compare.lean"]
    roots = subprocess.check_output(lean, cwd=ROOT, env=env, text=True).splitlines()
    require(roots and set(names(THEOREMS + DEFINITIONS)) <= set(roots),
            "check the registry export roots")
    subprocess.run(["lake", "build", "Challenge"], env=env, cwd=ROOT, check=True)
    files = []
    for module in ["Challenge", "Solution"]:
        target = output / (module + ".ndjson")
        with target.open("xb") as handle:
            subprocess.run(["lake", "env", "leanexport", module, "--", *roots],
                           cwd=ROOT, env=env, stdout=handle, check=True)
        files.append(target)
    subprocess.run([*lean, *files], cwd=ROOT, env=env, check=True)


def compare(config, env):
    require(sys.platform.startswith("linux") and shutil.which("bwrap"),
            "the sandboxed comparison requires Linux and bubblewrap")
    prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, env=env,
                                     text=True).strip()
    binary = Path(prefix) / "bin"
    # Palomar supplies these options itself. Keep the submitted JSON unchanged.
    checkers = {"nanoda": [str(binary / "nanoda_bin")], "con-ron": [str(binary / "con-ron")]}
    with tempfile.TemporaryDirectory(prefix="iir-comparison-") as work:
        local = Path(work) / "checker.json"
        local.write_text(json.dumps(dict(config, external_kernels=checkers)), encoding="utf-8")
        subprocess.run([binary / "lake", "comparator", "--config", local],
                       cwd=ROOT, env=env, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compare", action="store_true", help="run the sandboxed comparison")
    parser.add_argument("--exports", type=Path, help="compare a local build and retain both exports in a new directory")
    args = parser.parse_args()
    config = preflight()
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("LEAN_", "LAKE_", "COMPARATOR_", "ELAN_TOOLCHAIN"))}
    env.update(ELAN_TOOLCHAIN=TOOLCHAIN, LEAN_NUM_THREADS="2", LEAN_ABORT_ON_PANIC="1",
               RAYON_NUM_THREADS="2")
    audit(env)
    if args.exports:
        output = args.exports.resolve()
        output.mkdir()
        check_pair(env, output)
    if args.compare:
        compare(config, env)


if __name__ == "__main__":
    main()
