#!/usr/bin/env python3
"""Replay a named theorem closure with the checkers shipped with Lean 4.36.0.

Run only on your own clean build of reviewed sources. This program does not
provide an isolation boundary for untrusted repositories or binaries.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
import subprocess
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def inspect(path, roots):
    names, axioms, present = {0: ""}, set(), set()
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            if not line.startswith((b'{"meta":', b'{"in":', b'{"axiom":', b'{"thm":',
                                    b'{"def":', b'{"opaque":', b'{"inductive":', b'{"quot":')):
                continue
            row = json.loads(line)
            if "meta" in row:
                version = row["meta"]["lean"]["version"]
                if version != "4.36.0" or row["meta"]["format"]["version"] != "3.1.0":
                    raise ValueError("check the exporter and toolchain versions")
            elif "in" in row:
                field = row.get("str", row.get("num"))
                prefix = names[field["pre"]]
                part = str(field.get("str", field.get("i")))
                names[row["in"]] = f"{prefix}.{part}" if prefix else part
            elif "inductive" in row:
                for group in ("types", "ctors", "recs"):
                    present.update(names[item["name"]] for item in row["inductive"][group])
            else:
                tag, entry = next(iter(row.items()))
                name = names[entry["name"]]
                present.add(name)
                if tag == "axiom":
                    axioms.add(name)
    if set(roots) - present or axioms != ALLOWED:
        raise ValueError((sorted(set(roots) - present), sorted(axioms)))
    print(f"Exported {len(roots)} roots. Axioms {sorted(axioms)}", flush=True)
    print(f"SHA-256 {digest.hexdigest()}", flush=True)


def replay(library, output):
    roots = (ROOT / "tools/roots.txt").read_text(encoding="utf-8").splitlines()
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN_", "LAKE_"))}
    env.update(ELAN_TOOLCHAIN=(ROOT / "lean-toolchain").read_text().strip(),
               LEAN_NUM_THREADS="2", RAYON_NUM_THREADS="2", LEAN_ABORT_ON_PANIC="1")
    folder = Path(subprocess.check_output(["lean", "--print-prefix"],
                                         text=True, env=env, cwd=ROOT).strip()) / "bin"
    env["LEAN_PATH"] = str(library)

    def run(exe, *args, out=None):
        print(f"Checking with {exe}", flush=True)
        subprocess.run([folder / exe, *args], cwd=ROOT, env=env, stdout=out, check=True)

    path = output / "paper.ndjson"
    cfg = output / "nanoda.json"
    with path.open("wb") as fp:
        run("leanexport", "IIR", "--", *roots, out=fp)
    inspect(path, roots)
    cfg.write_text(json.dumps(dict(
        use_stdin=False, export_file_path=str(path), permitted_axioms=sorted(ALLOWED),
        unpermitted_axiom_hard_error=True, num_threads=2,
        nat_extension=True, string_extension=True)))
    run("leanchecker", "--from-export", path)
    run("leanchecker-paranoid", "--from-export", path)
    run("lean4lean", "--import", path)
    run("nanoda_bin", cfg)
    run("con-leche", path)
    # con-ron sizes its worker pool from the host, independently of the
    # Lean and Rayon settings above. Bound memory on the full proof export.
    run("con-ron", "--verified", "--jobs=1", "--progress=500", path)
    print("All six replays of the selected closure passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, metavar="DIRECTORY",
                        help="retain the export in a new directory for further checks")
    destination = parser.parse_args().output
    lib = ROOT / ".lake/build/lib/lean"
    if not (lib / "IIR.olean").is_file():
        raise FileNotFoundError("run lake build first")
    if destination is None:
        with tempfile.TemporaryDirectory(dir=ROOT / ".lake") as temp:
            replay(lib, Path(temp))
    else:
        destination.mkdir()
        replay(lib, destination.resolve())
