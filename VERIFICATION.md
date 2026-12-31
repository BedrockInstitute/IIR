# Verification of the General IIR classification

We checked the sources locally on macOS (arm64) with Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The [workflow](.github/workflows/verify.yml) specifies the build, proof dependency audit, statement and replay checks for Linux. The source distribution fixes the toolchain and lists the statements and their axiom dependencies.

## Library

A clean Lake build compiled all 584 library modules and [Solution.lean](Solution.lean). The separate [Challenge.lean](Challenge.lean) imports only `Std` and is outside that build. The following SHA-256 identifies the library, Solution, Lake configuration and Lean version used in the build.

    b870d15ea53ed829cc1166f8bf34df71479d92f4c99e9860fc496bf71521caaf

To recompute it from the project root, use Python 3.10 or later.

~~~sh
python3 - <<'PY'
from pathlib import Path
import hashlib
files = [*Path('IIR').rglob('*.lean'), Path('IIR.lean'), Path('Solution.lean'), Path('lakefile.toml'), Path('lean-toolchain')]
rows = (hashlib.sha256(p.read_bytes()).hexdigest() + '  ' + p.as_posix() + '\n' for p in sorted(files))
print(hashlib.sha256(''.join(rows).encode()).hexdigest())
PY
~~~

For the library, the [environment audit](tools/Declarations.lean) started with all 52,352 safe project declarations. The type and value dependency graph contained 63,377 declarations, including those from Lean's libraries. The check found no project axioms, no unsafe or partial dependencies and no axioms outside the three listed below. Separately it identified 49 compiler-generated constructor indices and 325 recursive implementations outside this graph. It inspected their origin, types and parent declarations.

## Theorems and proof dependencies

For each of [432 named declarations](tools/roots.txt) the check also computed its [transitive axioms](tools/expected.tsv).

| Axioms in Lean | Declarations |
|---|---:|
| None | 4 |
| Propositional extensionality | 9 |
| Propositional extensionality and quotient soundness | 96 |
| Both of these and classical choice | 323 |

The [direct lower bound](IIR/Results/Theorems.lean) uses propositional extensionality and quotient soundness. The upper bound, the [joint classification](IIR/Spectrum/Calibration.lean), strict comparison and the consistency comparison use all three. These are metatheoretic dependencies. The two object proof predicates are defined separately in the development.

## Replay

Two independent builds produced byte-identical exports for the 432 roots. The same export of the named declarations and their dependencies passed each of the six checks run by [replay.py](tools/replay.py). They were Lean's regular and paranoid checks, Lean4Lean, NanoDa, con-leche and con-ron. This counts six runs, including two modes of the Lean checker. The export used here had SHA-256

    447ab471a15382f5f6173e7a78d8736eefbcb6c33822ded8effb12bc6b8b2381

The digest identifies the bytes that were replayed. A new build should be checked on its own merits. This test relies on a trusted local build and export. It covers the dependencies of the named declarations. The preceding Lean environment audit covers the library, including declarations outside that set. Checking the mathematical interpretation of the judgement forms and their relation to the published rules still requires reading the definitions.

## The comparison statements

[Comparator](comparator.json) names five theorems and two definitions. The seven placeholders in Challenge are confined to the statement side. Solution supplies all seven entries. The five theorems use all three permitted axioms. Both definitions use only `propext` and `Quot.sound`. The list of permissions is fixed separately from these measured dependencies.

[Identification checks](tools/Statements.lean) verify the two assigned values and their relation to the library. We checked the exports with [Lake.Check](tools/Compare.lean), including the axiom check. Two local builds agreed byte for byte on each export. The statement uses only `Std` and has 777 lines (32,190 bytes). It exceeds the recommended 300 lines because the derivation rules, the finite budgets and the model test are stated in the file.

| Export | SHA-256 |
|---|---|
| Challenge | `74599200617ab3261f56c9e8514a1a0144009a78e4a15e7e04f8f046368a7ae3` |
| Solution | `3a2b0bdbffc188f54b3218284891e873af29baa1c734d4ff179c07b4f5cdf360` |

Comparator also accepted this pair of local exports with all six checks. This was a diagnostic on trusted inputs on macOS. It ran without the Linux sandbox. Registry verification requires a separate run in the target environment. The local work provides no evidence of a successful upload or of server-side rendering.

The five statements compare program tests and their sharpness. The ordinal and consistency results are separate theorems in the library. Readers assessing the choice of calculus should check the two assignments in Solution together with the statements.

## Paper

Each manuscript contains 106 proof links. Each supplement contains 126. We checked the actual PDF link targets against their source locations in both languages. Together they use 210 distinct reference keys for 176 declarations. Each row in [locations.tsv](tools/locations.tsv) gives the key, declaration, relative file, initial and final source lines, and the SHA-256 of the UTF-8 source with LF line endings. The publication check also reconstructed each indexed source line and resolved all links within the local HTML index.

See the [reproduction instructions](README.md#reproduction) for the commands. The ordinary checks read the tables as fixed inputs. Regenerate them with the maintainer's refresh option only after reviewing a change.
