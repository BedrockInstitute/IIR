# The Proof-Theoretic Strength of General Indexed Induction–Recursion: An Exact Classification by Universe Levels

[![typecheck](https://github.com/BedrockInstitute/IIR/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/BedrockInstitute/IIR/actions/workflows/verify.yml?query=branch%3Amain)

[English](README.md) · [中文](README.zh.md) · [日本語](README.ja.md)

General indexed induction–recursion with countably many universes has the same proof-theoretic ordinal as Kripke–Platek set theory extended by arbitrarily long finite membership chains of recursively Mahlo sets. We take KP with Infinity and add one axiom for each finite chain length. We classify finite fragments by two bounds on the same derivation and compare provable well-foundedness for each binary primitive recursive program. The comparison also applies to programs whose zero relation is not a well-order.

| Edition | Paper | Technical supplement |
| --- | --- | --- |
| English | [PDF](paper/pdf/iir.en.pdf) · [TeX](paper/iir.en.tex) | [PDF](paper/pdf/supplement.en.pdf) · [TeX](paper/supplement.en.tex) |
| 中文 | [主文 PDF](paper/pdf/iir.zh.pdf) · [TeX](paper/iir.zh.tex) | [技术补充 PDF](paper/pdf/supplement.zh.pdf) · [TeX](paper/supplement.zh.tex) |

The Lean links in all four PDFs point to the [proof revision `c1c04203b6fd`](https://github.com/BedrockInstitute/IIR/tree/c1c04203b6fdb1c0660a764b961506e78523cff7). See the [proof references](tools/locations.tsv) and the [axiom audit](tools/expected.tsv).

## The classification

Take a finite derivation. A bound $h$ on its height means that each universe introduction and each substitution rule for a universe has index less than $h$. A data level is *effective* when a data rule used at level $d$ allows its family of recursive arguments to be indexed by a type at level $d$ and its output type to lie in a higher universe. Count distinct levels, including those in the derivations of premises and equations. Let the bound on this count be $b$.

Write *A*, *I* and *M* for admissible, recursively inaccessible and recursively Mahlo domains. Read each word from left to right as a membership chain of transitive domains. For each externally specified finite *n*, add to KP an axiom asserting the existence of the indicated chain.

| Bound *b* | *h* = 2 | *h* = 3 | *h* = 4 |
|:---------:|:-------:|:-------:|:-------:|
| 0         | Aⁿ      | I²Aⁿ    | I³Aⁿ    |
| 1         | MAⁿ     | MIAⁿ    | MI²Aⁿ   |
| 2         | MAⁿ     | M²Aⁿ    | M²IAⁿ   |
| No bound  | MAⁿ     | M²Aⁿ    | M³Aⁿ    |

For example, at height 4 with at most two effective levels, **M²IAⁿ** gives two recursively Mahlo domains, one recursively inaccessible domain and then *n* admissible domains.

In general, for $h \geq 2$ put $a = \min(b,h-1)$. Except at $(h,b)=(2,0)$, the chain is

$$
M^a I^{h-1-a} A^n.
$$

At $(2,0)$ the chain is just **Aⁿ**. The last row applies whenever $b \geq h-1$. No closed program test is derivable below height two. The [precise conventions](paper/calculus.en.tex) include the formation of the type being inhabited.

For heights at least two, the proof-theoretic ordinals are ordered strictly by $(a,h)$ in lexicographic order. With neither bound, the reference is KP with a chain of $m$ recursively Mahlo domains for each **externally** specified finite $m$. This imposes no axiom asserting the existence of a single sequence indexed by the natural numbers of a model.

## Where to start

- [Finite universes](IIR/Spectrum/Calibration.lean) gives the two-parameter program comparison and the ordinal equality. [Strict comparison](IIR/Spectrum/UnrestrictedHeight.lean) identifies the implication order of the tests.
- [Full General IIR](IIR/Results/Theorems.lean) proves `GeneralIIR.sameCode`, `exactOrdinal`, `finiteSupremum` and `equiconsistency`. For a single program $q$, the two tests are closed accessibility and induction along the same relation $q(y,x)=0$. The ordinal comparison takes the supremum over actual strict well-orders.
- [Set-theoretic reference](IIR/External.lean) and [finite tests](IIR/Calibration/FixedTables.lean) specify the domains without mentioning the type theory. The [technical supplement](paper/tests.en.tex) gives the calibration.
- [Reading the results](paper/verification.en.tex) separates the object derivations, classical reasoning in Lean, and the mathematical comparison of presentations. The [direct lower bound](paper/direct.en.tex) does not use `Classical.choice`. The finite classification uses completeness.

The [type-theoretic specification](paper/calculus.en.tex) follows [Kovács](https://doi.org/10.1145/3776685). See the [rule comparison](paper/concordance.en.tex) for the treatment of explicit substitutions, judgemental equations, and the ordinary and indexed primitives. The claims concern the displayed calculus. The model-height question for the 2006 logical framework of Dybjer and Setzer, a strength classification of all of Agda, and a reduction in primitive recursive arithmetic are outside these results.

## Statements for Palomar

The [statement file](Challenge.lean) imports only `Std`. The [solution](Solution.lean) imports the formal development. Both use the same program, taking the predecessor as the first input. The [configuration](comparator.json) selects five theorems in `LevelTests`. Each is proved without adding an axiom to the project.

- `classification` — A closed derivation meeting both bounds exists exactly when induction holds in every extensional model of the corresponding set theory. Both tests fail below height two.
- `unbounded` — An unrestricted closed derivation exists exactly when induction holds in every extensional model of KP with recursively Mahlo chains of every externally specified finite length.
- `inclusion` — For heights at least two, inclusion of the sets of accepted programs is lexicographic, first by the capped number of effective levels and then by height.
- `shape` — For any accepted program let $b$ be the least effective-level bound and $s$ the least height at that bound. The allowed pairs are those above $(b,s)$ or $(b+1,b+2)$, in the order (count, height).
- `separation` — Every feasible pair of minima is realised in the model test by a primitive recursive strict well-order on the standard natural numbers. This statement mentions neither syntax assignment. Its proof uses the classification for the specified presentation.

Here “above” means greater than or equal to the given pair in each coordinate. The set-theoretic test quantifies over models that may be nonstandard. It uses subsets of their number domains represented by sets in those models. The quantifiers over programs and finite chain lengths are external. Soundness and completeness relate the model tests to the proofs of the corresponding sentences. The [ordinal equality](IIR/Results/Theorems.lean) uses the common provability predicate restricted to genuine strict well-orders. The five entries give the program comparisons and their sharpness. Further results, including the ordinal and consistency theorems, have their own Lean statements in the library.

Two definitions in the same configuration specify the calculus and the query. The assignments in [Solution.lean](Solution.lean#L101) are part of the mathematical statement to inspect.

- `LevelTests.tables` gives the types and equations of the primitives in the annotated syntax. Its value is `GeneralIIR.Builder.finished.display`.
- `LevelTests.target` is `Annotated.AccAll`, the closed type asserting accessibility at every input.

The types of the two fields alone do not characterise these choices uniquely. The statement fixes the derivation rules, the two counts, the model test and the separating examples. For instance, the pattern $(0,4)$ requires acceptance at height four with no effective level, and at height two with one, but rules out height three with none. The [identification checks](tools/Statements.lean) also verify the two defining equalities, matching and legality of the tables, formation of every query type, and agreement with the library's finite test. The [paper](paper/verification.en.tex) explains the remaining comparison with the mathematical presentation.

The seven open positions in `Challenge.lean` are intentional. The default build checks the library and `Solution`. Neither imports `Challenge`. The three entries in `permitted_axioms` set the maximum allowance. Each of the five proved theorems uses all three standard axioms. The definitions use only `propext` and `Quot.sound`. The per-entry check below obtains these dependencies from Lean. [Project metadata](formalization.yaml) records scope, prior work, contributor roles and the use of AI.

## Reproduction

Use the Lean version in `lean-toolchain` and Python 3.10 or newer. The Lean development uses only the distribution supplied with Lean. A clean checkout needs the following commands.

```sh
lake build
lake env lean -DwarningAsError=true tools/Declarations.lean
python3 tools/paper.py
python3 tools/registry.py
```

Open `online/index.html` locally. Its module pages list every project declaration, together with a line link when Lean records a source range. The audit follows types and values starting at every safe declaration in the project. It rejects project axioms, use of unsafe or partial code in that dependency graph and axioms outside `propext`, `Quot.sound` and `Classical.choice`. The compiler also generates executable versions of some recursive definitions and constructor indices. The audit checks their origin and excludes them from the proof graph.

For [the selected declarations](tools/roots.txt), a second check compares transitive axioms and source locations for the cited declarations with the reviewed tables. The HTML, proof index and source links can be regenerated without contacting a web service.

For a separate check run `python3 tools/replay.py`. It exports the selected roots and their proof dependencies and replays the export with the six checkers bundled with the pinned toolchain. To retain the export in a new directory for independent review, use `python3 tools/replay.py --output .lake/review`. Both the ordinary verification and this replay assume a trusted local build environment. An export is evidence for the declarations it includes. The correspondence with the paper depends on inspecting the definitions as well.

The CI job also runs `python3 tools/registry.py --exports .lake/comparison`. This builds the isolated statement file and runs the statement and axiom checks in Lean's `Lake.Check` on fresh exports. Warnings for the seven open entries in the statement file are expected. Use a fresh directory for the two exports.

On Linux with bubblewrap and a working user namespace, run `python3 tools/registry.py --compare` to run the sandboxed Comparator with NanoDa and con-ron in addition to Lean. The checker configuration is temporary. The submission file has no checker commands. See the [verification note](VERIFICATION.md) for the scope and limitations of the local checks.

For both pairs of PDFs run `python3 tools/paper.py --pdf xelatex` after the Lean audit. This requires XeLaTeX with the Chinese language collection, Fandol, fontspec, amsmath, amsthm, geometry, enumitem, fancyvrb, xcolor and hyperref. An offline Tectonic cache with the same files can be used with `--pdf tectonic`. The PDFs link to the local HTML. Preserve the relative paths of `paper/` and `online/` when sharing them. To use a published snapshot, put `\newcommand{\gitref}{COMMIT_SHA}` with its verified full commit hash in a local `paper/gitref.tex` before typesetting.

## Authorship and licence

Peter Zhang formulated the problem and directed the research. Codex agents developed proofs, wrote the Lean code and manuscript drafts, and carried out separate audits. No independent human referee report is asserted. The repository is distributed under the [Apache License 2.0](LICENSE). The versions of the paper published on [Hexagon](https://hexagonmath.org/2612.13271) and [aiXiv](https://aixiv.online/abs/2612.13782) are licensed under [CC BY-NC-ND 4.0](https://creativecommons.org/licenses/by-nc-nd/4.0/).
