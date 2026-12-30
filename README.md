# Indexed induction-recursion

This working draft proves equiconsistency and equality of proof-theoretic ordinals. It compares a formal calculus of indexed induction-recursion with a set theory built from externally finite chains of recursively Mahlo domains. The Lean project is self-contained apart from Lean's standard library.

## Build

Use the Lean toolchain pinned in `lean-toolchain` and run

```sh
lake build
```

## Main statements

Open [IIR/Exact.lean](IIR/Exact.lean) in namespace `IIR.Calibration`.

- `sameCode` relates a closed accessibility term for a binary primitive recursive program to provability of the well-foundedness sentence for that same program.
- `atFiniteHeight` gives a finite stage for each such derivation.
- `exactOrdinal` and `finiteSupremum` compare the resulting suprema over provably well-founded primitive recursive linear orders.

The set theory in [IIR/External.lean](IIR/External.lean) is an external union. Its axioms use individually specified finite heights. The comparison does not require a single internal sequence of domains indexed by all natural numbers.

## Equiconsistency

[IIR/Equiconsistency.lean](IIR/Equiconsistency.lean) proves the equivalence as a separate statement about the two derivability predicates.

```lean
theorem equalCon : (¬Crashes) ↔ Consistent external
```

The full name is `IIR.Mahlo.Direct.equalCon`. On the left, no term in the empty context inhabits the identity type between the two Boolean constructors. On the right, the external union has no derivation of the empty sequent.

The proof uses a single test program. The constant-zero program codes the relation in which every element is a predecessor of every element. On the type-theory side, `criterion` equates accessibility for that program with a proof of the Boolean contradiction. On the set-theory side, KP refutes induction for the relation by taking the empty subset. Transferring the well-foundedness sentence for that same code gives both consistency implications.

Lean reports `propext` and `Quot.sound` for the implication from IIR consistency to consistency of the external union. The reverse implication uses classical completeness and additionally depends on `Classical.choice`.

## Scope of the formalization

The rule presentation draws on András Kovács, [*Canonicity for Indexed Inductive-Recursive Types*](https://doi.org/10.1145/3776685). This development takes the ordinary and indexed rules of [§§2.1–2.3](https://andraskovacs.github.io/pdfs/ir_canonicity.pdf#page=3) as primitives, with an explicit substitution discipline based on [§4.2](https://andraskovacs.github.io/pdfs/ir_canonicity.pdf#page=13). In particular, indexed signatures have judgmental computation rules even for neutral signatures.

The theorems concern the extrinsically typed judgments defined in this repository. Equivalence with an intrinsically typed syntax remains open. The comparison uses classical mathematics in Lean's metatheory. The two theorem modules print the axioms used by the main results.

This snapshot is for review. The module layout and exposition are provisional.
