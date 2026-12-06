# Undecidability of information inequalities

Lean 4 formalization of the paper *The Information Inequality Problem Is Undecidable*. The paper's LaTeX source and a compiled PDF are in [`paper/`](paper/), as a preprint draft. Build and check the Lean from inside this directory.

An information inequality is a linear inequality ∑<sub>S</sub> a<sub>S</sub> H(X<sub>S</sub>) ≥ 0 between the joint entropies of random variables X<sub>1</sub>, …, X<sub>n</sub>. It is valid if it holds for every joint distribution with finite support.

**Main theorem.** Given n and integer coefficients a<sub>S</sub>, deciding validity is co-r.e.-complete under computable many-one reductions, and hence undecidable. In Lean this is `Pi01Complete`, as co-r.e. sets are the Π⁰₁ sets of the arithmetical hierarchy.

```lean
theorem IIP.validity_pi01Complete : Pi01Complete Valid
```

`Valid` and `Pi01Complete` are defined in [`IIP/Validity/Statement.lean`](IIP/Validity/Statement.lean).

## Further results

As in the paper, the reduction also shows that the following problems are co-r.e.-complete. [`IIP/Results.lean`](IIP/Results.lean) lists these results.

- Validity of linear rank inequalities over any fixed finite field.
- Validity of multiplicative subgroup-index inequalities on all finite groups, and on elementary abelian p-groups for any fixed prime p.

The paper also states two results on query containment. The formalization proves both by its own direct reductions.

- **Bag containment.** For Boolean conjunctive queries on bag databases, a direct reduction from information inequalities proves that containment is co-r.e.-complete. See [`IIP/Bag/Results.lean`](IIP/Bag/Results.lean).
- **Homomorphism domination.** Deciding whether hom(F, T) ≥ hom(G, T) for every finite directed graph T, allowing loops, is co-r.e.-complete. The proof encodes each query of a bag containment instance as a directed graph. See [`IIP/Bag/Graph/Results.lean`](IIP/Bag/Graph/Results.lean).

Beyond the paper, the formalization proves the following.

- **Fixed number of variables.** All of the above information inequality results remain co-r.e.-complete for every fixed n ≥ `IIP.Fixed.cutoff`. See [`IIP/Fixed/Results.lean`](IIP/Fixed/Results.lean), which contains an outline of the proof.

## Checking the proofs

[`Challenge.lean`](Challenge.lean) states every headline theorem, with `sorry` in place of its proof. With the definitions it imports, it is all that a reader has to trust:

- [`IIP/Entropy/Statement.lean`](IIP/Entropy/Statement.lean) and [`IIP/Validity/Statement.lean`](IIP/Validity/Statement.lean) for information inequalities and Π⁰₁-completeness
- [`IIP/Consequences/Statement.lean`](IIP/Consequences/Statement.lean) for linear rank and subgroup-index validity
- [`IIP/Bag/Statement.lean`](IIP/Bag/Statement.lean) and [`IIP/Bag/Graph/Statement.lean`](IIP/Bag/Graph/Statement.lean) for query containment and homomorphism domination

The five statement files contain only definitions, about 210 lines in all, and import only Mathlib and each other. The fixed-arity theorems leave `IIP.Fixed.cutoff` open, so they claim validity is co-r.e.-complete from some number of variables on. The library supplies that number.

With [elan](https://github.com/leanprover/elan) and [bubblewrap](https://github.com/containers/bubblewrap) installed, run from this directory:

```sh
lake exe cache get
lake build
lake env lean IIPChecks.lean
lake env lean IIPLint.lean
lake comparator --paranoid
```

`IIPChecks.lean` prints each headline theorem and its axioms. Every theorem should depend only on `propext`, `Classical.choice` and `Quot.sound`. It also checks entropy validity, rank validity, subgroup-index validity, query containment and homomorphism domination on small valid and invalid instances, which fixes their intended sign and direction. `IIPLint.lean` runs Mathlib's environment linters, except the docstring linter. [`lake comparator`](https://lean-lang.org/doc/reference/latest/ValidatingProofs/) builds the library in a sandbox and checks that it proves exactly the statements of `Challenge.lean` with only those three axioms, as configured in [`comparator.json`](comparator.json). With `--paranoid`, the proofs are also checked by the five independent kernels that ship with Lean: `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche` and `con-ron`.

To rebuild the paper, run `latexmk -pdf main.tex` in `paper/`.

Versions: Lean 4.36.0 with Mathlib as pinned in `lake-manifest.json`.

## License

Everything here is under Apache-2.0, see the repository [LICENSE](../LICENSE), except the paper in `paper/`, which is under [CC BY 4.0](paper/LICENSE).
