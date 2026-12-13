# Unforced periodic Navier–Stokes and H2

Supplementary research notes for [Left to Solve PR 278281](https://github.com/lefttosolve2/open-math-agents/pull/278281), 13 December 2026. **H2 for arbitrary, unchanged smooth initial data remains unresolved here.** These notes are AI-assisted mathematical arguments for review, separate from the formal submission.

**One-point search.** [The approximation theorem, search and limits](Experiment.md) include a Lean equivalence [at prescribed times](Clock.lean), a [speed growth estimate](Speed.lean) and [two transverse tests](Transverse.md) on paper. Our [search results](search/README.md) give no counterexample.

**Direct tests.** [Lean proofs and scope](Direct.md) give a short route from unbounded spatial $H^1$ norm to failure of H2 and an exact characterization by bounded solution pieces. The [one-point arithmetic criterion](Point.md) is a paper argument with [reproducible experiments](PointResults.txt).

**Previous results.** [The H1 proof, the equivalence of both H2 criteria and local existence](Progress.md) include a complete Lean derivation of the integral formula from the periodic equations. For that approach the remaining analytic input is the classical equation and time smoothness for the constructed spatially smooth fixed point. [The six tested profiles](num/Search.md) fail a necessary numerical condition. There is no verified breakdown witness.

Run `lake env python3 verify.py` for the latest modular proof chain. [Core check log](PointCheck.txt) and [four additional modules](ExtensionCheck.txt).

## Earlier results

1. [A strain inequality and a finite-resolution test](Bounds.md) gives a sufficient product threshold, a time window for possible breakdown, and a necessary growth bound at every Galerkin cutoff.
2. [Prescribing finitely many modes at two times](Pulses.md) treats initial data of any size. One can change only high frequencies to obtain global smoothness and exact matching of finitely many prescribed modes at a positive time against a global target. The perturbation is small in a specified Besov norm and can have very large kinetic energy.
3. [The exact short-time cost](Cost.md) characterizes the stress that can survive this procedure. The formula explains why removing the added frequencies by a weak limit does not give the claimed regularity for the original field.
4. [A class with arbitrarily large initial $L^3$ norm](Horizontal.md) treats the original, unmodified velocity under a directional hypothesis. The detailed argument is in German.
5. [What would refute the first-record condition H2?](Refutation.md) gives a conditional result. [Conclusion.lean](Conclusion.lean) connects unforced torus breakdown, local restart and the short-time integral formula to the negation of the exact first-record H2. The [Lean check](Check.txt) includes the spatial kernel bound from Alpöge and Buckmaster. A verified breakdown witness remains missing.

## Checking the earlier seven-module argument

In a Lean and Mathlib 4.27.0 project, run `lake env python3 inputs.py` from this directory. The [driver](inputs.py) fetches twelve files pinned by commit and SHA-256, constructs just the required modules, and checks all seven in a fresh directory. It also accepts local copies. See [the note](Refutation.md#reproduction-and-credits) for scope and credits.

## How to check the earlier auxiliary lemmas

Use Lean and Mathlib 4.27.0 in a Mathlib environment. Each file is independent.

```sh
lake env lean H2.lean
lake env lean Composition.lean
lake env lean Horizontal.lean
```

[H2.lean](H2.lean) contains thirteen auxiliary results for the first note. [Composition.lean](Composition.lean) proves the finite composition argument from a one-step hypothesis and a sum-of-squares identity. [Horizontal.lean](Horizontal.lean) proves the numerical improvement and the first-hit argument under the analytic estimates of the fourth note. All three files print their axiom dependencies. The PDE estimates, the construction of each step, the controllability theorem and the cost formula are paper proofs. They have not been verified by the Left to Solve checker.

> Check your math with MathPaperAI
