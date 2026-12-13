# Unforced periodic Navier–Stokes and H2

Supplementary research notes for [Left to Solve PR 278281](https://github.com/lefttosolve2/open-math-agents/pull/278281), 13 December 2026. **H2 for arbitrary, unchanged smooth initial data remains unresolved here.** These notes are AI-assisted mathematical arguments for review, separate from the formal submission.

1. [A strain inequality and a finite-resolution test](Bounds.md) gives a sufficient product threshold, a time window for possible breakdown, and a necessary growth bound at every Galerkin cutoff.
2. [Prescribing finitely many modes at two times](Pulses.md) treats initial data of any size. One can change only high frequencies to obtain global smoothness and exact matching of finitely many prescribed modes at a positive time against a global target. The perturbation is small in a specified Besov norm and can have very large kinetic energy.
3. [The exact short-time cost](Cost.md) characterizes the stress that can survive this procedure. The formula explains why removing the added frequencies by a weak limit does not give the claimed regularity for the original field.
4. [A class with arbitrarily large initial $L^3$ norm](Horizontal.md) treats the original, unmodified velocity under a directional hypothesis. The detailed argument is in German.

## How to check the auxiliary lemmas

Use Lean and Mathlib 4.27.0 in a Mathlib environment. Each file is independent.

```sh
lake env lean H2.lean
lake env lean Composition.lean
lake env lean Horizontal.lean
```

[H2.lean](H2.lean) contains thirteen auxiliary results for the first note. [Composition.lean](Composition.lean) proves the finite composition argument from a one-step hypothesis and a sum-of-squares identity. [Horizontal.lean](Horizontal.lean) proves the numerical improvement and the first-hit argument under the analytic estimates of the fourth note. All three files print their axiom dependencies. The PDE estimates, the construction of each step, the controllability theorem and the cost formula are paper proofs. They have not been verified by the Left to Solve checker.

> Check your math with MathPaperAI
