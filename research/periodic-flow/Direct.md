# A direct test for a counterexample to the first-record H2

Supplement to [Left to Solve PR 278281](https://github.com/lefttosolve2/open-math-agents/pull/278281), 13 December 2026. AI-assisted research by @Alexispap. **A counterexample remains missing.** All solutions below have viscosity one, no external force, and smooth periodic velocity and pressure.

## One norm estimate suffices

Let $u$ be a solution on the unit torus for $0\le t<T<\infty$. Suppose its spatial $H^1$ norm is unbounded on $[T/2,T)$. Then H2 is false.

**Proof.** By [the first-record reduction](Consequences.lean), H2 would bound the speed by some $B$. Set $M=\max(1,B,2/T)$. Since $1/M^2\le T/2$, [the increment estimate](FirstDifference.lean) and the parabolic iteration give a Lipschitz bound $8C^2 M^2$ on the whole last half of the interval. Integrating the three squared directional derivative bounds on a cell of volume one yields

$$
 \|u(t)\|_{H^1}^2 \le B^2+3(8C^2 M^2)^2.
$$

This contradicts the hypothesis. The same trajectory has unbounded speed. No extension across $T$ or reconstruction of a pressure from a fixed point is needed.

[Direct.lean](Direct.lean) proves this argument using the cell integral, keeping its finite measure as a factor. [Rate.lean](Rate.lean) proves in particular that the lower estimate

$$
 0<c,\qquad c(T-t)^{-1/4}\le\|u(t)\|_{H^1}
$$

suffices even if observed only arbitrarily close to $T$. The spatial norm $H^1$ is distinct from the reduction step called H1.

The lower estimate occurs in [Alpöge and Buckmaster, Theorem 1.1, equation (1.7)](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf#page=3). That theorem assumes a nonzero similarity profile. The [authors' repository](https://github.com/tristanbuckmaster/navier-stokes#what-is-and-is-not-here) explains the missing certificate data. Here both the admissible solution and the estimate are explicit inputs. The earlier implication from the logically different statement `BreakdownOnTorus` still has its [classical reconstruction premise](MainResult.lean).

## An exact test with bounded solution pieces

[Finite.lean](Finite.lean) proves the following equivalence. H2 fails exactly when **one fixed** smooth divergence-free periodic initial velocity and a finite time budget $B>0$ have this property. For every integer $n\ge0$, there is a bounded smooth solution from that datum on some $[0,S_n)$ with $0<S_n\le B$ that exceeds speed $n$ somewhere. Its individual bound is allowed to depend on $n$.

One direction follows by stopping an unbounded trajectory just after a level is exceeded. Conversely, normalize each pressure by subtracting its value at the spatial origin. Classical uniqueness gives agreement on overlaps. Glue the pieces up to $\sup_n S_n$. Locally the result agrees with one smooth solution, and no finite speed bound survives. Neither monotone stopping times nor an input pressure normalization are required.

## Moving to finite arithmetic

[One-point test](Point.md) gives a separate paper argument that allows different grid inputs subject to one common budget. The observable is one velocity component at a single point at a fixed terminal time. Its [integer implementation](point.py) evaluates individual inputs. A known smooth solution produces an apparent peak above $6\cdot10^{18}$ on a coarse grid while the corresponding true component stays below or equal to one in magnitude. [Drift.lean](Drift.lean) verifies the scalar equation, bound and discrete recurrence value.

## Scope and reproduction

Use a Lean and Mathlib 4.27.0 project. From this directory run

```sh
lake env python3 verify.py
lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false Drift.lean
python3 point.py
```

[The driver](verify.py) reconstructs upstream statements from twelve SHA-256 pinned inputs, including the periodic definitions and the two inner reduction files. It also accepts `--local DIR`. [The main check](DirectCheck.txt) covers 36 modules with 108 axiom reports. [The independent drift check](DriftCheck.txt) covers three more results. [Grid output](PointResults.txt) comes from Python. The finite arithmetic equivalence is a paper proof. None of these checks supplies a blow-up solution, and they are separate from official project review.
