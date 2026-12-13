# The first-record criterion and the periodic flow equation

Research follow-up by @Alexispap with AI assistance, 13 December 2026.
[Left to Solve PR 278281](https://github.com/lefttosolve2/open-math-agents/pull/278281) contains the [standalone proof of the increment estimate H1](https://github.com/Alexispap/open-math-agents/blob/48f72718b49201771a375c3d966a945f196a80be/proofs/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R2.H1.lean).
**H2 remains open.** The following results refer to the unforced, unit-viscosity problem with periodic pressure. The data can be arbitrarily large.

## What Lean proves unconditionally

* [The classical integral formula](Identity.lean) holds on every regular slab. [Consequences.lean](Consequences.lean) proves the entire premise `FirstRecordConclusion.MildAtFiniteEnd` of the earlier argument. The rate assumption in that premise is unnecessary.
* [The spatial increment estimate](FirstDifference.lean) proves the literal inner H1. The proof in the PR imports the parent reduction and Mathlib only. Its Gaussian and projection estimates are proved within the file. The modular reproduction here independently uses the estimates from CertTorus.
* [The two H2 criteria are equivalent](Consequences.lean). The first-record condition in the inner reduction holds exactly when every smooth periodic trajectory is bounded in speed on its half-open finite interval. Equivalently, a disproof requires and suffices to give a single unbounded admissible trajectory. Both directions are proved. No solution is postulated.
* [Every such unbounded trajectory precludes global existence for its own datum](Obstruction.lean). The proof restricts a hypothetical global solution to a slightly longer interval and uses velocity uniqueness on the overlap. Its speed is bounded on the compact time slab by spatial periodicity.
* [A spatially smooth local mild solution exists](LocalSpatial.lean). There is a universal $δ>0$. Given $M≥1$ bounding the initial speed, for **every** $0<T≤δ/M^2$ there is a periodic fixed point on $[0,T]$ with speed at most $2M$. [Every iterated spatial directional derivative](LocalDerivatives.lean) is jointly continuous and uniformly bounded up to both endpoints. These derivative bounds can depend on the datum. The lifespan estimate deteriorates as $M$ increases.

## Why this gives H1 and what it says about H2

Fix a smooth solution $v$ and a backward time interval $[t-r^2,t]$ with speed bounded by $M$. The heat part at time $t$ has Lipschitz constant at most $LM/r$. Translating the quadratic stress by a displacement $h$ changes its tensor norm by at most $2MD$, where $D$ is the largest velocity increment for that same $h$ over the slab. Periodicity gives a maximizer. The projected divergence kernel costs $C/\sqrt{t-s}$, so integration gives
$$
 |v(x+h,t)-v(x,t)| \le LM|h|/r+4CMrD.
$$
This proves H1 with the larger of $1,L,4C$. The key is that no derivative falls on the kernel of this last difference.

To derive the representation itself, [differentiate the backward heat path](MildDerivative.lean) at interior times. The [Gaussian integrations by parts](MildSlice.lean) cancel diffusion. At fixed fluid time $s$, the [pressure Poisson equation](MildPoisson.lean) gives
$$
 \partial_\rho(G_\rho * \partial_i p)
 = -\sum_{j,k}\partial_i\partial_j\partial_k G_\rho*(v_jv_k).
$$
[Three spatial integrations by parts](Mixed.lean), [absolute integrability](Pressure.lean), and [decay as the heat parameter tends to infinity](PressureLimit.lean) justify the pressure tail. [Normalization and rescaling](Endpoint.lean) handle the time endpoints. All these steps are included in the Lean check.

At a peak of height $M$ reached with past speed at most $M$, suppose $M≥1$ and $t≥1/M^2$. Apply the parent reduction's `increment_bound` with the proved H1 and H3. If $B$ is the H1 constant, one gets a spatial Lipschitz bound $8B^2 M^2$ at that time. The speed stays above $M/2$ in the ball of radius $1/(16B^2 M)$. Thus the local cubic integral is at least $|B_1|/(32B^2)^3$. On an unbounded trajectory this contradicts H2 at sufficiently high first hits. On a bounded trajectory the quantifier over levels in H2 can always select a level never reached.

## What the local construction still needs

[The fixed point map](LocalMap.lean) acts on bounded continuous paths. [Contraction](LocalFixed.lean) gives existence on a short interval. [Translations](LocalRegular.lean) give periodicity. The [free translated term](LocalTranslation.lean) is smooth in the path norm. [Polarization and the Banach inverse function theorem](LocalSmooth.lean) give smooth dependence on spatial translations. Every classical flow restricts to a fixed point on shorter closed intervals, which yields uniqueness of classical velocities. [Gluing and pressure normalization](Local.lean) are also proved.

The remaining analytic input in [MainResult.lean](MainResult.lean) is `LocalSlab.Bootstrap`. Given the constructed type of spatially smooth periodic fixed point, one must recover a periodic pressure and time smoothness, and verify the classical equation up to time zero. [A paper argument](Bootstrap.md) is supplied for review. The step has no Lean proof here. Even after it, a disproof via this route needs a genuine example of failure of global existence. [The upstream formalization](https://github.com/tristanbuckmaster/navier-stokes#what-is-and-is-not-here) explains its input and the missing computation.

## Numerical experiment

[Six independent trial fields](num/Search.md) were optimized and checked again on doubled grids. For these six stored fields a pressure-independent exterior test yields a lower bound of at least $3$ on the residual norm, even with an auxiliary force supported in the ball of radius 32,768. The Appendix B parameter bounds together with (7.23)–(7.24) require a norm below $1/8$.

[Certificate.lean](Certificate.lean) proves the incompatibility from the exact pairings and scalar hypotheses. The analytic pairing identities and their rational polynomial evaluation are outside Lean. [Replay log](num/Replay.txt). This rejects these particular candidates under the stated restriction. It gives no obstruction to other fields or the authors' data. The experiment produced no positive numerical certificate.

## Reproduction

In a Lean and Mathlib 4.27.0 project, run `lake env python3 verify.py` from this folder, or add `--local DIR` with the twelve pinned input files. The [driver](verify.py) reconstructs the periodic statements and spatial estimates from hashed sources in a temporary directory. [Build and axiom log](CheckNext.txt). The [earlier note](Refutation.md#reproduction-and-credits) describes the external inputs and compatibility changes. The independent single-file H1 submission was also checked with the repository linter and against a local build of the exact inner reduction with a reduced import set. The project checker determines official acceptance.
