# What a one-point counterexample would have to prove

13 December 2026. AI-assisted research by @Alexispap related to [Left to Solve PR 278281](https://github.com/lefttosolve2/open-math-agents/pull/278281). **The search did not refute H2.** All claims concern the inner first-record condition for the smooth periodic unforced problem with periodic pressure and viscosity one.

## The exact result in Lean

[CloseFlow.exact](Exact.lean) proves

$$
 \neg\mathrm{H2}\quad\Longleftrightarrow\quad\texttt{CloseFlow.Certificate}.
$$

The certificate here is defined on **smooth approximations**, unlike the raw integer lattice in [Point.md](Point.md). It requires the following.

1. Choose one finite $S>0$, a common initial velocity $a$, and sequences of approximate velocities and pressures $u_n,p_n$. They are spatially periodic for $0\le t<S$. At time zero $u_n$ tends pointwise to $a$.
2. On the open strip $-S<t<S$, the joint space-time derivatives at every finite order are locally bounded, uniformly for sufficiently large $n$. More precisely, for each order and each point there is a neighborhood on which the derivatives of that order exist, are differentiable and are bounded by a common constant for all sufficiently late indices. The constants can depend on the order and point. No equation is imposed at negative time.
3. At each point of $0\le t<S$, the divergence and the momentum residual tend to zero. The [exact definitions](CloseFlow.lean) use the first and second joint derivatives. The residual is
   $\partial_t u_n+(u_n\cdot\nabla)u_n-\Delta u_n+\nabla p_n$.
4. Choose one velocity component $i$. For **every** $R$ there must be a point $x$ and time $S/2\le t<S$ such that $|u_{n,i}(x,t)|>R$ for every sufficiently large $n$. The observation may depend on $R$ but must stay fixed during refinement at this level.

For sufficiency, [CompactJets.lean](CompactJets.lean) selects compatible limits of all derivatives using a single ultrafilter finer than the tail filter. Two mean-value bounds pass differentiability to the limit. Induction proves smoothness. [CloseFlow.lean](CloseFlow.lean) passes the equations, periodicity and initial data to that same limit and produces an actual solution. The surviving observations violate the [bounded-speed consequence of H2](Consequences.lean).

Conversely, an unbounded smooth trajectory must be unbounded in at least one coordinate on its last quarter. Restart at its midpoint, so the first half supplies a smooth extension to negative time. The constant sequence of copies of the restarted solution has identically zero residuals and meets the certificate conditions. This necessity argument does not construct an unbounded trajectory.

## One point at each prescribed time

[Clock.exact](Clock.lean) proves a second equivalence in Lean. Keep conditions 1–3, choose a single $0<d\le S/2$, and replace condition 4 by

$$
 \forall j=1,2,\ldots\quad \exists x_j,i_j\quad
 |u_{m,i_j}(x_j,S-d/j^2)|>j\quad\text{for all sufficiently large }m.
$$

There is no choice of time at each individual level. Both the position and the coordinate are allowed to depend on $j$. For any fixed $j$, the point and coordinate must stay put during refinement.

Here is why prescribed times suffice. [Speed.delay](Speed.lean) proves a minimum time for a speed increase. Let $C>0$ satisfy the [spatial kernel estimate](LocalFixed.lean). If the initial speed is bounded by $M\ge1$, the solution cannot exceed $3M$ within time $(32CM)^{-2}$. Indeed, at the first contact with $3M$, the sup norm of the path $v$ would be at most $3M$. The actual integral map $P$ has Lipschitz constant at most $1/2$ on the ball of radius $4M$ over that short interval. Thus
$\|v\|=\|P(v)\|\le\|P(0)\|+\|v\|/2\le M+\|v\|/2$,
contradicting contact. This uses the integral representation only up to the contact time.

Consequently, if a smooth solution is unbounded on $[0,T)$ for finite $T$, at **each** time $t$ with $(T-t)M^2\le (32C)^{-2}$ it must exceed $M$ somewhere. Otherwise restart at $t$ and use the minimum time estimate. The earlier closed slab is bounded. Taking $M=3j$ and $d\le (32C)^{-2}/9$ gives the desired component after the same midpoint restart as above. Conversely the prescribed samples pass to the limit and force unbounded speed.

The [additional experiment](clock-search/README.md) probes this rate at two proposed endpoints $T_*=1/L$ in period-$2\pi$ coordinates. It uses $t_j=T_*(1-1/j^2)$ as a diagnostic, with a different prefactor from the certificate. Near a true singular time the exact maximum speed divided by $j$ would be bounded below by some positive constant for all sufficiently large $j$. At the higher cutoff the sampled maximum divided by $j$ fell from 202.27 to 13.97 for field 1470 and from 28.84 to 1.65 for field 166 as $j$ rose from 2 to 32. No positive lower bound is contradicted by finitely many positive samples. The calculations supply neither a proof nor an exclusion of blow-up.

## The numerical statements and their limits

[Grid.lean](Grid.lean) implements the integer scheme and proves that comparisons against all natural thresholds suffice. The observation at a fixed $N$ is at most $N^{13}$ in absolute value, including any clipping. [Transverse.lean](Transverse.lean) implements two tests that change only one component of the spatial mean. Its kernel computation verifies two full 27-step trajectories with a gap of $21824/19683>1$. The base field is a simple decaying shear. Such a finite crossing cannot establish divergence.

[PointBridge.lean](PointBridge.lean) proves two sufficient implications in Lean. In addition to conditions 1–3 above, one needs observations at **every** target level and an explicit error comparison. For example, an observed component on the period-$2\pi$ grid, multiplied by $2\pi$, must be within one of a selected component of $u_n$ on the unit torus. The second version compares a scaled transverse difference with a spatial derivative. Both use a fixed comparison site and time per level. The definitions spell out the quantifiers. Neither proof assumes the existence of the limiting solution.

The unrestricted implications from the bare numerical tests are **paper arguments** in [Point.md](Point.md) and [Transverse.md](Transverse.md). A theorem identifying those tests with H2 in Lean would still need the discrete stability, compactness and comparison proofs. No input sequence passing the infinite tests has been constructed.

## What was tried

- The [main search](search/README.md) screened 12,288 fields and 5,680 separate pressure-driven field/time pairs. Three finalists reached $N=4096$.
- A [second search](search/README.md#searching-for-a-large-response-to-the-transverse-shift) tested 2,048 odd fields at two amplitudes. Both runs selected seed 1470. Increasing $N$ to 9,261 gave scaled differences of 7.9148 and 11.1219. A separate Runge–Kutta calculation at a higher spatial cutoff likewise did not show sustained growth. These finite samples do not bound the continuum evolution.
- [A zero-mean calibration](Transverse.md#a-false-positive-with-zero-initial-mean) illustrates the danger. The exact continuous scaled difference is at most one. A 32-step simulation gives over 612 million, with no clipping. See the [replay](Calibration.txt).

In a Lean and Mathlib 4.27.0 project, run `lake env python3 verify.py`. The [fresh build](PointCheck.txt) checked 41 modules and 131 axiom reports. Four extensions, [Exact](Exact.lean), [Finalist](Finalist.lean), [Speed](Speed.lean) and [Clock](Clock.lean), were checked separately with the matching compiled dependencies, giving [nine further reports](ExtensionCheck.txt). The driver includes all 45 modules. The printed final values for seed 1470 are Lean evaluations. Admissibility of the two pairs at $N=125$ is a kernel proof. The full search was executed outside Lean.
