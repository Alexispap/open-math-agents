# What would refute the first-record condition H2?

Research note for [Left to Solve PR 278281](https://github.com/lefttosolve2/open-math-agents/pull/278281) by @Alexispap, AI-assisted, 13 December 2026.

**Conditional result.** A verified unforced torus breakdown in the sense of Alpöge and Buckmaster would refute the [first-record H2](https://github.com/Alexispap/open-math-agents/blob/0ab8b672c64c3d076a6cae6b6e5d7cb43f3d6b54/reductions/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.H2.R2.lean#L49-L63). The construction of such a breakdown is missing here. Nothing in this note verifies the numerical certificate.

## Exact scope

For a smooth unforced solution on the unit three-torus with viscosity one and periodic pressure, H2 asks for arbitrarily high levels $M$ with the following property. At a first hit of $M$ there is some peak $x$ with arbitrarily small prescribed upper bound on the integral of $|v|^3$ over the ball of radius $1/M$ about $x$. One may choose $M$ above the bound of a bounded solution, in which case it is never hit.

The Lean target is the **inner** H2 in the first-record reduction. The **outer** H2 in the [parent reduction](https://github.com/Alexispap/open-math-agents/blob/0ab8b672c64c3d076a6cae6b6e5d7cb43f3d6b54/reductions/NavierStokes.navier_stokes_existence_and_smoothness_periodic.R2.lean) asks for bounded speed on every finite interval of smooth existence.

[Conclusion.lean](Conclusion.lean) proves the following statements with all assumptions explicit.

* `witness_of_refutation` extracts one unbounded classical solution from a refutation of H2, without any further hypothesis.
* `one_trajectory` takes one such solution and its short-time integral representation with a Lipschitz heat part, and proves the negation of H2. Thus, given this representation for each unbounded solution, the two H2 propositions are equivalent.
* `not_first_record_H2` takes three arguments. They are the literal `BreakdownOnTorus` proposition, a local solution and restart property (`LocalTheory`), and the integral representation at a finite endpoint (`MildAtFiniteEnd`). It proves the negation of the exact first-record H2 without using either of the two H1 propositions as a premise.

The second and third arguments have paper proofs below. The first is a separate open input to this work. [Alpöge and Buckmaster's exported theorem](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/lean/Solution.lean#L20-L21) requires a similarity profile. Their [repository status](https://github.com/tristanbuckmaster/navier-stokes/tree/ad53419de079eb8f95f60313473374624a348546#what-is-and-is-not-here) explains the missing certificate and interval check. A result allowing an external force does not supply the required unforced example.

## Proof of the implication

**1. From failure to a classical trajectory.** Specialize [BreakdownOnTorus](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/lean/Breakdown/Defs.lean#L41-L45) to viscosity one. [Bridge.lean](Bridge.lean) proves the required direction of comparison. The divergence is the trace in the standard orthonormal basis, the Laplacian is the sum of second directional derivatives, and the gradient is reconstructed from first partials. Swap time and space. For positive times the right-domain derivative agrees with the ordinary derivative. Periodic pressure is allowed in the breakdown definition. Hence for the chosen datum there is no global solution in the sense used here.

Take compatible classical solutions on half-open slabs starting at zero, with endpoints in a nonempty set of positive times. Suppose each slice bounded in speed by $M\ge1$ admits restart for a time $\delta/M^2$ with $\delta>0$ independent of that slice. [Restart.lean](Restart.lean) glues the fields and preserves derivatives at zero and in the interior. An unbounded set of endpoints gives a global solution, a contradiction. Let $T$ be its finite supremum. At any time $t<T$ with $\|v(t)\|_\infty\le M$ and $M\ge1$ we get

$$
\delta\le M^2(T-t).
$$

Thus speed is unbounded on this very trajectory. The argument does not infer a pointwise velocity bound directly from a Fourier Sobolev norm.

**2. A necessary local drop.** [Peak.lean](Peak.lean) shows that H2 on this trajectory would force, for every $K\ge1$, arbitrarily high first hits $M$ at $t>T/2$ with a peak $x$ and two points $y,z$ in $B(x,1/(2KM))$ such that

$$
|v(t,y)|<M/2,\qquad \|D_xv(t,z)\|>KM^2.
$$

Indeed every sufficiently high level is hit, by compactness of the period cell, continuity, and unboundedness. If the first inequality failed throughout the small ball, the cubic integral would be at least $|B(0,1)|/(4K)^3$, contradicting H2 with this tolerance. The mean value estimate gives the second inequality. The two points can differ. This step uses no a priori estimate on derivatives.

**3. The heat comparison rules out this drop.** Let $r^2\le t$, and let $w$ be the heat evolution for time $r^2$ from the earlier slice at $t-r^2$. The integral formula below and the spatial kernel estimate imply, with a single $C\ge1$,

$$
\|v(t)-w\|_\infty\le CM^2r,\qquad
|w(y)-w(x)|\le CM|y-x|/r.
$$

Here the speed never exceeded $M$ through time $t$. [Duhamel.lean](Duhamel.lean) verifies measurability and the componentwise bound on the tensor, integrates the operator bound using $\int_{t-r^2}^t(t-s)^{-1/2}ds=2r$, and proves the comparison. The spatial operator bound itself is proved by the selected CertTorus proofs, with sign reversed for the equation, in `FirstRecordConclusion.spatial`.

Choose $r=1/(8CM)$, which is admissible at all sufficiently high late records. The error is at most $M/8$ and the Lipschitz constant is at most $8C^2M^2$. On the ball of radius $1/(32C^2M)$ the speed is at least $M-M/8-M/4-M/8=M/2$. This contradicts step 2 with $K=16C^2$ and proves the implication.

## Paper proofs of the two analytical inputs

**Integral representation.** Use spatial convolution on $\mathbb R^3$ against periodic extensions. For the heat kernel $G_a$ set

$$
K_{ijk}(a)=\delta_{ij}\partial_kG_a+
\int_a^\infty\partial_i\partial_j\partial_kG_b\,db.
$$

This is exactly `lerayKernel` in the [CertTorus definitions](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/lean/Breakdown/CertTorus/Defs.lean#L14-L26). The third derivative is integrable in space with norm $O(b^{-3/2})$ by Gaussian scaling. Hence each component of $K(a)$ has spatial integral norm $O(a^{-1/2})$. Its Fourier multiplier at $\xi\ne0$ is

$$
 i\xi_k e^{-a|\xi|^2}(\delta_{ij}-\xi_i\xi_j/|\xi|^2).
$$

At zero the multiplier vanishes. For a smooth periodic solution, apply the divergence-free projection to the Fourier coefficients of the momentum equation, writing transport as $\operatorname{div}(v\otimes v)$. Solve each resulting scalar linear equation between $t-r^2$ and $t$. The zero mode is constant. This gives

$$
v_i(t)=G_{r^2}*v_i(t-r^2)-
\int_{t-r^2}^t\sum_{j,k} K_{ijk}(t-s)*(v_jv_k)(s)\,ds.
$$

Smoothness on the compact time slab gives uniform rapid decay of the spatial Fourier coefficients. The kernel bound gives absolute time integrability, and the endpoint value of the integrand is irrelevant. Translation continuity and dominated convergence make the formula pointwise. Finally $\|\partial_eG_{r^2}\|_1=1/(\sqrt\pi r)$ for every unit vector $e$ by the one-dimensional Gaussian integral. This proves the required free-part estimate and `MildAtFiniteEnd`, even without the rate restriction.

**Local solutions and restart.** Choose $A\ge1$ bounding the bilinear integral operator above by $A\sqrt\tau\|u\|_\infty\|v\|_\infty$ on $[0,\tau]$, using the spatial integral bounds. The operator maps continuous periodic fields to continuous periodic fields. In elapsed-time variables translations of the input are continuous, with integrable majorant proportional to $a^{-1/2}$. The heat term is continuous at zero by uniform convergence on continuous periodic data.

For smooth divergence-free datum $g$ of sup norm at most $M\ge1$ choose $\delta=1/(64A^2)$ and $\tau=\delta/M^2$. On the closed ball of radius $2M$ in the continuous periodic space-time sup norm the integral map has image norm at most $3M/2$ and Lipschitz constant at most $1/2$. Its fixed point has divergence zero by the Fourier projection. For smoothness, the defining map is a continuous polynomial in datum and field. Its derivative in the field variable after subtracting the integral map from the identity is invertible by the geometric series. The Banach-space implicit function theorem gives smooth dependence on the datum near $g$. Apply it to the smooth family of translates $g(\cdot+h)$. By translation invariance and uniqueness the corresponding solutions are the translates of the fixed point. Taking derivatives in $h$ yields jointly continuous spatial derivatives of all orders, uniformly up to the endpoints.

Spatial coefficients now decay faster than every power, uniformly on the slab. The Fourier equations may be differentiated in time with absolutely and uniformly convergent differentiated spatial series. Repeating this argument gives all time derivatives, one-sided at zero. Recover zero-mean periodic pressure by the multiplier $-\xi_j\xi_k/|\xi|^2$ applied to $v_jv_k$ and summed over $j,k$ on nonzero modes. This recovers the classical equation and smooth pressure.

Any two smooth solutions with the same datum agree in velocity on common compact slabs by the same difference estimate on successively short subintervals, using a common finite sup bound. Zero-mean pressure then agrees as well. Choose one such solution for each available positive endpoint. Restarting at any slice and using overlap uniqueness supplies an endpoint at least $t+\delta/M^2$. The local fields can be extended arbitrarily as functions outside their slabs. This is precisely the family required by `LocalTheory`.

## Reproduction and credits

Use a Lean and Mathlib 4.27.0 project, in the directory containing the files of this note. Run `lake env python3 inputs.py`. The [driver](inputs.py) fetches twelve source files at fixed commits, checks their SHA-256 digests and compiles seven modules in a fresh directory. To use previously obtained sources run `lake env python3 inputs.py --local DIR` with the file names in the driver. [Local check log](Check.txt).

The inputs include the periodic structures from Google DeepMind's Formal Conjectures, the outer definitions by Efim S. Markov, the first-record reduction and iteration proof in PR 278281, and the definitions and spatial kernel estimates by Levent Alpöge and Tristan Buckmaster. The compatibility changes expand notation, express trace on the underlying linear map, narrow imports, expose a measurable-kernel lemma and adapt two finite-sum lemma names. The driver excludes the upstream challenge placeholders. See also [BlowupZoo's comparison](https://github.com/lean-dojo/BlowupZoo/blob/main/NavierStokes/Unforced/Clay.lean) for a related approach.

This is a local check of the selected modules. The full Alpöge–Buckmaster project, the numerical certificate, and the Left to Solve submission checker are outside this run. No priority claim is made.
