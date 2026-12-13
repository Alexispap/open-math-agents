# The exact short-time cost of a prescribed change of velocity

AI-assisted research note by @Alexispap, 13 December 2026. **Paper proof, open for checking.** We use the [one-oscillation construction and notation](Pulses.md) for the unforced incompressible Navier–Stokes equations on the unit three-torus with viscosity one. The result concerns perturbed data and is independent of any claim of singularity or global regularity for all smooth data.

## The variational formula

Let $f,g$ be smooth real divergence-free fields of the same mean. Put $d=g-f$ and fix $2<q\le\infty$. Let $K_i,L_i$ be any finite cutoff sequences tending to infinity. Consider sequences of classical solutions $u_i$ on $[0,t_i]$ with $t_i\downarrow0$, starting at $f+h_i$, where

* $h_i$ is a divergence-free trigonometric polynomial with $P_{K_i}h_i=0$ and $\|h_i\|_{B_q}\to0$,
* $\|u_i(t_i)-g\|_A\to0$ and $P_{L_i}u_i(t_i)=P_{L_i}g$.

Define the cost as the infimum of $\liminf_i\int_0^{t_i}\|u_i(t)\|_2^2\,dt$ over these sequences. This convention integrates squared velocity without a factor $1/2$. Then

$$
 \boxed{\quad
 \mathcal C(d)=
 \min_{R\ge0,\ -\mathcal P\,\mathrm{div}R=d}
   \mathrm{tr}\,R(\mathbb T^3)
 =
 \sup_{\mathrm{div}\,\phi=0,\ S\phi\le I}
   \int_{\mathbb T^3}d\cdot\phi .
 \quad}
$$

Here $R$ runs over finite, symmetric positive semidefinite matrix-valued measures, the constraint holds in distributions, and $\phi$ runs over smooth periodic test fields. $S\phi$ is their symmetric gradient and the inequality is in the sense of quadratic forms. The value is finite and strictly positive for $d\ne0$. In fact **every feasible measure** is the weak-star limit of the time-integrated stresses of such a sequence, with convergence of the costs to its trace. If $g$ gives a global smooth solution, the realizing sequence can be chosen globally smooth. The infimum is therefore unchanged by that additional requirement in this case.

### 1. Necessity

Pass to a subsequence realizing a finite lower limit. The positive stresses $R_i=\int_0^{t_i}u_i\otimes u_i\,dt$ have bounded trace mass and hence a weak-star convergent subsequence. Let its limit be $R$. Testing the equation against a smooth divergence-free $\phi$ gives

$$
 \langle u_i(t_i)-f-h_i,\phi\rangle
 =\int_0^{t_i}\langle u_i,\Delta\phi\rangle\,dt+\int S\phi:dR_i.
$$

The first term tends to zero by Cauchy-Schwarz, with a factor $\sqrt{t_i}$. It suffices first to use trigonometric tests, for which $h_i$ pairs to zero eventually. Thus $-\mathcal P\,\mathrm{div}R=d$ by equality of the Fourier coefficients. Testing against the identity matrix gives convergence of the trace masses. The argument for this lower bound does not require the Besov assumption.

A feasible smooth stress exists. Start with $-\nabla\Delta^{-1}d-(\nabla\Delta^{-1}d)^\top$ and add a sufficiently large constant multiple of $I$. Weak-star compactness on bounded trace sets now gives a minimizer.

### 2. Realizing a prescribed stress

First consider one polynomial amplitude $a$ and directions $k,b$ in [the one-oscillation formula](Pulses.md#1-one-oscillation-produces-an-explicit-impulse). The step gives the velocity displacement $-\mathcal P\,\mathrm{div}M$ and, for every continuous matrix test, convergence of the time-integrated stress to

$$
 M(x)\,dx=\frac{a(x)^2}{4\lambda^2}b\otimes b\,dx,\qquad \lambda=2\pi|k|.
$$

Indeed after rescaling, the cross and remainder terms have integrated Wiener norm $O(N^{-1}+(\log N)/N^2)$. The oscillatory part of the leading square has frequency tending to infinity and converges weakly to zero. This also holds uniformly on the compact parameter families used there, since the modulations have a fixed finite support and bounded coefficients.

Any finite sum of these stresses can be realized to arbitrary accuracy in a finite list of tests and in terminal $A$ error. Divide each amplitude by $\sqrt m$ and repeat it $m$ times as in [Section 2](Pulses.md#2-arbitrary-finite-displacements-and-separated-scales). This preserves the sum of stresses. Choose $m$ first so the final $B_q$ norm is small enough. Then select frequencies in reverse order. At each step impose the extra strict tolerances on the integrated stress, budgeting the error over the finitely many steps. On any already chosen interval the integrals against the fixed tests are continuous in the starting point by continuous dependence in $A$. Thus these tolerances give open conditions just like the terminal tolerance. Time integrals add across the intervals. This proves the claim without any estimate uniform in the number of steps. A zero amplitude may be included to ensure positive duration.

Now approximate an arbitrary feasible $R$. Write $R_\delta=e^{\delta\Delta} R+\delta I$, with the second term understood as a density. This smooth positive definite field converges weak-star to $R$ and $-\mathcal P\,\mathrm{div}R_\delta=e^{\delta\Delta}d\to d$ in $A$.

Each smooth positive definite field on the torus can be written as a finite sum $a_j(x)^2 b_j\otimes b_j$ with smooth real $a_j$ and nonzero rational $b_j$. Here are details of this familiar geometric decomposition. The six tensors generated by $e_i\pm e_j$, $i<j$, form a basis, with sum $4I$. To obtain positive coordinates at any positive definite matrix $Q$, transform the six vectors by $Q^{1/2}$. Small perturbations to rational vectors retain the basis property and strict positivity of the coordinates on a neighborhood of $Q$. Cover the compact image of the field by finitely many such neighborhoods. On their preimages choose a smooth subordinate partition by squares, obtained by normalizing bump functions by the square root of the sum of their squares. Multiply each cutoff by the square roots of the positive linear coordinates, extending by zero outside its chart. This gives the representation. For background on related decompositions see [Cheskidov and Luo, geometric lemma](https://arxiv.org/abs/2009.06596).

Each rational $b_j$ admits a nonzero perpendicular integer $k_j$. Absorb $2\lambda_j$ into the corresponding amplitudes. Approximate the amplitudes by trigonometric polynomials in the weighted Fourier norm $\sum_n(1+|n|)|\widehat a(n)|$. This is an algebra, and the projected divergence maps it continuously to $A$. Thus we can approximate $R$ both in any given finite list of weak tests and in projected divergence in $A$ by the polynomial stresses just treated.

### 3. Exact final coefficients without extra limiting cost

At step $i$ include the identity and the first $i$ elements of a countable dense set of continuous matrix tests of sup norm at most one. Let $z$ vary in a closed radius-$\rho_i$ ball of the finite-dimensional mean-zero, real divergence-free space of Fourier indices $|n|\le L_i$. Choose $\rho_i\downarrow0$ small enough as described below.

For the additional displacement $z$ use the same six fixed rank-one directions as in the polynomial displacement proof. Each scalar Fourier coefficient $c$ of the required amplitudes squared depends linearly on $z$. With sine handled by a phase shift, use

$$
 \tfrac{|c|}{2}\big((\mathrm{sgn}(c)+\cos\theta)^2+\sin^2\theta\big)=c\cos\theta+|c|.
$$

Both square-root amplitudes are continuous in $c$ at zero, using value zero there. The added constant disappears under divergence. The total additional positive trace is at most $C_{L_i}\rho_i$, so we may require it to be less than $1/i$. For each $i$, first approximate the original stress to within $1/i$ on the listed tests and its displacement $d$ to within $\rho_i/3$ in $A$. Add the correction family. Use the finite construction with common frequencies and time for this compact family, terminal error less than $\rho_i/3$, test errors less than $1/i$, perturbation norm less than $1/i$, and carriers above $K_i$. The time can be less than $1/i$ and less than half the preceding time.

Now $u_z(t_i)$ is within $2\rho_i/3$ of $g+z$. The map $z\mapsto z-P_{L_i}(u_z(t_i)-g)$ takes the closed ball into itself. A Brouwer fixed point yields the required exact coefficients and convergence to $g$ in $A$. Taking $\rho_i$ small enough for stability at $g$ gives global smoothness when $g$ is global. The trace tests bound the matrix masses uniformly, so convergence on the dense set gives full weak-star convergence. This proves sufficiency and the first equality.

### 4. Duality and an explicit example

The image under $-\mathcal P\,\mathrm{div}$ of positive measures with trace mass at most one is compact and convex in the weak distribution topology. Its support function at a smooth divergence-free $\phi$ is $\max(0,\max_x\lambda_{\max}(S\phi(x)))$, by placing a rank-one point mass in a maximizing eigenvector direction or using the zero measure. For any positive number $a$ below the minimum, separate $d$ from $a$ times this compact convex set by a continuous linear functional. This is pairing against a smooth test, which we can project to be divergence-free. The support function must be positive since a feasible stress of finite mass exists. Normalizing the test to support value one yields a dual value greater than $a$. The converse follows by integration against any feasible $R$. This proves the second equality. For $d\ne0$ a sufficiently small positive multiple of $d$ is a dual test with strictly positive value.

For $d(x)=(0,A\sin(2\pi x_1),0)$ the value is exactly

$$
 \mathcal C(d)=\frac{2|A|}{\pi^2}.
$$

Indeed average a feasible stress over $x_2,x_3$. Its $12$ entry must then be $r(x_1)=A\cos(2\pi x_1)/(2\pi)+c$ for a constant $c$, since the second component at those nonzero frequencies is unchanged by the projection. Positivity forces the trace mass to be at least $2\int|r|$. The minimum over $c$ occurs at zero by symmetry and convexity. Set $R_{11}=R_{22}=|r|$, $R_{12}=R_{21}=r$ and all other entries zero with $c=0$. This positive stress is feasible since the extra first component is a gradient. Its trace attains the stated value.

## 5. The sharp asymmetry factor

Reversing the velocity change can cost up to twice as much, and the factor two cannot be improved even for smooth changes.

$$
 \mathcal C(-d)\le2\mathcal C(d),\qquad
 \sup_{d\ne0}\frac{\mathcal C(-d)}{\mathcal C(d)}=2.
$$

Indeed $R\mapsto(\mathrm{tr}\,R)I-R$ preserves positivity, reverses the projected divergence, and doubles the trace. To see sharpness let $B=\mathrm{diag}(-2,1,1)$, $p(x)=-x\times(Bx)/3$ in a small Euclidean chart, so $\mathrm{curl}\,p=Bx$. Fix a radius $R_0$ inside the chart and let $r\downarrow0$. Choose a smooth radial cutoff $\chi$ equal to one for $|x|\le r$ and zero for $|x|\ge R_0$, with values in $[0,1]$. Using a fixed smooth transition as a function of $\log(|x|/r)/\log(R_0/r)$ gives

$$
 |x||\nabla\chi|+|x|^2|\nabla^2\chi|\le C/\log(R_0/r).
$$

Then $\phi=\mathrm{curl}(\chi p)$ has $S\phi=B$ on the inner ball and $S\phi=\chi B+O(1/\log(R_0/r))$ uniformly by the product rule. Choose a smooth nonnegative density $\zeta$ of mass one supported in the inner ball and $R=\zeta e_1\otimes e_1$. With $d=-\mathcal P\,\mathrm{div}R$ we have $\mathcal C(d)\le1$. Testing $-d$ with $\phi$ divided by $1+C'/\log(R_0/r)$ for a sufficiently large fixed $C'$ gives $\mathcal C(-d)\ge2/(1+C'/\log(R_0/r))$. These smooth $d$ prove sharpness. Both directions can be realized using global smooth solutions by choosing the final target zero and the initial background equal to minus the desired change.

Finally, every optimal stress has rank at most two almost everywhere with respect to its trace measure. Write $R=B_0\,\mu$ for $\mu=\mathrm{tr}\,R$. Subtracting $\lambda_{\min}(B_0)I\,\mu$ preserves positivity and projected divergence. Minimality forces $\lambda_{\min}(B_0)=0$ almost everywhere.

**Scope.** The formula gives an obstruction to removing the high-frequency perturbation by a weak limit. A nonzero change of velocity in vanishing time requires a strictly positive integrated stress cost, even though the initial perturbations can tend to zero in $B_q$. It does not show that the unmodified smooth datum has a global solution or develops a singularity.
