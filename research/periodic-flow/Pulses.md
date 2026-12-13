# Prescribing finitely many modes of a globally smooth flow at two times

AI-assisted research note by @Alexispap, 13 December 2026. **Paper proof, open for checking.** This does not decide H2 for the original, unmodified initial field.

Consider the unforced incompressible Navier–Stokes equations on $\mathbb T^3=\mathbb R^3/\mathbb Z^3$ with viscosity one. Write $\mathcal P$ for Leray projection, $S_t$ for the smooth solution map where defined and $P_L$ for projection onto Fourier indices $|n|\le L$. All fields are real. Use the Wiener norm $\|f\|_A=\sum_n|\widehat f(n)|$ and the usual smooth dyadic decomposition on nonzero frequencies. Put

$$
 \|h\|_{B_q}=\big\|(2^{-j}\|\Delta_j h\|_\infty)_j\big\|_{\ell^q}
 \qquad (B_q=\dot B^{-1}_{\infty,q}).
$$

We only measure mean-zero perturbations in this norm. All controls below consist of a **single change to the initial data**. There is no subsequent force.

## Statements

Let $f$ be any smooth divergence-free velocity, with no bound on its size. Let $2<q\le\infty$, let $K,L$ be finite cutoffs, and let $\epsilon>0$.

1. For every smooth divergence-free $g$ of the same mean as $f$, and every $\eta,\tau>0$, there is a divergence-free trigonometric polynomial $h$ with $P_K h=0$ and $\|h\|_{B_q}<\epsilon$ such that the smooth solution from $f+h$ exists up to a time $0<t<\tau$ and

   $$
   \|S_t(f+h)-g\|_A<\eta,\qquad P_L S_t(f+h)=P_Lg.
   $$

   If $g$ generates a global smooth solution, $h$ can be chosen to give global smoothness as well. In particular every finite list of compatible initial modes, however large, has a globally smooth completion. If $f$ is a polynomial, so is the completion.
2. Suppose $g$ generates a global smooth solution. For any **fixed** $T>0$ and $0<\delta\le T$, one can instead require global smoothness and

   $$
   P_L S_T(f+h)=P_L S_Tg,\qquad \sup_{t\ge\delta}\|S_t(f+h)-S_tg\|_A<\eta.
   $$

   Taking $g$ constant makes the nonzero low modes vanish exactly at the chosen time.
3. For the short-time transfer in part 1, the perturbation can occupy at most $C\epsilon^{-1/(1/2-1/q)}$ dyadic bands for $0<\epsilon<1$, with $1/\infty=0$. Here $C$ may depend on the fixed data, $q$, cutoffs and accuracy. If a fixed nonzero Fourier coefficient must change by a fixed positive amount as $t\downarrow0$, this power is necessary. For $1\le q\le2$, no such rapid change of a fixed mode is possible with $\|h\|_{B_q}\to0$.
4. Given a compact family in $A$ of smooth divergence-free fields of a common mean, the perturbation producing global regularity can be chosen continuously as a function of **finitely many** initial coefficients, with common finite Fourier support above $K$. This also works for a family of smooth fields with compact closure in $A$.

The assertion in 3 concerns a specified low-mode change. It says nothing about necessity of a particular perturbation size for global existence alone. The scale of the largest frequency in our proof can be extremely large.

## 1. One oscillation produces an explicit impulse

We recall some local facts to specify the estimates used below. The Wiener algebra is a Banach algebra by convolution. For tensors use the Frobenius norm on each Fourier coefficient. The operator $e^{s\Delta}\mathcal P\,\mathrm{div}$ has norm at most $C s^{-1/2}$ in $A$ by its multiplier. The mild integral equation is locally contractive in $C([0,t];A)$ with existence time at least $c/\|f\|_A^2$ for nonzero $f$. It has continuous dependence and is differentiable in the datum on any compact interval of existence, by contraction and differentiation of a quadratic integral map on successive short subintervals. Smooth data remain smooth on such intervals, by the heat weights in [Section 5 of the companion note](Bounds.md#5-quantifiers-and-continuation). The usual pressure of mean zero is recovered from the gradient part of the nonlinearity.

Fix a real scalar trigonometric polynomial $a$, a nonzero $k\in\mathbb Z^3$ and $b\in\mathbb R^3$ with $b\cdot k=0$. Write $\lambda=2\pi |k|$ and define

$$
 h_N=N\mathcal P[a(x)b\cos(2\pi Nk\cdot x)],\qquad
 t_N=S/N^2,\qquad S=c_0\log N,\quad c_0>\lambda^{-2}.
$$

For large integral $N$ this has zero mean. We claim that for any fixed smooth divergence-free $f$,

$$
 S_{t_N}(f+h_N)\ \longrightarrow\ f-\frac{\mathcal P\,\mathrm{div}(a^2 b\otimes b)}{4\lambda^2}
 \quad\text{in } A. \tag{1}
$$

The convergence and existence up to $t_N$ are uniform for $f$ in compact subsets of the divergence-free subspace of $A$ (using the mild solution for nonsmooth data) and $a$ in bounded subsets of one finite-dimensional polynomial space.

Use fast time $s=N^2t$, $D_N=N^{-1}\nabla$, $U(s)=N^{-1}S_{s/N^2}(f+h_N)$. The equation is

$$
 U_s=D_N^2U-\mathcal P D_N\cdot(U\otimes U),\qquad
 U(0)=f/N+\mathcal P W(0),
$$

where $D_N^2=N^{-2}\Delta$ and $W(s)=e^{-\lambda^2s}a b\cos(2\pi Nk\cdot x)$. Write $H_N(s)=e^{s D_N^2}$. The bilinear Duhamel kernel still has norm at most $C s^{-1/2}$ uniformly in $N$.

Put $R=U-W$. On the finitely many frequencies $\pm Nk+\ell$ of $W(0)$ the projection changes $b$ by $O(N^{-1})$, and the heat rates differ from $\lambda^2$ by $O(N^{-1})$. For large $N$ the rates are at least $\lambda^2/2$. Consequently

$$
 \|H_N(s)\mathcal P W(0)-W(s)\|_A
 \le C N^{-1}(1+s)e^{-\lambda^2s/2}.
$$

Although $W$ need not be divergence-free, the tensor derivative is exactly

$$
 D_N\cdot(W\otimes W)=\frac{e^{-2\lambda^2s}}{2N}
 (1+\cos(4\pi Nk\cdot x))\,\mathrm{div}(a^2 b\otimes b)
$$

because the derivative of the carrier is killed by $b\cdot k=0$. Hence $r(s)=\|R(s)\|_A$ satisfies, throughout its existence interval,

$$
 r(s)\le C_0/N+C_1\int_0^s
 \frac{e^{-\lambda^2\sigma}r(\sigma)+r(\sigma)^2}{\sqrt{s-\sigma}}\,d\sigma.
$$

Here is a uniform bootstrap on the growing interval $[0,S]$. While $r\le M/N$, absorb the quadratic integral into the constant term at cost $2C_1 M^2\sqrt S/N^2\le C_0/N$ for any fixed $M$ and large $N$. Choose $s_0$ so that the part of the linear kernel with $\sigma\ge s_0$ has integral at most $1/2$, including $C_1$, uniformly in $s$. This is possible by extracting $e^{-\lambda^2s_0}$ and splitting the remaining integral into $s-\sigma\le1$ and $s-\sigma>1$. On $[0,s_0]$ take finitely many subintervals of length $l$ with $2C_1\sqrt l<1/2$. On each, the earlier part is at most $2C_1\sqrt{s_0}$ times the previous supremum. Induction gives $r\le C_2/N$ there, independently of $M$. On the remaining interval the early kernel has the same bound and the late part is absorbed. This yields $r\le C_3/N$ independently of $M$. Choosing $M$ strictly larger than these bounds and $C_0$ closes the bootstrap by continuity. Local continuation in $A$ rules out earlier failure.

Evaluate the mild equation for $N U(S)$. The free background $H_N(S)f$ tends to $f$, uniformly on compact sets, and the free carrier tends to zero by the preceding heat estimate and $N e^{-\lambda^2 S}\to0$. Terms with one or two factors $R$ have total norm bounded by

$$
 C\int_0^S e^{-\lambda^2\sigma}(S-\sigma)^{-1/2}\,d\sigma+C\sqrt S/N=o(1).
$$

For the first integral split at $S/2$. In the pure $W$ term, the part near $\pm 2Nk$ vanishes by heat decay, since its rates are at least $\lambda^2$ for large $N$. On the fixed low frequencies $H_N(S-\sigma)$ tends uniformly to the identity. The remaining factor is $\tfrac12\int_0^\infty e^{-2\lambda^2\sigma}d\sigma=1/(4\lambda^2)$ with a minus sign from Duhamel. This proves (1).

## 2. Arbitrary finite displacements and separated scales

Given a mean-zero divergence-free trigonometric polynomial $d$, put

$$
 M=-\nabla\Delta^{-1}d-(\nabla\Delta^{-1}d)^\top,\qquad
 -\mathcal P\,\mathrm{div}\, M=d.
$$

The six tensors $b\otimes b$ for $b=e_i$ and $b=e_i+e_j$ with $i<j$ form a real basis of the symmetric matrices. For each choose a coordinate vector $k\perp b$. Expand $M$ in this basis. Each scalar coefficient times $4\lambda^2$ is a sum of squares of real trigonometric polynomials up to an additive constant. Indeed for any real coefficient $c$ and phase $\theta$,

$$
 ((c+\cos\theta)/\sqrt2)^2+(\sin\theta/\sqrt2)^2
    =c\cos\theta+(1+c^2)/2.
$$

Shift the phase to handle sine terms. Constants are killed by divergence. This construction uses fixed supports and continuous amplitudes for a bounded family of $d$ in a fixed polynomial space. Thus $d$ is exactly a finite sum of impulses from (1).

For a positive integer $m$, replace each amplitude by $m$ copies divided by $\sqrt m$. The sum of impulses is unchanged. Call them $d_1,\ldots,d_J$, with $J=J_0 m$. Write $f_0=f$ and $f_j=f_{j-1}+d_j$.

**Choose frequencies in reverse order.** First choose an oscillation $h_J$ so that the solution from $f_{J-1}+h_J$ reaches a prescribed open neighborhood of $f_J$ at a fixed time $t_J<\tau/J$. At step $j$ the later oscillations are fixed. Apply (1) with background $f_{j-1}+\sum_{i>j}h_i$. At time $t_j<\tau/J$ this puts the solution from $f_{j-1}+\sum_{i\ge j}h_i$ arbitrarily close to $f_j+\sum_{i>j}h_i$. By continuous dependence this suffices for the previously chosen evolution over the remaining time. More precisely, for a tolerance $\eta$ on the final error, the inverse image of that open condition under the remaining solution map is open in the product of parameter and initial-data spaces. It contains the compact graph of the ideal post-step data and so contains a uniform tube around it. The same proof works for a continuous compact family of parameters with common choices of the frequencies and times. No uniformity as $m\to\infty$ is needed.

This gives a single initial perturbation $h=\sum h_j$ and time $t_*=\sum t_j<\tau$ with terminal value within $\eta$ of $f+d$. Each carrier can be chosen far above $K$ with its dyadic bands disjoint from all later carriers. Each occupies at most a fixed number of bands with $2^l\asymp N|k|$, since the modulation has fixed bandwidth and the Leray projection preserves support. Its Wiener norm is bounded by $C N/\sqrt m$. Therefore

$$
 \|h\|_{B_q}\le C m^{1/q-1/2}.
$$

The constants are independent of $m$ and the chosen frequencies. In particular the band count is $O(m)$, where $m$ can be taken of order $\epsilon^{-1/(1/2-1/q)}$.

## 3. Exact matching and global persistence

All compact families below consist of divergence-free fields of fixed mean. The mean is preserved. Translation by a common mean drift is an isometry of $A$.

**Stability near a global solution.** If the smooth solution from $g$ is global, it eventually enters a small Wiener ball about its mean. Indeed the energy identity gives $\int_0^\infty E<\infty$ for $E=\|\nabla u\|_2^2$. By Section 3 of [Bounds.md](Bounds.md), $E'+D/2\le E^3$ with $D=\|\Delta u\|_2^2\ge4\pi^2 E$. At some time $E<1$, after which $E'+D/4\le0$. Thus $D$ is integrable on the tail, and the bound $\|u-\bar u\|_A^2\le\sqrt{ED}/6$ gives small Wiener norm at some time.

After removing the common mean, the derivative heat kernel on nonzero frequencies is bounded as an operator on $A$ by $C s^{-1/2}e^{-2\pi^2 s}$. This is integrable on the whole half-line, so the mild map contracts on a small ball of bounded continuous trajectories in $A$. Restart there. Combining with finite-time stability shows that nearby data of the same mean give global solutions and the map to bounded trajectories is continuous at $g$ in the uniform $A$ norm. In fact $S_tg$ tends to its mean in $A$ by the same small-data contraction on functions tending to zero. This also follows by iterating the mild map, since convolution with an integrable kernel preserves vanishing at infinity. In particular this orbit is uniformly continuous.

**Short time.** Let $E_L$ be the finite-dimensional real space of divergence-free, mean-zero polynomials in the range of $P_L$. Let $z$ run over a closed $A$ ball of radius $\rho>0$ in $E_L$, with $3\rho<\eta$. In the global case choose $3\rho$ within the stability radius at $g$. Take $R\ge L$ so large that the $A$ tail of $g-f$ beyond $R$ has norm less than $\rho/2$. Apply Section 2 for the family

$$
 d_z=P_R(g-f)+z
$$

with terminal error less than $\rho/2$, using common times and continuous perturbations $h_z$. At the common time $t_*$ the terminal field $u_z$ satisfies $\|u_z-g-z\|_A<\rho$. The continuous map $z\mapsto z-P_L(u_z-g)$ takes the closed ball into itself. A Brouwer fixed point gives exact matching. All these terminal fields lie in the stability neighborhood if $g$ was global. This proves part 1.

For part 4 take a compact closure of backgrounds with common mean $c$. The $A$ tails are uniformly small above a single cutoff $R$. Apply Section 2 with $d_f=-P_R(f-c)$ and a sufficiently small common target error. The construction of $h$ uses only $P_R f$ after the frequencies and times have been chosen uniformly for the family. Every terminal field is in the small-data ball about $c$. For example one can take all smooth fields of a fixed mean with $\sum_{n\ne0}|n|^{2s}|\widehat f(n)|^2\le B^2$ for arbitrary finite $B$ and $s>3/2$, by Cauchy-Schwarz on the Fourier tails. No bound independent of the family on the necessary carrier frequencies is asserted.

**Prescribed positive time.** We justify the extra freedom needed for part 2. At a smooth background $g$ the derivative in smooth mean-zero divergence-free directions of $g\mapsto P_L S_Tg$ maps onto $E_L$. To see this, write $v(t)=S_tg$. The linearization is

$$
 w_t+\mathcal A w=\mathcal B(t)w,\quad
 \mathcal A=-\Delta,\quad \mathcal B(t)w=-\mathcal P[(v\cdot\nabla)w+(w\cdot\nabla)v].
$$

Work in the mean-zero divergence-free subspace of $L^2$. If $\ell\in E_L$ annihilates the image, solve $p_s+\mathcal A p=\mathcal B(T-s)^*p$ with $p(0)=\ell$. The adjoint right side is the projection onto that subspace of $(v\cdot\nabla)p-(\nabla v)^\top p$ at $T-s$. It is bounded in $L^2$ by $C(\|\nabla p\|_2+\|p\|_2)$. Smooth existence on $[0,T]$ follows by the linear mild equation in each $H^m$, $m\ge1$, since the smooth coefficients map $H^m$ to $H^{m-1}$ and one derivative of heat smoothing costs $C(1+s^{-1/2})$. Duality gives $p(T)=0$.

For completeness this forces $\ell=0$. Up to a first zero of a nonzero solution, put $Q=\langle\mathcal A p,p\rangle/\|p\|_2^2$, $B=\mathcal B(T-s)^*p$. Differentiation gives

$$
 Q'=\frac{-2\|(\mathcal A-Q)p\|_2^2+2\langle(\mathcal A-Q)p,B\rangle}{\|p\|_2^2}
 \le C(1+Q).
$$

Thus $Q$ is bounded, and $(\log\|p\|_2^2)'\ge-2Q-2C(1+\sqrt Q)$ rules out a first zero. This proves surjectivity. Since the image is finite-dimensional, there is a linear right inverse $J:E_L\to C^\infty$ into smooth mean-zero divergence-free fields, obtained by picking preimages of a basis.

For small $\rho$, differentiability implies

$$
 \|P_L(S_T(g+Jz)-S_Tg)-z\|_A<\rho/4
 \qquad (\|z\|_A\le\rho).
$$

Choose the ball so that the trajectories from $g+Jz$ are uniformly within $\eta/3$ of the trajectory from $g$ on the half-line. Use Section 2 again, now with displacement $P_R(g+Jz-f)$, making $R$ large and the terminal error small. Uniformly in $z$ the post-oscillation datum at $t_*<\delta/2$ is arbitrarily close to $g+Jz$ in $A$. The stability just proved and compactness make the subsequent trajectories uniformly close to those from $g+Jz$. The common time $t_*$ can be arbitrarily short. Translations by $t_*$ of the latter trajectories change them uniformly little because they form a compact family of uniformly continuous trajectories. Hence we can arrange the total error against $S_t(g+Jz)$ for $t\ge\delta$ to be less than $\min(\rho/4,\eta/3)$. Apply Brouwer to $z\mapsto z-P_L(S_T(f+h_z)-S_Tg)$ on the ball. This proves part 2, including the asserted exact equality.

## 4. Why the number of bands matters

Here we use the local [Koch–Tataru bilinear estimate](https://math.berkeley.edu/~tataru/papers/nas.pdf), in the periodic form in [Chen, Liu and Yin, §4.2, equations (4.1) and (4.2)](https://arxiv.org/pdf/2611.25612). For $0<s\le1/16$ write

$$
 Y(s)=\sup_{0<r\le s}\sqrt r\,\|u(r)\|_\infty+
 \sup_{x,\,0<r\le\sqrt s}
 \left(r^{-3}\int_0^{r^2}\int_{B(x,r)} |u|^2\right)^{1/2}.
$$

For a smooth solution from $f+h$, with $h$ of zero mean, those estimates and the heat contraction on $f$ give

$$
 Y(s)\le C\big(\sqrt s\,\|f\|_\infty+\|h\|_{B_2}\big)+C Y(s)^2.
$$

In fact the linear bound for $h$ follows by dyadic heat estimates and summation with kernel $2^{-|j-k|}$ for the squared time norm in $L^2_tL^\infty_x$ together with the pointwise heat bound. For a fixed smooth solution $Y$ is continuous from zero with $Y(0)=0$. Thus if the linear term at $t$ is sufficiently small, $Y(t)$ is at most twice that term. Integrating the ball estimate with $r=\sqrt t$ over the centers gives $|B_1|\int_0^t\|u(s)\|_2^2 ds\le Y(t)^2$.

For any fixed nonzero $n$ on which $\widehat h(n)=0$, Duhamel gives

$$
 |\widehat u(t,n)-\widehat f(n)|\le
 (1-e^{-4\pi^2|n|^2 t})|\widehat f(n)|
 +2\pi |n|\int_0^t\|u(s)\|_2^2\,ds .
$$

Accordingly a change bounded below by a positive constant for sufficiently short times requires $\|h\|_{B_2}\ge c>0$. If $\widehat h(n)$ is not fixed to zero, its initial contribution is also bounded by $C_n\|h\|_{B_2}$ and the same conclusion holds. For $1\le q\le 2$ the $B_q$ norm dominates $B_2$. For $q>2$ and $M$ occupied bands, $c\le\|h\|_{B_2}\le M^{1/2-1/q}\epsilon$. This matches Section 2 in the exponent, proving part 3. This concerns individual modes and is consistent with norm inflation involving moving frequencies.

## 5. Relation to H2 and to earlier work

The smallness here is in a topology in which the initial nonlinear response can be discontinuous. For a single carrier as in (1), the perturbation vanishes distributionally but need not be small in $B_q$. Smallness in $B_q$ comes from the splitting in Section 2. For the single carrier one can see the defect directly. Over the initial time interval,

$$
 \int_0^{t_N}u_N\otimes u_N\,dt
 =\int_0^S U\otimes U\,ds\ \rightharpoonup\
 \frac{a^2 b\otimes b}{4\lambda^2},
 \qquad u_N(t)=S_t(f+h_N).
$$

Indeed the cross and remainder terms have $A$ norm $O(N^{-1}+S/N^2)$ after integration. The carrier at $2Nk$ vanishes distributionally. The limiting stress can have nonzero projected divergence. Passing to the limit therefore need not yield the smooth evolution of $f$. In particular global smooth completions at every finite resolution do **not** prove global smoothness for the prescribed infinite coefficient sequence.

The [companion stress and cost formula](Cost.md) establishes the effect also for an entire sequence of perturbations tending to zero in $B_q$. The finite reverse-order composition argument and the scalar sum-of-squares identity are checked abstractly in [Composition.lean](Composition.lean). The analytic estimates and applications to the PDE are paper proofs.

High-to-low frequency transfer and norm inflation have significant precedents, including [Bourgain and Pavlović](https://arxiv.org/abs/0807.0882), [Cheskidov and Dai](https://arxiv.org/abs/1212.3801) and [Wang](https://arxiv.org/abs/1403.2461). [Palasek, Theorem 1.1 and Remark 1.4](https://arxiv.org/pdf/2509.18595) treats global flows approximating large shears and discusses more general targets. See also [Cheskidov and Hou](https://arxiv.org/pdf/2610.18797) on positive-time smooth solutions from distributional data, and [Chen, Liu and Yin](https://arxiv.org/pdf/2611.25612) on inverse transfer on separated scales in critical Besov spaces. Here the controls have finite Fourier support and the solutions are classical starting at time zero. We make no priority claim.
