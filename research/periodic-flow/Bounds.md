# A strain inequality and a finite-resolution test for unforced periodic flow

Supplement to the [first speed records reduction](https://github.com/lefttosolve2/open-math-agents/pull/278281) by @Alexispap. AI-assisted research note, 13 December 2026. **The general H2 claim remains open in this work.** This is a paper argument with [thirteen auxiliary Lean proofs](H2.lean). Neither independent peer review nor acceptance by the project checker is claimed.

Work on the unit three-torus with Lebesgue measure, viscosity one, periodic pressure, smooth real divergence-free initial velocity and zero forcing. We consider the equation

$$
u_t-\Delta u+(u\cdot\nabla)u+\nabla p=0,\qquad \mathrm{div}\ u=0 .
$$

Write $V(v)=\min_{c\in\mathbb R^3}\|v-c\|_\infty$ using Euclidean length. This is the radius of the smallest ball containing the velocity range. A minimizing center exists by compactness and coercivity. The radius is Lipschitz in the sup norm.

* The flow is global and smooth if $\|u_0-\bar u_0\|_2\|\nabla u_0\|_2\le\Lambda=272\pi/3$. The equality case is included.
* Any finite maximal time $T$ must satisfy $T<\|u_0-\bar u_0\|_2^4/(4\Lambda^2)$ and $\limsup_{t\uparrow T}\sqrt{T-t}\,V(u(t))\ge\sqrt{17/2}$.
* For **each** spherical Fourier cutoff $K=2\pi N$ with $N\ge1$ integral, the Galerkin solution $v_N$ for the same data must then satisfy

$$
\int_0^T V(v_N(t))^2\,dt\ \ge\ 17\log\frac{K}{1024H}.
$$

Here $H\ge1$ and $\||\nabla|^j u_0\|_2^2\le H^{2j-1}$ for $1\le j\le5$. The last condition involves only the initial data. Section 5 gives the precise quantifiers in the resulting test. No optimality or priority is claimed.

## 1. Two projections of vortex stretching

Fix a smooth divergence-free field $v$ and a constant vector $c$. Set $z=v-c$, $V=\|z\|_\infty$, $M_{ij}=\partial_jv_i$, $S=\mathrm{sym}\, M$, $L=\Delta v$, $\omega=\nabla\times v$, $G=\nabla\omega$. Use Frobenius norms, summed repeated indices and spatial $L^2$ pairings. Define

$$
E=\|M\|_2^2,\quad D=\|L\|_2^2,\quad F=\int \partial_k v_j\,\partial_jv_i\,\partial_k v_i.
$$

We prove $17 F^2\le 2 V^2 E D$. Assume $F\ne0$, so $E,D,V>0$. Write $[a]_\times b=a\times b$. Integration by parts gives $\int\partial_jv_i\partial_i v_j=0$. Thus $M=S+[\omega]_\times/2$, $\|S\|_2^2=E/2$, $\|\omega\|_2^2=E$. Applying the same identities to $\omega$ and using $\nabla\times\omega=-L$ gives $\|\mathrm{sym}\,G\|_2^2=D/2$.

Put $p_1=Sz$, $w=\omega\times z/2$. Then $Mz=p_1+w$ and $g=p_1-w=M^\top z=\nabla(|z|^2/2)$. We have $\langle L,g\rangle=0$ and $\langle L,Mz\rangle=-F$ by integration by parts. Hence

$$
\langle L,p_1\rangle=\langle L,w\rangle=-F/2,\qquad F=-\int z_i S_{jk}\partial_j\partial_kv_i.
$$

For the second equality integrate the middle factor of the original cubic expression by parts, using $\partial_j\partial_kv_j=0$ and Hessian symmetry. Taking the curl of $(z\cdot\nabla)v$ and pairing with $\omega$ shows $F=-\int\omega\cdot S\omega$ since the transport integral vanishes.

Set $C=[z]_\times$, $U=\mathrm{sym}(CS)$ and $W=\mathrm{sym}(z\otimes\omega)-(z\cdot\omega)I/3$. We claim

$$
\langle\mathrm{sym}\,G,U\rangle=5F/4,\qquad
\langle\mathrm{sym}\,G,W\rangle=F/2 .
$$

Indeed, contracting the cross products gives

$$
\langle G,CS\rangle=\int z_a S_{bj}\partial_a\partial_jv_b-\int z_b S_{aj}\partial_a\partial_jv_b=F .
$$

The first integral is $\int z\cdot\nabla |S|^2/2=0$. The signed second term is the Hessian expression above. In an oriented eigenbasis of the trace-free $S$, one sees $CS+SC=-[Sz]_\times$. Thus the skew part of $CS$ contributes $\langle G,-[p_1]_\times/2\rangle=\langle L,p_1\rangle/2=-F/4$. For the other claim $\langle G,z\otimes\omega\rangle=F$ by integration by parts, $\langle G,\omega\otimes z\rangle=0$, and $\mathrm{tr}\, G=0$.

## 2. Retaining the remainders

The pointwise identities

$$
|U|^2=|z|^2|S|^2-3|p_1|^2/2,\quad
|W|^2=2(|z|^2|\omega|^2-|w|^2)/3,\quad U:W=p_1\cdot w
$$

follow by subtracting the skew part from $CS$, expanding $W$, and using $Uz=Cp_1/2$. In particular

$$
|U+W/2|^2+\tfrac32 |p_1-w/3|^2=|z|^2(|S|^2+|\omega|^2/6).
$$

Define $q=F^2/(V^2ED)$, $h=\|z\cdot L\|_2^2/(V^2D)$, $d=\|g\|_2^2/(V^2E)$. Let $P=p_1+FL/(2D)$, $R=w+FL/(2D)$, both orthogonal to $L$, and put $a=\int(V^2-|z|^2)|S|^2$, $b=\int(V^2-|z|^2)|\omega|^2$.

Pairing $U+W/2$ with $\mathrm{sym}\,G$ shows that its squared norm is at least $9F^2/(2D)$. The $L$ component in the other square contributes $F^2/(6D)$ including the factor $3/2$. Integration now yields

$$
(\tfrac23-\tfrac{14}3q)V^2 E\ \ge a+b/6+\tfrac32\|P-R/3\|_2^2.
$$

Since $\mathrm{div}(Mz)=\mathrm{tr}(M^2)=|S|^2-|\omega|^2/2$,

$$
-a+b/2=\int |z|^2\mathrm{div}(Mz)=-2\langle g,p_1+w\rangle=-2(\|P\|_2^2-\|R\|_2^2).
$$

Thus the right side is $4a/3+\|g\|_2^2/2+(\|P\|_2^2+\|R\|_2^2)/3$. As $w$ is perpendicular to $z$ pointwise,

$$
|w\cdot L|^2\le |w|^2(|L|^2-|z\cdot L|^2/V^2),\qquad F^2/4\le\|w\|_2^2D(1-h).
$$

It follows that $h<1$ and $\|R\|_2^2\ge F^2 h/(4D(1-h))$, whence

$$
\frac23-\frac{14}3q\ \ge\ \frac d2+\frac{qh}{12(1-h)}. \tag{1}
$$

The original cubic integrand is $\mathrm{tr}(M^2M^\top)=\mathrm{tr}(S^3)-\omega\cdot S\omega/4$. Therefore $\int\mathrm{tr}(S^3)=3F/4$ and also $F=\int f$ where

$$
 f=\tfrac45\mathrm{tr}(S^3)-\tfrac25\omega\cdot S\omega,\quad
 H_*=(\tfrac45|S|^2+\tfrac1{10}|\omega|^2)^{1/2}.
$$

We show $|f|\le\sqrt{2/15}\, H_*|M|^2$. For $s=|S|>0$ put $y=|\omega|^2/(2s^2)$. It suffices to check $\omega$ along each eigenvector since the Rayleigh quotient is a convex combination of eigenvalues. For the corresponding eigenvalue $\lambda$, trace zero gives $\lambda^2\le2(s^2-\lambda^2)$ and $\mathrm{tr}(S^3)=3\lambda(\lambda^2-s^2/2)$. With $x=\sqrt{3/2}\lambda/s$ we have $|x|\le1$ and $f=4s^3(4x^3-3x-2yx)/(5\sqrt6)$. The required polynomial bound is

$$
(4x^3-3x-2yx)^2\le(1+y)^2(1+y/4).
$$

At the endpoints the difference is $y(y-5)^2/4$. At any interior extremum of the cubic, $12x^2=3+2y$, so $0\le y\le 9/2$ and the difference is $y(27+18y-5y^2)/108\ge0$. This proves the bound, also immediate for $s=0$.

We have $\|H_*\|_2^2=E/2$, $\|\nabla S\|_2^2=D/2$ by applying the symmetric-gradient identity to each $\partial_k v$. Consequently $\|\nabla(H_*^2+\epsilon^2)^{1/2}\|_2^2\le D/2$. Integrate $\mathrm{div}\,g=|M|^2+z\cdot L$ against this regularized weight and let $\epsilon\downarrow0$. This gives

$$
\sqrt{15/2}\,|F|\le\int H_*|M|^2\le\sqrt{D/2}\|g\|_2+\sqrt{E/2}\|z\cdot L\|_2.
$$

Thus $15q\le(\sqrt d+\sqrt h)^2\le3d+3h/2$. Substitute $d/2\ge5q/2-h/4$ into (1). Then

$$
11/12\ge 85q/12+(1-h)/4+q/(12(1-h))\ge 85q/12+\sqrt{q/12}.
$$

For $q\ge2/17$ the right side exceeds $11/12$. This proves $17 F^2\le 2 V^2 E D$, including $F=0$.

## 3. Product threshold and blow-up rate

Testing either the equation or its Fourier-Galerkin truncation with $-\Delta v$ gives, now taking $V=V(v)$,

$$
 E'/2+D=-F,\qquad 17 E'\le V^2 E,\qquad 17(E'+D)\le 2 V^2 E .
$$

Write $A=\|v-\bar v\|_2^2$. The mean is constant and $A'=-2E$. One may remove the mean by replacing $v(t,x)$ by $v(t,x+t\bar v)-\bar v$.

For $\xi=2\pi k$ with $k\in\mathbb Z^3$, we have $\sum_{\xi\ne0} e^{-t|\xi|^2}<(4\pi t)^{-3/2}$. Indeed, let $\Theta(s)=\sum_k e^{-\pi s|k|^2}$. For $s\ge1$, $s^{3/2}(\Theta(s)-1)$ decreases term by term, and $\Theta(1)\le ((1+e^{-\pi})/(1-e^{-\pi}))^3<2$. For $0<s<1$ use Poisson summation $\Theta(s)=s^{-3/2}\Theta(1/s)$, then put $s=4\pi t$. Integrating with weights $t e^{-\lambda^2 t}$ and $(1-e^{-\lambda^2t})/\lambda^2$ yields for $\lambda>0$

$$
\sum_{\xi\ne0}(|\xi|^2+\lambda^2)^{-2}<\frac1{8\pi\lambda},\qquad
\sum_{\xi\ne0}\frac1{|\xi|^2(|\xi|^2+\lambda^2)}<\frac1{4\pi\lambda}.
$$

In the Fourier series for $l\cdot(v-\bar v)$, $|l|=1$, replace $l$ by its orthogonal projection onto $\xi^\perp$. By lattice symmetries its squared length averages to $2/3$ for any summable radial weight. By the first bound and Cauchy-Schwarz, when $A>0$,

$$
 V^2\le\|v-\bar v\|_\infty^2<\frac{D+2\lambda^2 E+\lambda^4 A}{12\pi\lambda}.
$$

Take $\lambda^2=E/A$ and $B=E^2/A$. Since $9(D+B)^2-8D(D+3B)=(D-3B)^2$,

$$
 F^2<\frac{\sqrt{AE}}{102\pi}D(D+3B)\le \frac{\sqrt{AE}}{\Lambda}(D+B)^2.
$$

Now $(AE)'=-2A(D+B+F)$. Once $\sqrt{AE}\le\Lambda$, the product strictly decreases while $A>0$. Even starting at equality, after any short positive time we have a fixed margin $|F|\le(1-\delta)(D+B)$ for some $\delta>0$. Then $(AE)'\le-4\delta E^2$ by $AD\ge E^2$. Thus $\int E^2$ stays finite up to any finite endpoint. If $A=0$, the field stays constant.

For a mean-zero field write $L_1(v)=\sum_\xi|\widehat v(\xi)|$. By the second lattice sum with $\lambda^2=D/E$,

$$
 L_1(v)^2\le (D+\lambda^2 E)/(4\pi\lambda)\le\sqrt{ED}/6.
$$

Hence $E'+D/2\le E^3$. If $\int E^2$ is finite, Gronwall gives bounded $E$ and integrable $D$, hence integrable $L_1^2$ on the finite interval. This suffices for continuation by Section 5. This proves the product criterion. For a finite maximal time, $(A^2)'=-4AE<-4\Lambda^2$ on the entire interval, proving the strict time bound by retaining the strict margin on its first half.

At a finite maximal time $E$ is unbounded, so integration of $E'\le E^3$ up to a sequence with $E\to\infty$ yields $E(t)\ge[2(T-t)]^{-1/2}$. Thus $\int_0^t V(u)^2\ge(17/2)\log(1/(T-t))-17\log(\sqrt2 E(0))$. A limsup below $\sqrt{17/2}$ would contradict this by integration.

## 4. A test at one resolution

Assume mean zero. Let $\mathcal P$ be the Leray projection and $P_N$ the cutoff $|\xi|\le K=2\pi N$. Take the global finite-dimensional solution $v=v_N$ with $v(0)=P_Nu_0$ and $v_t=\Delta v-P_N\mathcal P\,\mathrm{div}(v\otimes v)$. The energy identity prevents finite-time escape. Write $J(t)=\int_0^t V(v)^2$, $Y=H\exp(J/17)$ and $A_j=\sum_\xi|\xi|^{2j}|\widehat v(\xi)|^2$. Section 3 gives $A_1=E\le Y$ and $\int_0^t A_2\le H+2(Y-H)\le2Y$.

Fourier convolution and the triangle inequality imply $\||\nabla|^j(v\otimes v)\|_2\le2^j L_1(v)\sqrt{A_j}$ for $j\ge1$. Testing with $|\nabla|^{2j}v$, using $A_2/A_1\le A_{j+1}/A_j$ by log convexity, gives for $2\le j\le5$

$$
 A_j'+2A_{j+1}\le\frac{2^{j+1}}{\sqrt6}A_1^{1/2}A_j^{1/4} A_{j+1}^{3/4},
 \qquad A_j'+A_{j+1}\le 2^{4j-4}A_1^2 A_j.
$$

Here $\max_{s\ge0}(a s^{3/4}-s)=27a^4/256$ for $a\ge0$. Put $C_1=4$ and $C_j=2^{4j-3}C_{j-1}$, so $C_5=2^{46}$. Integration and induction using the previous bound on $\int A_j$ give $A_j(t)+\int_0^t A_{j+1}\le C_j Y(t)^{2j-1}$. With $r=(I-P_N)\mathcal P\,\mathrm{div}(v\otimes v)$, this gives

$$
 \int_0^t\|r\|_2^2\le\frac{2^{10}}{K^8}\int_0^t L_1(v)^2 A_5
 \le \frac{2^{10}Y(t)}{K^8}\left(\int_0^t A_5\int_0^t A_6\right)^{1/2}
 \le\frac{2^{56}Y(t)^9}{K^8}.
$$

While $u$ is smooth put $e=u-v$, $X=\|e\|_2^2$, $Z=\|\nabla e\|_2$. Testing the difference equation against $e$ cancels transport by $u$. The other transport term is $\int(v-c)\cdot(e\cdot\nabla)e$ after integration by parts. The omitted term pairs only with frequencies above $K$. Thus

$$
 X'+2Z^2\le 2V(v)\sqrt X Z+2\|r\|_2 Z/K,\qquad
 X'\le \tfrac{13}{25}J'X+13\|r\|_2^2/K^2.
$$

The two Young bounds use $25Z^2/13$ and $Z^2/13$. Let $B_0=X(0)+13K^{-2}\int_0^t\|r\|_2^2$. Since $X(0)\le H^9/K^{10}$, $B_0\le Qe^{9J/17}$ where $Q=2^{60}H^9/K^{10}$. Set $Z_0=X-B_0-(221/4)Qe^{9J/17}$. Then $Z_0(0)\le0$ and $Z_0'\le(13/25)J'Z_0$ since $(221/4)(9/17)=(225/4)(13/25)$. Consequently

$$
 X\le(225/4)Qe^{9J/17}\le 2^{66}Y^9/K^{10}.
$$

For mean-zero $f$ on the unit torus, $\|f\|_6\le5\|\nabla f\|_2$. To see this put $l=|f|^4$, $g_i=\int_0^1(l+|\partial_i l|)\,dx_i$. Then $l\le g_i$ and $\int l^{3/2}\le\int(g_1g_2g_3)^{1/2}\le\prod_i(\int g_i)^{1/2}$ by Cauchy-Schwarz first in $x_1$, then in the other variables. Use $\int g_i\le\|f\|_6^3(\|f\|_2+4\|\nabla f\|_2)$ and Poincaré.

As long as $\|e\|_3\le1/64$, expand $F(u)-F(v)$ telescopically, integrate each differentiated $e$ by parts and apply Hölder. Each of the six terms is bounded by $\|e\|_3\|\nabla^2 f\|_2\|\nabla g\|_6$ for $f,g\in\{u,v\}$, using $\|\Delta f\|_2=\|\nabla^2 f\|_2$ for the traces. Thus $|F(u)-F(v)|\le30\|e\|_3(D(u)+D(v))$. This gives

$$
 E(u)'+D(u)\le D(v)+2|F(v)|\le 2D(v)+(2/17)J'E(v).
$$

Hence $E(u)\le9Y$. Interpolation gives $\|e\|_3^4\le25X\|\nabla e\|_2^2\le2^{75}(Y/K)^{10}$. If $K>1024Y(t)$ this is less than $2^{-24}$ throughout the interval. This strict inequality holds at zero by the initial bounds and then rules out a first exit. Bounded $E(u)$ ensures continuation past $t$. Contraposition proves the announced resolution bound.

## 5. Quantifiers and continuation

For $P=I$ or $P=P_N$ the mild map is

$$
 v(t)=e^{t\Delta}f-\int_0^t e^{(t-s)\Delta}P\mathcal P\,\mathrm{div}(v\otimes v)(s)\,ds.
$$

Use the supremum in time of the Fourier $\ell^1$ norm with weights $e^{\sqrt t|\xi|}$ and continuous weighted coefficients in $\ell^1$. The first term has norm at most $e^{1/4}L_1(f)$, the bilinear operator at most $2C\sqrt\tau$ over an interval of length $\tau$, by $\sqrt t\le\sqrt s+\sqrt{t-s}$ and $C=\sup_{r\ge0} r e^{r-r^2}$. Continuity follows by cutting off the last short time segment and using dominated convergence. This gives a contraction in a ball of twice the linear bound for $\tau=c/L_1(f)^2$ with universal $c>0$ for nonzero data. The weights give spatial smoothing at positive times, the equation gives time derivatives, and the same contraction without weights gives uniqueness and continuous dependence. For smooth data one may start in any higher polynomially weighted Fourier algebra and use uniqueness. The pressure of mean zero is recovered by the Fourier projection. A finite maximal time requires $L_1(u(t))^2\ge c/(T-t)$.

Let $\mathcal B_H$ be the real mean-zero divergence-free ball defined by the five initial inequalities in the introduction. For each integer $H\ge1$ consider the maximum $J_N^*(H)$ of $J(1)$ over $P_N\mathcal B_H$. This is a compact finite-dimensional optimization problem. Global smoothness for all smooth data is equivalent to

$$
 \forall H\ge1\ \text{integer}\quad\exists N\ge1\ \text{integer}\quad
 J_N^*(H)<17\log\frac{2\pi N}{1024H}.
$$

Sufficiency follows by Section 4 and restarting every unit of time. Conversely, under global smoothness all data in $\mathcal B_H$ give global solutions by smoothing and restarting. If the maxima were unbounded, take maximizing data with $N_i\to\infty$. A subsequence converges in Fourier $\ell^1$ since the tail above $K$ is at most $H^{9/2}(\sum_{|\xi|>K}|\xi|^{-10})^{1/2}$. The limit belongs to the ball. Along its solution finitely many local contraction intervals cover $[0,1]$. On each, the projection error on the fixed mild integral tends uniformly to zero by compactness of its range in $\ell^1$. Contraction controls the remaining difference. The Galerkin solutions thus converge uniformly in Fourier $\ell^1$, contradicting unbounded maxima.

For clarity, the first-record version of H2 in this PR is equivalent to this global question. The kernel of $e^{a\Delta}\mathcal P\,\mathrm{div}$ on the covering space is

$$
 K_{ijk}(a)=\delta_{ij}\partial_k G_a+\int_a^\infty \partial_i\partial_j\partial_k G_b\,db
$$

for the heat kernel $G$. This follows by Fourier transformation. Heat kernel scaling gives an operator bound $C/\sqrt a$ on sup norms, also for periodic fields. At a first record $M$ at time $t$, the mild equation starting at $t-\tau$ therefore gives

$$
 |u(t,x+h)-u(t,x)|\le M|h|/\sqrt{\pi\tau}+4CM^2\sqrt\tau.
$$

Choose $\rho=1/(16(1+C))$, $\sqrt\tau=\rho/M$ and $|h|\le\rho/(4M)$. The right side is at most $M/2$. For a finite maximal time, Section 3 forces unbounded speed, so all sufficiently high records occur after $T/2$ and $\tau\le t$. At **every** such record point the integral of $|u|^3$ in the ball of radius $1/M$ is at least $\pi\rho^3/384$. This contradicts H2. Conversely a bounded solution over the time interval satisfies H2 by choosing an unattained level.

**Gap.** The energy bound alone gives $J_N^*(H)\le KH/(48\pi^2)$ via $L_1(v)^2\le KE/6$. That is compatible with logarithmic growth. The uniform statement over all $H$ has not been proved.

**Scope of formal checking.** [H2.lean](H2.lean) checks component identities, the scalar inequalities from their stated inputs, and differential comparisons. The PDE estimates, integrations by parts, Fourier analysis and the full argument above are on paper. Use Lean and Mathlib 4.27.0 in a Mathlib environment. The file prints the axioms of all 13 results.

For context see [Chernyshenko, Constantin, Robinson and Titi on a posteriori regularity](https://arxiv.org/abs/math/0607181) and [Miller on strain](https://arxiv.org/abs/1710.05569).
