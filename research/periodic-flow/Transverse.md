# A single transverse perturbation detects failure of H2

Paper proof for review, 13 December 2026. This is a refinement of [the one-point test](Point.md). It supplies equivalent targets for a counterexample. No sequence satisfying either target has been established here.

## What to compute

Use the integer scheme and input constraints in [Point.md](Point.md), including the rounding and clipping. Fix integers $A\ge L\ge1$. Write $O_N(a)$ for the **signed** first velocity component at the origin after $N$ steps from $a$, at time $H=1/L$. Require $a_0=0$. For an integer $d>0$, form $a[d]$ by changing **only** the mean, to $(0,d/N,0)$. Both arrays must satisfy the same budget $A$. Put

$$
 G_N(a,d)=|O_N(a[d])-O_N(a)|.
$$

Each of the following is equivalent to failure of the first-record H2.

1. **Fixed output gap.** There exist fixed $A,L$ such that for every integer $M\ge1$ there are $N,a,d$ with $Md\le N$ and $G_N(a,d)\ge1$.
2. **One integer increment.** There exist fixed $A,L$ such that for every $R>0$, for all sufficiently large $N$, some $a$ satisfies $N G_N(a,1)>R$.

The second test can also use arbitrarily large $N$ in place of all sufficiently large $N$. The arrays may vary with the grid and the threshold. In the first test, $d$ is free and the input change tends to zero as $M$ increases. In the second, $d=1$ and the output difference is divided by the input change. We do not assert that a single integer increment must produce an absolute gap of one. In either test, checking finitely many resolutions cannot prove the required quantifiers.

## If H2 holds, both tests fail

Work first on the torus of period $2\pi$. The transformation $v(x,t)=2\pi u(2\pi x,4\pi^2t)$ with pressure multiplied by $4\pi^2$ at the same arguments takes this equation to the unit torus. It preserves viscosity one and zero forcing. We use H2 via the equivalence with bounded speed on every finite half-open smooth trajectory with periodic pressure, as in [Point.md](Point.md).

Let $X$ be the sum of Euclidean lengths of the complex Fourier coefficients. Under H2, for each fixed $A,L$ there is $B$ bounding the $X$ norms of **all** numerical states at **all** steps, uniformly over admissible inputs and $N$. Indeed, the argument in steps 1–3 of [Point.md](Point.md) bounds every state up to a common short time. Along any sequence $N\to\infty$ the states at that restart have a subsequence converging in $X$ to real, divergence-free data. The limiting mild solution is global under H2. Convergence on the remaining interval then bounds every later state on the subsequence. This rules out an unbounded sequence of intermediate norms as well as an unbounded sequence of terminal observations. Finitely many small grids have finite input sets.

Use $h=1/(LN)$, $S_h=(1-h\Delta)^{-1}$ and the box cutoff $Q_N$. Write $\mathcal B$ for the projected divergence of a tensor product, with the advecting field first. For $r\ge1$,

$$
 \|S_h^r Q_N\mathcal B(f,g)\|_X
 \le (2\sqrt{rh})^{-1}\|f\|_X\|g\|_X.
$$

Before rounding, every update has norm at most $B+\sqrt h\,B^2/2$, so clipping is inactive for all sufficiently large grids. Rounding costs at most $\sqrt6/N^2$ in $X$ per update. On a block of length at most $\tau$, unroll both recurrences and subtract. Their maximum difference $E$ on the block satisfies

$$
 E\le E_{\rm start}+2\sqrt6/N+2B\sqrt{\tau}\,E
$$

because $h\sum_{r=1}^j(2\sqrt{rh})^{-1}\le\sqrt{jh}$. Choose $2B\sqrt\tau\le1/2$. A bounded number of blocks suffices, by using $\lfloor\tau/h\rfloor$ steps per full block once $h\le\tau/2$. Since point evaluation is bounded by the $X$ norm, for some constant independent of $N,a,d$ we obtain

$$
 G_N(a,d)\le C(A,L)(d+1)/N.
$$

The finite exceptional grids can be included by increasing the constant. This excludes both tests.

## The geometry of an unbounded trajectory

Conversely suppose H2 fails. There is an unbounded smooth trajectory on $[0,T)$ in the rescaled coordinates. Its spatial mean $m$ is constant by integration of the equation. Replacing the velocity by $u(x+mt,t)-m$ and the pressure by $p(x+mt,t)$ makes the mean zero and preserves unboundedness. Choose one integer $L$ with $H=1/L<T/2$. Speeds are unbounded on the final interval of length $H/2$ because earlier closed slabs are compact.

Choose any sufficiently high speed there at time $t_*$. Permute spatial and velocity axes together to make the absolute first component at least the speed divided by $\sqrt3$. At fixed $x_1$ the integral of $u_1$ over the transverse two-torus is independent of $x_1$, by incompressibility and periodicity. The mean is zero, so this integral vanishes. Thus within that plane there is a point where $u_1$ has opposite weak sign. Join the two points by at most two transverse coordinate segments of length at most $\pi$ each.

Every trajectory used below starts exactly $H$ before the observation. The starting times lie in the compact interior slab $[T-3H/2,T-H]$. Smoothness on that slab uniformly bounds the $X$ norm of the starting data, for example by Cauchy–Schwarz with two spatial derivatives. Translations and permutations preserve $X$. Choose one integer $A\ge L$ larger than $\sqrt6$ times this uniform bound plus two. This leaves room for a transverse mean change of size at most one.

For each fixed translated and permuted starting datum, one can approximate it in $X$ by admissible mean-zero grid arrays $a^{(N)}$ for every sufficiently large $N$. Truncate to finitely many modes, round coordinates in an integer basis spanning each real plane $k^\perp$ to multiples of $1/N$, and impose conjugate symmetry. Let the truncation increase sufficiently slowly. The strict budget permits the rounding errors and the extra mean. For a solution $u$ restarted at time zero, the exact flow from data shifted by $b e_2$ is

$$
 u^b(x,t)=u(x-bt e_2,t)+b e_2.
$$

The translation of the pressure is the same. In particular there is no additive change in the observed first component.

## Fixed gap from a short segment

Given $M$, subdivide each transverse segment into at most $\lceil 2\pi LM\rceil$ pieces of length at most $1/(2LM)$. Start with an absolute first component above $4\lceil 2\pi LM\rceil$. One piece must have endpoint difference greater than two. Exchange the two transverse axes if needed, translate one endpoint to the origin and orient the piece so the other endpoint is $-\ell e_2$, with $0<\ell\le1/(2LM)$.

Take $b=L\ell$ and $d=\lfloor Nb\rfloor$. Eventually $d\ge1$ and $Md\le N$. The two arrays $a^{(N)}$ and $a^{(N)}[d]$ converge to the chosen starting datum and its shift by $b e_2$. Their exact solutions are regular through $H$. Step 2 of [Point.md](Point.md) applies separately to the two arrays, so the output gap tends to the endpoint difference, greater than two. This proves test 1.

## One integer increment from the transverse derivative

The same coordinate paths and the mean value theorem give arbitrarily large $|\partial_2 u_1(0,H)|$ after exchanging transverse axes and translating. Fix one such regular trajectory. Let $U^j,V^j$ be the numerical paths starting at $a^{(N)}$ and $a^{(N)}[1]$. Both converge uniformly at mesh times in $X$ to $u$ by step 2 of [Point.md](Point.md). Their norms are bounded independently of $N$ for this trajectory and clipping is eventually inactive. Define $W^j=N(V^j-U^j)$. The exact Galilean derivative is

$$
 w(x,t)=e_2-t\partial_2 u(x,t).
$$

It solves the linearized equation with initial value $e_2$, by differentiation of the displayed formula for $u^b$. We show $W^j\to w(jh)$ uniformly in $X$. Bilinearity gives

$$
 W^{j+1}=S_h\big[W^j-hQ_N\{\mathcal B(W^j,V^j)+\mathcal B(U^j,W^j)\}\big]+\rho_j,
 \qquad W^0=e_2.
$$

Here $e_2$ denotes the constant field. Each Fourier coefficient of $\rho_j$ has length at most $2\sqrt6/N^2$. A direct sum over modes and times would give only a bounded error. Heat damping makes it tend to zero. On any block of at most $N$ steps the accumulated error is bounded by

$$
 \frac{2\sqrt6}{N^2}
 \sum_{|k|_\infty\le K_N}\sum_{r=0}^{N-1}(1+h|k|^2)^{-r}
 \le \frac{2\sqrt6}{N^2}\left(2N+\frac{26 K_N}{h}\right)
 = O_L(N^{-2/3}).
$$

Indeed the zero mode costs $N$, each nonzero mode costs at most $1+1/(h|k|^2)$, and shell $|k|_\infty=j$ contains $24j^2+2$ points. There are at most $N$ modes and $K_N\le N^{1/3}$.

For completeness, the continuous linearized mild equation sampled on any block has vanishing consistency error when its heat propagators and integrals are replaced by the corresponding resolvent powers and sums. Truncate $u,w$ uniformly in $X$ to finitely many frequencies. The continuous and discrete kernel estimates bound the cost by a constant times the discarded tails. On the finite set and its sumset the multipliers converge uniformly and the Riemann sums converge by uniform continuity, uniformly over blocks. Replacing the two sampled coefficients $u$ by $V^j,U^j$ costs $o(1)$ by their convergence, the kernel estimate and boundedness of $w$.

Subtract this comparison from the unrolled recurrence for $W$. On a block of length $\tau$, the maximum error is at most the initial error plus $o(1)$ plus $2B_*\sqrt{\tau}$ times the maximum error, with $B_*$ a common bound for $U,V$. Absorb this last term on short blocks as before. Since the initial error is zero, the claimed convergence follows. Consequently

$$
 \lim_{N\to\infty}N G_N(a^{(N)},1)=H|\partial_2 u_1(0,H)|.
$$

This limit is for a **fixed regular** restarted trajectory. Choosing that trajectory first for each desired threshold proves test 2 with the same $A,L$ throughout. No differentiability of the integer rounding map has been assumed.

## A false positive with zero initial mean

Take $A=130$, $L=1$ and the base field $(\sin y,128\cos z,0)$. Compare it to the same field plus $e_2/N$. For even $N\ge32$ both are allowed. The base flow with constant pressure has the form

$$
 u(x,y,z,t)=\big(f(y,z,t),128e^{-t}\cos z,0\big),\qquad
 f_t+128e^{-t}\cos z\,f_y=f_{yy}+f_{zz},\qquad f|_{t=0}=\sin y.
$$

This is a smooth linear advection-diffusion problem on the two-torus. For example $f$ stays in the two $y$ frequencies $\pm1$, where the equations in $z$ reduce to heat equations with smooth bounded multiplicative coefficients. The heat integral map on each $C^s$ space contracts on sufficiently short intervals and can be iterated over every finite time span. The equation gives the time derivatives. Since $f_y$ satisfies the same scalar equation with initial value $\cos y$, the parabolic maximum principle gives $|f_y|\le1$. The exact terminal first components therefore differ by **at most $1/N$**, using the translation by $-e_2/N$ at time one.

The discrete test gives a very different result at low resolutions. Below are exact values with no clipping. The last column should be at most one for the corresponding continuous experiment.

| $N$ | Spatial cutoff | $G_N(a,1)$ | $N G_N(a,1)$ |
|---:|---:|---:|---:|
| 32 | 1 | 313551761919/16384 | 313551761919/512 |
| 64 | 1 | 25986168479/131072 | 25986168479/2048 |
| 128 | 2 | 47022208517/1048576 | 47022208517/8192 |
| 256 | 2 | 35607095/8388608 | 35607095/32768 |
| 512 | 3 | 183789/67108864 | 183789/131072 |
| 1024 | 4 | 80565/268435456 | 80565/262144 |
| 16384 | 12 | 114053/549755813888 | 114053/33554432 |

### Reduced integer recurrence

For each trial $d=0,1$ put $q=N^3$ and $m=dN^2$. Store all Fourier coefficients multiplied by $q$. The second component has the mean $m$ and the two modes $(0,0,\pm1)$ with common coefficient $b$. The first component has modes $(0,1,j)$ of coefficients $c_j$, their conjugate partners, and $c_{-j}=c_j$ by symmetry in $z$. Initially $b=64q$, $c_0=-iq/2$ and $c_j=0$ otherwise. Treat $c_j$ outside the box as zero.

All modes are independent of $x$. The only nonlinear term is the transport of the first component by the second. Its direction is orthogonal to its output frequency, so the Leray projection leaves it unchanged. With $T$ truncating real and imaginary parts separately toward zero and clipping the integers at $\pm N^{15}$, the simultaneous updates are

$$
 b'=T\left(\frac{Nb}{N+1}\right),\qquad
 c'_j=T\left(\frac{Nq c_j-i\{m c_j+b(c_{j-1}+c_{j+1})\}}{q(N+1+j^2)}\right).
$$

After $N$ steps the signed observation is $2\operatorname{Re}(c_0+2\sum_{j=1}^{K_N}c_j)/q$. Run `python3 calibrate.py` to reproduce the dyadic sequence from 32 to 16384. [The evaluator](calibrate.py) checks that clipping never occurs and compares **both signed trajectories' terminal values** to the original [three-dimensional scheme](point.py) at $N=32,64,128,256$. The four large absolute gaps are numerical artifacts. This example satisfies neither infinite criterion.
