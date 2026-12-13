# A one-point arithmetic test for periodic blow-up

Paper argument for review, 13 December 2026. **No divergent sequence has been found.** This note uses the [Lean equivalence](Consequences.lean) for the first-record H2. The discretization theorem below is a separate mathematical argument. [Drift.lean](Drift.lean) checks only the scalar calibration described at the end. [Reproduction code](point.py) evaluates individual inputs.

## Statement

For positive integers $A\ge L$ and $N$, define a finite rational number $F(A,L,N)$ below. Then

$$
\neg\mathrm{H2}\quad\Longleftrightarrow\quad
\exists A\ge L\ge1,\qquad \lim_{N\to\infty} F(A,L,N)=+\infty.
$$

In fact if H2 holds, $\sup_N F(A,L,N)<\infty$ for each fixed pair. Thus even unboundedness on a subsequence at fixed parameters would refute H2. Only **one component at one point at one final time** is sampled. The maximizing input may change with every grid. Enlarging $A$ as the resolution increases would invalidate the conclusion.

Work at period $2\pi$. To recover the unit torus use $v(x,t)=2\pi u(2\pi x,4\pi^2t)$ and pressure $4\pi^2p(2\pi x,4\pi^2t)$. This preserves viscosity one and the absence of force. We use H2 only through its equivalence with bounded speed on every finite half-open smooth trajectory with periodic pressure. This equivalence transfers under the change of variables.

## The finite test

* Let $K$ be the largest nonnegative integer with $(2K+1)^3\le N$. Use frequencies $|k|_\infty\le K$. Write $Q_N$ for this cutoff and $P_k=I-kk^t/|k|^2$ for the orthogonal projection, with $P_0=I$.
* Take all arrays $a_k\in N^{-1}(\mathbb Z+i\mathbb Z)^3$ with $a_{-k}=\bar a_k$, $k\cdot a_k=0$ and $\sum_{k,d}(|\Re a_{k,d}|+|\Im a_{k,d}|)\le A$. All sums outside this box have zero input.
* Start with $U^0=a$. Let $h=1/(LN)$. For $j=0,\ldots,N-1$ compute on the box

$$
 V^{j+1}_k=\frac{U^j_k-ihP_k\sum_{p+q=k}(k\cdot U^j_p)U^j_q}{1+h|k|^2}.
$$

Truncate each real and imaginary component toward zero to an integer multiple of $N^{-3}$, then clip to $[-N^{12},N^{12}]$. The resulting array is $U^{j+1}$. These two explicit operations keep integer sizes small. They may introduce a small divergence error.
* Take the maximum of $|\sum_k U^N_{k,1}|$ over the finite input set, counting the first coordinate as 1. This is $F(A,L,N)$. The inner sum is real by conjugate symmetry.

For a fixed input all updates require only integer arithmetic. In particular with $q=N^3$ and $s=LN$, store $qU$. For $k\ne0$ multiply the numerator by $|k|^2$ to clear the projection denominator. [The evaluator](point.py) uses one member of each conjugate pair and no modular frequency wrap. The full search is finite but can be very large.

## Proof

Write $X$ for the sum of the Euclidean lengths of the complex coefficients, $X_b$ for the weighted version with weights $(1+|k|)^b$. Write $B$ for the projected divergence of the tensor product, including the factor $i$. Use $S_h=(1-h\Delta)^{-1}$ and $E(t)=e^{t\Delta}$. The scalar bound $(1+hr^2)^m\ge1+mhr^2$ gives, for $m\ge1$,

$$
 \|S_h^m Q_N B(f,g)\|_X\le\frac{\|f\|_X\|g\|_X}{2\sqrt{mh}}.
$$

Indeed $P_k$ is contractive, the product is convolution and $r/(1+tr^2)\le 1/(2\sqrt t)$. The same estimate holds for $E(t)$ at positive time. Both estimates hold with $X_b$ throughout for $b\ge0$ by submultiplicativity. Also $h\sum_{m=1}^j(2\sqrt{mh})^{-1}\le\sqrt{jh}$.

### 1. Exact continuation under H2

The heat integral map $E(t)a-\int_0^t E(t-s)B(u,u)(s)\,ds$ contracts the closed ball of radius $2D$ in $C([0,\tau],X)$ for $D=1+\|a\|_X$ and $\sqrt\tau=1/(8D)$. The estimate above controls both the map and its differences. Continuity follows by cutting off a short final part of the integral and using strong continuity away from its singular endpoint. Uniqueness for any two bounded paths follows by subdivision. Reality and zero divergence persist.

These paths are smooth at positive times. In fact for $0<t\le1$ the linear operator gains half a weight at cost $Ct^{-1/4}$, and its composition with $B$ at cost $Ct^{-3/4}$. Apply these bounds in the integral formula, starting a positive distance before the interval of interest. Iteration on nested intervals gives all polynomial weights there. One extra weight controls tails, giving continuity in each lower weight. The Fourier equation now gives time derivatives of every order by induction, with two more weights sufficient per derivative. The pressure has zero mean and, for $k\ne0$, coefficients $-\sum_{p+q=k}(k\cdot u_p)(k\cdot u_q)/|k|^2$, hence is smooth and periodic too.

If the maximal time $T$ were finite, H2 applied after restarting at $a_0\in(0,T)$ would give a speed bound $M$ until $T$. Pair the smooth equation with $-\Delta u$, use zero divergence, integrate by parts and apply Young's inequality to obtain

$$
 \frac{d}{dt}\|\nabla u\|_2^2+\|\Delta u\|_2^2\le M^2\|\nabla u\|_2^2.
$$

Thus $\int_{a_0}^T\|\Delta u\|_2^2\,dt<\infty$. The mean is constant and $\sum_{k\ne0}|k|^{-4}<\infty$ in dimension three. Cauchy–Schwarz and Parseval imply $\int_{a_0}^T(1+\|u\|_X)^2\,dt<\infty$. Yet the local lifespan just proved implies $(1+\|u(t)\|_X)^2\ge1/(64(T-t))$, a contradiction. This proves global existence from each solenoidal real $X$ datum under H2. The local contraction also gives continuous dependence on initial data on each fixed regular closed interval by finitely many restarts.

### 2. Stability up to any regular observation

Suppose grid starts converge in $X$ to a datum whose exact solution $u$ is continuous in $X$ on $[0,H]$, $H\le1$. The numerical samples converge uniformly there at mesh times. The same holds for a restarted grid, even if the numerical starting values have a small divergence error.

To prove this, unroll the scheme on any block starting at mesh time $b$. With $n$ steps, the unrounded comparison expression for exact samples is

$$
 S_h^n u(b)-h\sum_{j=0}^{n-1} S_h^{n-j}Q_N B(u(b+jh),u(b+jh)).
$$

Its difference in $X$ from $u(b+nh)$ is at most $\epsilon_N\to0$ uniformly in blocks. Indeed the range of $u$ is compact, so one can truncate all the paths in this comparison and the continuous integral formula to a common finite frequency set at arbitrarily small cost by the two kernel estimates. On that set and its finite sumset, $Q_N$ eventually drops out, the resolvent powers converge uniformly to the heat multipliers for $mh\le1$, and the Riemann sums converge uniformly by uniform continuity.

Let $M=\sup\|u\|_X$. With previous sample errors at most 1, every pre-rounded update has norm at most $M+1+\sqrt h(M+1)^2/2$, so clipping is inactive for large $N$. The total rounding cost per step is at most $\sqrt6/N^2$ since there are at most $N$ modes. On a block of length at most $d$ the error at the next sample is bounded by

$$
 e_{\rm start}+\epsilon_N+\sqrt6/N+(2M+1)\sqrt d\,\max_{\rm earlier\ in\ block} e_j .
$$

Choose $(2M+1)\sqrt d\le1/2$. Induction bounds all errors on that block by twice the sum of the first three terms when that bound is below 1. A bounded number of blocks suffices, using $\lfloor d/h\rfloor$ steps per full block. This proves convergence.

### 3. Uniform control of the finite test under H2

Assume to the contrary there are fixed $A,L$ and inputs with unbounded output along $N\to\infty$. Put $D=1+A$ and choose $0<\delta<1/L$ with $4D^2\sqrt\delta\le D/2$. Up to $j_*=\lfloor\delta/h\rfloor$, all $X$ norms are at most $2D$ for large $N$. Indeed unrolling through the next pre-rounded update costs at most $A+4D^2\sqrt\delta+\sqrt6/N$ including previous rounding. This is below $2D$, so clipping is inactive. This induction uses no control over the frequencies of the initial mass.

At $j_*$ the states have a uniform $X_{1/2}$ bound. For the half weight use

$$
 \frac{r^{1/2}}{(1+hr^2)^m}\le(mh)^{-1/4},\qquad
 \frac{r^{3/2}}{(1+hr^2)^m}\le(mh)^{-3/4}.
$$

The first estimate applies to initial data since $j_*h\ge\delta/2$ eventually. The second applies to the stress, with $h\sum_{m=1}^{j_*}(mh)^{-3/4}\le4\delta^{1/4}$. Rounding adds at most $(1+\sqrt3K)^{1/2}\sqrt6/N$. Uniform tail control and finite-dimensional compactness now give a subsequence converging in $X$. Its limit is real and solenoidal. Indeed the non-solenoidal part starts at zero and grows by at most $\sqrt6/N^2$ each step because the nonlinear term is projected and the heat resolvent is contractive.

By step 1 that limit generates a regular mild path on $[0,1]$. Step 2 applied from the numerical restart controls all remaining samples of the subsequence, contradicting unbounded output.

### 4. A single terminal observation detects failure

Suppose H2 fails. There is one smooth unbounded trajectory on $[0,T)$ by [the exact equivalence](Consequences.lean), in our rescaled coordinates. Pick a fixed integer $L$ with $1/L<T/2$. The speed is unbounded on the last $1/(2L)$ of the interval. For every desired threshold $R$, pick a peak above $\sqrt3(R+1)$ there. Translate its position to zero and simultaneously permute spatial and velocity axes so its first component has absolute value above $R+1$. Restart exactly $1/L$ before that peak.

All the restarted data lie, up to these symmetries, on a fixed compact interior time interval $[T-3/(2L),T-1/L]$. Smoothness gives a uniform bound on their absolute coefficient sums, for instance by four spatial derivatives and Cauchy–Schwarz. Translation preserves Euclidean coefficient length. Choose one integer $A\ge L$ strictly above $\sqrt6$ times the common $X$ bound.

Each of these data is approximable in $X$ by admissible arrays for every sufficiently large $N$. Truncate first to finitely many modes. For each nonzero $k$ choose two independent integer vectors in $k^\perp$, round the real and imaginary coordinates in that basis to multiples of $1/N$, and set the negative mode by conjugation. Round the real mean directly. The strict budget leaves room for these errors. Taking successively larger finite truncations proves the claim. Step 2 on this particular regular interval implies $F(A,L,N)>R$ for every sufficiently large $N$, where the cutoff may depend on $R$. This proves the asserted limit.

### Removing constant drift

The theorem still holds if the maximization is restricted to $a_0=0$. In step 4, let $m$ be the constant spatial mean of the unbounded exact velocity. Replace the velocity by $u(x+mt,t)-m$ and the pressure by $p(x+mt,t)$. The time derivative of the translation cancels the advection by the subtracted constant. This gives another unbounded trajectory, now of zero mean. Translations, axis permutations and the input approximation can preserve zero mean exactly. Step 3 already covers this smaller input set.

## Calibration and search

For the unrestricted test the exact solution $u=(e^{-t}\cos(y-128t),128,0)$ has constant pressure. Its divergence vanishes and the only nontrivial equation is $v_t+128v_y=v_{yy}$. Its first component never exceeds 1 in magnitude. For even $N$ with $K\ge1$ take $A=129$ and $L=1$. The only nonconstant positive harmonic is $(0,1,0)$. Before truncation its coefficient is multiplied by $(N-128i)/(N+1)$ at each step. No other harmonic can arise because the varying component is perpendicular to its own frequency. The exact rounded terminal first component at $N=128$ is

$$
 \frac{1785880499926401286404341}{262144}>6\cdot10^{18}.
$$

[Lean](Drift.lean) checks the scalar PDE, the true bound and the integer recurrence value. The reduction of the three-dimensional update to that recurrence is on paper. This extreme reading is spurious. The exact terminal value is $e^{-1}\cos(128)$, about $-0.25490$. The discrete value at $N=524288$ is about $-0.25892$.

The zero-mean test starts with $(24\cos y,32\cos z,40\cos x)$ at $L=16$. The three advection terms are nonzero. We evaluated seven grids from $N=27$ to $512$. These have small spatial cutoffs, from 1 to 3. The final scalar readings lie between 13.56 and 16.43. These are individual discrete trials only. They neither estimate the maximum $F$ from above nor settle growth for one input. Run `python3 point.py` to reproduce [all results](PointResults.txt).
