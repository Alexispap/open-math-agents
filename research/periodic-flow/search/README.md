# A search with one terminal observation

These are integer evaluations of individual inputs for the one-point criterion. **No divergent sequence or H2 counterexample was established.** Every reading is for the prescribed discrete trajectory. The exact PDE can give a different value. In particular a finite peak or a finite sequence of large mesh differences is insufficient for a refutation.

## Inputs and selection

We used the $2\pi$-periodic convention. The reported quantity is the signed first velocity component at the origin after $N$ steps, at time $1/L$. All primary inputs have zero mean, the wave vectors of each seed span three dimensions, and the sum of absolute real and imaginary parts of the coefficients is $A=96$. The initial conditions are actual trigonometric polynomials, identical on every tested grid for a given seed.

[seeds.csv](seeds.csv) encodes 12,288 distinct initial arrays at $L=16$. Each block of six integers gives a wave vector $k$ and a vector $v$ perpendicular to it. Read the three low bits of the mask from least to most significant as the vector $m$. The coefficient at $k$ is $v$ if $m\cdot k$ is odd, $iv$ otherwise. Add its conjugate at $-k$. Each seed contains three to five conjugate pairs with $|k|_\infty=1$. The three families each contain 4,096 seeds.

* In **pressure** the first velocity component vanishes everywhere initially. The first component can develop through the pressure gradient.
* In **node** it vanishes at the origin initially, with velocity coefficient vectors spanning three dimensions.
* In **open** those vectors also span three dimensions, with no restriction on the first observation.

[trials.csv](trials.csv) records the first screen at $N=125$, then 128 candidates per family at $343$, twelve at $729$ and two at $1331$. Ranking uses the minimum magnitude seen over the screening stages, favoring a large signal across cutoffs. The best survivor per family also ran at $N=27,64,216,512,2197$. These are 12,729 evaluations. The three finalists are IDs 166, 7785 and 8671. The selection is heuristic and gives no upper bound for the full input set.

[dyadic.csv](dyadic.csv) contains 24 further evaluations of the three finalists. For each adjacent pair it gives the exact rational $N(x_{2N}-x_N)^2$ in the row for $2N$. For seed 166 this exceeds 1 on all seven pairs tested from $N=32$ to $N=2048$. The last score fell from about 6329 to 344. These data cover spatial cutoffs from 1 to 7, with changes in both time resolution and spatial truncation. No inference about infinitely many such pairs is justified.

|Seed|$N=125$|$N=343$|$N=729$|$N=1331$|$N=2197$|$N=4096$|
|---|---:|---:|---:|---:|---:|---:|
|166|40.209|49.050|44.913|47.394|45.940|46.973|
|7785|41.538|42.364|42.330|43.907|43.589|42.990|
|8671|50.928|48.407|48.799|49.149|48.982|48.890|

## Initial pressure and a second search

Seed 166 has $(b,c,d)=(19,14,15)$ in the family

$$
 u_0=(0,-2b\sin z,2c\cos(x-y)-2d\cos(x+y)),\qquad A=2(b+c+d).
$$

For any smooth solution with this datum and $b,c,d\ge0$, the initial pressure, up to a constant, is

$$
 p_0=-\frac{8b}3\cos z\,[c\sin(x-y)+d\sin(x+y)].
$$

Indeed $-\Delta p_0=2(\partial_z u_{0,2})(\partial_y u_{0,3})$ and each product harmonic has squared frequency 3. At the origin the exact initial acceleration of the first component is $8b(c+d)/3\le A^2/6$. Equality holds at $b=c+d$. Thus even a field with no initial first component can produce a high signal quickly. This calculation is on paper.

[pressure.csv](pressure.csv) gives a refinement for this family. For scale 1, use integers $8\le b\le40$, $2\le c\le\lfloor(48-b)/2\rfloor$, $d=48-b-c$ and $L$ in 7, 10, 13, 16, 19, 22, 25, 28. For scale 8, multiply the three coefficients and $L$ by 8. This yields 2,840 field/time pairs per scale. The two budgets are separate experiments. No comparison across different budgets or times is used to infer growth with $N$.

At each scale, the strongest 96 readings advance to $N=343$, twelve to $729$, two to $1331$, one to $2197$. Refined scores weight the new magnitude by 0.6 and the prior score by 0.4. The finalists also ran on five other grids. The file contains 5,912 evaluations. Selection assigns zero to signals with a clipped coefficient or a maximum discrete kinetic energy more than 1.005 times the initial value. This screen is a heuristic. Exact integer values are kept also for unsuccessful candidates. Some coarse trials, especially at the larger budget, have spurious energy growth.

|$A$|$L$|$(b,c,d)$|$N=1331$|$N=2197$|
|---:|---:|---|---:|---:|
|96|19|(24,12,12)|51.745|50.792|
|768|152|(184,96,104)|472.385|451.737|

## Changing the mean by one grid unit

[mean.csv](mean.csv) adds $e_j/N$ to the initial field for one axis at a time, keeping all other coefficients fixed. Each perturbed output is paired with its unperturbed output at the same $N,L$. The columns baseline and perturbed are integer numerators, with one common denominator. For each pair the allowed budget is $A+1$. The following values are the largest absolute differences over all three choices of $j$.

|Seed|125|343|729|1331|2197|
|---|---:|---:|---:|---:|---:|
|166, $L=16$|0.00471910|0.00109564|0.00057429|0.00044390|0.00025646|
|High, $L=152$|0.00718694|0.00037734|0.00009633|0.00034769|0.00012293|

All 30 differences are smaller than 1.

## Numerical checks

[fast.cpp](fast.cpp) uses the fact that the phase rule above is preserved. Multiplying two real or purely imaginary coefficients and then multiplying by $-i$ gives the phase for the sum frequency, up to sign. Projection, division and truncation preserve the allowed phase. [mean.cpp](mean.cpp) evolves both real and imaginary parts, since the nonzero mean breaks this phase symmetry. Its two inputs use the additive sublattice $k_x+k_y$ even, preserved by convolution.

The integer state uses scale $N^3$ with stepwise truncation toward zero. A conservative bound on each intermediate is included in the two sources. If the bound fails, the fast evaluator returns a fallback flag before any unsafe multiplication. The primary driver can then fall back to Python integers. The separate mean driver stops on this flag. No run here exceeded the bound or required clipping. Energy fractions displayed in decimal are diagnostic. The terminal numerators and denominators are integers.

The original full complex Python evaluator matched 37 selected unperturbed outputs and all six mean-perturbed outputs at $N=125$. The comparisons are exact. These checks cover selected grids through $N=343$. No Lean verification of the full simulation is claimed.

## Reproduction

Use Python 3.13 and a C++17 compiler with signed 128-bit integer support. The search used Apple clang 21 on arm64. Place the original `point.py` here or one directory above. Run in a working copy, as the commands regenerate the CSV files.

```sh
clang++ -O3 -std=c++17 fast.cpp -o fast
clang++ -O3 -std=c++17 mean.cpp -o mean
python3 -B experiment.py
python3 -B pressure.py
python3 -B dyadic.py
python3 -B mean.py
python3 -B check.py
```

For a shorter check of the stored results compile `fast.cpp` and run only `python3 -B check.py`. The output is recorded in [check.log](check.log). The additional six checks are built into `mean.py`.

## Searching for a large response to the transverse shift

[Transverse.md](../Transverse.md) gives the precise mathematical tests. For this search we used $d=1$ and the score $N G_N(a,1)$, where only the second mean component is changed by $1/N$. The base data in [oddseeds.csv](oddseeds.csv) have zero mean, the wave vectors span three dimensions, and the coefficient vectors span space. There are 2,048 seeds, separate from the main screen. Each group of six numbers represents $(k,v)$, with coefficient $iv$ at $k$ and $-iv$ at $-k$. Each frequency satisfies $k_x+k_y$ even. This sublattice is closed under addition. Real initial velocities are odd, so the unperturbed readout is exactly zero at every step. Indeed multiplying two purely imaginary entries and then multiplying by $-i$ gives an imaginary entry. The projection and symmetric truncation preserve this property.

At scale $s=1$ or $8$, multiply the input by $s$ and fix $A=96s+1$, $L=12s$ throughout each run. After screening all seeds, keep 100, 16, 5, 2 and finally 1. The updated ranking score uses 60 percent of the present signal and 40 percent of the previous score. Reject maximum energy ratios over 1.00001 as a heuristic. There are 4,344 evaluations in [odd.csv](odd.csv). The raw values below are independent of the smoothed ranking score. Seed 1470 wins both runs. Its positive frequencies and coefficients at scale one are

$$
 (1,-1,-1)\mapsto i(9,0,9),\quad
 (1,-1,1)\mapsto i(8,0,-8),\quad
 (1,1,1)\mapsto i(-7,7,0).
$$

The [refinement](refine.csv) uses the smaller additive sublattice $k_x\equiv k_y\equiv k_z$ modulo two preserved by this particular seed. Both codes agree at the overlapping grid $N=3375$. For the original box at $N=125$, the full [Lean evaluator](../Finalist.lean) and [Python evaluator](../point.py) independently reproduce the integer numerators $-74584$ and $-92322$, with denominator $125^3$. Lean proves admissibility of those two input pairs. Their numerical evaluations are executable checks.

| Steps $N$ | Spatial cutoff $K$ | $A=97,L=12$ | $A=769,L=96$ |
|---:|---:|---:|---:|
|125|2|4.7734|5.9086|
|343|3|6.0897|8.7304|
|729|4|6.6698|8.4908|
|1331|5|7.7506|12.4666|
|2197|6|8.0911|11.9836|
|3375|7|8.1598|11.5797|
|4913|8|8.1098|12.2970|
|6859|9|7.9476|9.7820|
|9261|10|7.9148|11.1219|

A separate [floating-point calculation](gradient.py) uses the rotational form $P(u\times\operatorname{curl} u)$ of the nonlinear term in the velocity evolution. It projects onto a Fourier box of radius $K$, using more than $3K$ physical grid points in each direction so the quadratic product cannot wrap back into the retained frequencies. It integrates with classical fourth-order Runge–Kutta and evaluates $|\partial_y u_1(0,1/L)|/L$ directly. This checks the expected response to the change in mean using a different algorithm. At $K=10$, doubling the number of time steps from 60 to 120 changes each value by less than 0.00002. The spatial truncation remains important. [At $K=19$](gradient.csv) the estimates are 7.8022 and 10.6199. They come with no rigorous error enclosure.

To reproduce the last section, compile the two C++ programs as above and run

```sh
python3 -B transverse.py
python3 -B refine.py
python3 -B gradient.py
```

The refinement script generates and compiles a specialized copy of mean.cpp. The final diagnostic uses NumPy. Neither the finite readings nor their apparent stabilization establish a limit.
