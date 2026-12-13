# Speed near two proposed terminal times

We tested the odd field 1470 at scale 8 with $L=96$ and the pressure-driven field 166 with $L=16$. The exact initial Fourier coefficients appear in [speed.py](speed.py). For each field fix the proposed time $T_*=1/L$ and measure the largest sampled speed at $t_j=T_*(1-j^{-2})$. If speed obeyed a lower bound $c/\sqrt{T_*-t}$ all the way to this time, the true maximum divided by $j$ would be at least $c\sqrt L$.

|Field|Cutoff|Speed at j=2|Speed at j=32|Speed / j at j=2|Speed / j at j=32|
|---|---:|---:|---:|---:|---:|
|Odd 1470 × 8|10|400.04|443.17|200.019|13.849|
|Odd 1470 × 8|15|404.53|446.90|202.266|13.966|
|Pressure 166|10|57.67|52.90|28.837|1.653|
|Pressure 166|15|57.67|52.86|28.836|1.652|

All four ratios fell at each successive observation. The speed of the odd field leveled off while that of the pressure field declined. There was no sustained growth signal at these proposed times.

The computation uses viscosity one on the $2\pi$-periodic torus. It integrates the projected rotational equation with fourth-order Runge–Kutta, using time steps at most $1/(8KL)$ and ending each block at the requested time. For box cutoffs $K=10,15$ the product grids have sides 32 and 48 respectively, exceeding $3K$ to avoid quadratic aliasing into the retained modes. Each velocity is evaluated on a separate uniform grid of $96^3$ points. We checked energy did not increase beyond rounding tolerance and retained modes remained divergence-free to numerical precision.

Run `python3 speed.py` with NumPy to regenerate [all 36 observations](speed.csv). This is a floating-point diagnostic independent of the integer one-point scheme. A spatial sample can miss a narrower peak. Neither spectral truncation nor time integration has a certified error bound here. Finite observations cannot exclude a later rise, a different terminal time, or blow-up of another solution.
