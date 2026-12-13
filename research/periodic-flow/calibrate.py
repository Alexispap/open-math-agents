"""Reproduce the two transverse trials in Transverse.md using integer arithmetic.

Run with Python 3 and the original point.py in the same directory.
The reduced recurrence is checked against the three-dimensional update
for both arrays on the first four dyadic meshes.
"""
from fractions import Fraction

import point


def original(n, d):
    a = {
        **point.wave(2, 1, 64*n),
        (0, 1, 0): (0, 0, 0, -n//2, 0, 0),
        (0, -1, 0): (0, 0, 0, n//2, 0, 0),
    }
    if d:
        a[point.origin] = (0, d, 0, 0, 0, 0)
    return point.point(n, 1, 130, a)


def reduced(n, d):
    """Signed readout for f(0,y,z)=sin(y), v(0,z)=128 cos(z)+d/n."""
    assert n >= 32 and n % 2 == 0 and d in (0, 1)
    k = point.width(n)
    q, cap = n**3, n**15
    mean, b = d*n*n, 64*q
    modes = [(0, -q//2)] + [(0, 0)]*k

    def trunc(x, den):
        assert abs(x)//den < cap, "Unexpected clipping"
        return (-1 if x < 0 else 1)*(abs(x)//den)

    for _ in range(n):
        nxt = []
        for j, (x, y) in enumerate(modes):
            u, v = modes[abs(j-1)]
            r, s = modes[j+1] if j < k else (0, 0)
            den = q*(n + 1 + j*j)
            real = trunc(n*q*x + mean*y + b*(v+s), den)
            imag = trunc(n*q*y - mean*x - b*(u+r), den)
            nxt.append((real, imag))
        modes = nxt
        b = trunc(n*b, n+1)

    return Fraction(2*(modes[0][0]+2*sum(x for x, _ in modes[1:])), q)


if __name__ == "__main__":
    print("N  K  absolute_gap  N_times_gap  reference_checked")
    for m in range(5, 15):
        n = 2**m
        pair = tuple(reduced(n, d) for d in (0, 1))
        if n <= 256:
            assert pair == tuple(original(n, d) for d in (0, 1))
        gap = abs(pair[1] - pair[0])
        print(n, point.width(n), gap, n*gap, n <= 256)
