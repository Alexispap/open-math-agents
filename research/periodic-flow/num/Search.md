# Independent trial fields for the rotating similarity equation

The [Alpöge–Buckmaster manuscript](https://github.com/tristanbuckmaster/navier-stokes/blob/ad53419de079eb8f95f60313473374624a348546/paper/finite-time-blow-up-navier-stokes.pdf), §§7.1, B.1 and C.1–2, specifies the equations and the shape of the trial space. All numbers and fields below are from our own restricted search. We do not have the authors' coefficients. No H2 counterexample or full profile certificate follows.

## Results

The first three norm columns are floating-point diagnostics. Each validation grid doubles both dimensions and refits the pressure. The last two columns are integer lower bounds computed separately by rational arithmetic for those exact stored coefficients. They hold for any pressure. The last column also permits any square-integrable additive force supported in the ball of radius 32,768, our chosen test radius.

|field|real parameters|grid|initial H|fitted H|validation H|lower H unforced|lower H outside ball|
|---|---:|---:|---:|---:|---:|---:|---:|
|basic|171|20²|791564|107137.77|107136.63|15442|2103|
|coupled|287|20²|791564|106531.01|106529.89|15193|2106|
|rich|581|24²|655479|73100.45|73100.22|5002|1064|
|high|433|26²|587473|58538.97|58538.80|982|317|
|fine|641|30²|541662|45131.55|45131.60|477|424|
|flat|641|30²|586499|42996.07|42996.10|1855|3|

For the manuscript's specified constants, (7.23)–(7.24) and the inequalities at the end of Appendix B imply a required residual norm below 1/8, since c₁ ≥ 3/50, ε < 0.0075 and the other terms are nonnegative. This test rejects the six specific fields above under the indicated forcing restriction. It gives no bound for different fields or for the support of the authors' auxiliary forces. Their actual certificate also needs parameter dependence, adjoints, coercivity and uniform bounds. This experiment provides none of those.

## Search choices

Write R = |y|, x = R/(R+32), e = y₃/R, q = 1−e², D = x(1−x)∂ₓ, d = 32²x²+45²(1−x)². We use the frame (n,p,a) of (B.4) with n = y/R. Here S = 9/25, the phase radius is 45, and a mode (m,l) means

    exp(i 19 m φ + i l (2π/S) [log(1+R²/45²) − Sθ]).

The fields are given by (B.7) and (B.8) with h₀=2, h=1, g=1. Each scalar polynomial uses tensor products of ordinary Legendre polynomials Pᵢ(2x−1)Pⱼ(e). For m=0, Ψ = γe + x times an odd polynomial in e and the swirl polynomial is x times another odd polynomial in e. For m≠0 the two polynomials A,B allow both parities. The basic modes are (0,0), (1,1) and their reality and rotation images. Coupled and rich add (0,2), (2,0), (2,2) and images. Each nonlinear output harmonic is retained. The radial phase derivative is 4πil 32² x²/(Sd), which has no term of order 1/R at infinity.

The flat variant kills the term of order 1/R² in every velocity component. For each radial degree i through N, use Pᵢ − rᵢ Pₙ/rₙ, where n=N+1 and rᵢ=3+i(i+1). Here the argument is 2x−1. Also replace γe by γe(1−2xPₙ/rₙ) inside Ψ. Thus ∂ₓ(x³A), ∂ₓ(x³B), ∂ₓ(x²Ψ) and ∂ₓ(x²T) vanish at x=1. Multiplication by R turns all velocity prefactors into constants times these weighted polynomials. D and the phase derivative preserve the absence of the 1/R² term. These constraints improve this search's far-field test but do not suffice.

To exclude collapse to zero we fix the mean azimuthal velocity averaged in the cylindrical rectangle [16,24] × [15,30] to 150. The (1,1) radial coefficient without phase averages to 12+0i on [40,50] × [4,9]. These are our heuristic normalizations imposed with 12² Gauss nodes. Damped Gauss–Newton steps preserve them. At each step we project out a finite pressure-gradient space by weighted least squares. The pressure fit is only a numerical diagnostic for (C.1).

## Independent lower bound

Let F = T_S W + (W·∇)W + f + ∇p in the space H of §7.1, with f supported in R ≤ b. Take ξ = b/(b+32) and

    t = max(x−ξ,0)² (1−x)⁴ d² e,       Φ = t a.

Φ is divergence-free, time independent and zero in the forcing ball. It is continuously differentiable across the cutoff, so its second derivatives have no surface measure. It is O(R²) at the origin and O(R⁻⁴) at infinity. Radial cutoffs preserve divergence freedom, so approximation by compactly supported smooth divergence-free tests removes any pressure. The velocity is O(R⁻¹) and its spatial gradient O(R⁻²) at infinity, so the boundary terms in integration by parts vanish. For these modes the leading time derivative cancels the leading radial phase contribution in T_S. Thus the raw residual is square integrable.

Let U₀,U₁,U₂ be the real components of W in (n,p,a). Use angle and period averages T = mean U₂ and M₂ⱼ = mean(U₂ Uⱼ). The adjoint of the linear part on Φ is

    a [−t − Dt/2 − (D²t + Dt + q tₑₑ − 4e tₑ − 2t)/R²].

Indeed the adjoint of y·∇ is −3−y·∇ and the angular Laplacian on t a is a(q tₑₑ−4e tₑ−2t). The advection term integrates to minus W·(W·∇)Φ. Differentiating a = (−y₂,y₁,0)/R gives

    W·(W·∇)Φ = (q/R) U₂ [U₀(Dt−t) − q U₁ tₑ].

With J = 32³ x²/(1−x)⁴, integrate over ξ ≤ x ≤ 1 and −1 ≤ e ≤ 1. Then

    A + πB = ⟨F,Φ⟩/(2π)
           = ∫ J q {T [−t−Dt/2−(D²t+Dt+q tₑₑ−4e tₑ−2t)/R²]
                    − [M₂₀(Dt−t)−q M₂₁ tₑ]/R} dx de,
    C = ‖Φ‖²/(2π) = ∫ J q t² dx de,
    ‖F‖ ≥ √(2π/C) |A + πB|.

Only opposite modes pair. The rotation images contribute equally after integration because t is odd in e. For m≠0 only U₂ contains a π/d correction and for m=0 only U₁ does. Hence neither product uses a squared correction. The factor d² in t cancels the denominators even after one derivative in the nonlinear term. The remaining integrands are polynomials with rational coefficients separately for A,B,C. Each binary64 coefficient is read as its exact dyadic value. Integrate monomials directly. Enclose π by Machin's identity using 16 and 17 alternating terms, then take an integer square root of the rational lower estimate. All these steps in weak_test.py use rational or integer arithmetic after input conversion. The integration and its relation to the trial velocities rely on the displayed derivation and Python with SymPy.

## What Lean checked

[Certificate.lean](../Certificate.lean) contains the six exact rational triples at radius 32,768. It imports only mathlib. For any vectors F and Φ in a real inner product space, the two identities

    ⟨F,Φ⟩ = 2π(A + πB),      ⟨Φ,Φ⟩ = 2πC

imply the corresponding integer lower bound from the last column. Lean proves this implication directly using Cauchy–Schwarz and 3.14159 ≤ π ≤ 3.14160. The theorem ProfileCertificate.three_le_residual gives the common bound 3 ≤ ‖F‖. The theorem ProfileCertificate.incompatible contradicts (7.23)–(7.24) assuming the stated scalar inequalities. The proof uses only the standard axioms propext, Classical.choice and Quot.sound. It leaves the two integral identities for the actual fields external and proves no general impossibility result.

## Reproduction

Run in this directory with Python 3, NumPy and SymPy. To check the stored inputs without repeating a floating-point optimization, run the weak test and cross-check commands. A new search can produce different binary coefficients on a different machine. The files ending in .weak.json include SHA-256 of the little-endian binary64 values and rational A,B,C for each cutoff.

    python3 profile_search.py --out basic
    python3 profile_search.py --ds 4 --de 6 --n 20 --steps 30 --vel2 --out coupled
    python3 profile_search.py --ds 6 --de 8 --n 24 --steps 35 --vel2 --out rich
    python3 profile_search.py --ds 7 --de 10 --n 26 --steps 35 --out high
    python3 profile_search.py --ds 9 --de 12 --n 30 --steps 40 --out fine
    python3 profile_search.py --ds 9 --de 12 --n 30 --steps 40 --flat --out flat
    python3 weak_test.py basic coupled rich high fine flat
    python3 crosscheck.py basic coupled rich high fine flat
    python3 emit_bounds.py

The final command regenerates ../Certificate.lean. Run `lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false /absolute/path/to/Certificate.lean` inside a matching mathlib project. The local check used Lean 4.27.0.

The cross-check independently differentiates the strong residual on 32² nodes on each exterior domain. In all 24 comparisons the normalized pairing passed an absolute tolerance of 10⁻⁵ plus a relative tolerance of 10⁻⁹. At the extra cutoff 2²⁰ the flat field has an especially small pairing and relative error about 1.23×10⁻⁴. These diagnostics do not enter the rational lower bounds.
