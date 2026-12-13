import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Scalar check of the drift experiment in Point.md. The PDE reduction to the
scalar drift-diffusion equation and the harmonic reduction of the scheme
are given in the note. No claim of an unbounded Navier–Stokes trajectory.
-/
namespace Drift
open Real

noncomputable def v (t y : ℝ) : ℝ := exp (-t) * cos (y - 128*t)

theorem speed (y : ℝ) {t : ℝ} (ht : 0 ≤ t) : |v t y| ≤ 1 := by
  rw [v,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_one₀ (exp_le_one_iff.mpr (by linarith)) (abs_nonneg _) (abs_cos_le_one _)

theorem equation (t y : ℝ) :
    deriv (fun s => v s y) t + 128 * deriv (v t) y = deriv (deriv (v t)) y := by
  have dt := (hasDerivAt_id' t).neg.exp.mul
    (((hasDerivAt_id' t).const_mul (128:ℝ)).const_sub y).cos
  have dy (z : ℝ) : HasDerivAt (v t) (exp (-t) * (-sin (z-128*t)*1)) z :=
    ((hasDerivAt_id' z).sub_const (128*t)).cos.const_mul _
  have dy' := funext (fun z => (dy z).deriv)
  have dyy := (((hasDerivAt_id' y).sub_const (128*t)).sin.neg.mul_const 1).const_mul (exp (-t))
  rw [show deriv (fun s => v s y) t = _ from dt.deriv, dy',
    show deriv (fun z => exp (-t) * (-sin (z-128*t)*1)) y = _ from dyy.deriv]
  simp only [Pi.neg_apply]
  ring

def chop (x : ℤ) := max (-(128:ℤ)^15) (min ((128:ℤ)^15) (x.tdiv 129))
def iterate : ℕ → ℤ × ℤ
  | 0 => (1048576,0)
  | j+1 => let (x,y) := iterate j
           (chop (128*x+128*y), chop (128*y-128*x))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem false_peak :
    2 * (iterate 128).1 = 1785880499926401286404341 * 8 ∧
    2 * (iterate 128).1 > 6 * 10^18 * (128:ℤ)^3 := by decide +kernel

end Drift
#print axioms Drift.speed
#print axioms Drift.equation
#print axioms Drift.false_peak
