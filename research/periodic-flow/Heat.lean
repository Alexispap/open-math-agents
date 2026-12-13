import Spatial

/-!
# Uniform smoothing of the actual free term, including large and very small shifts

A finite-difference argument avoids any differentiation of the initial datum.
We use the Gaussian bounds and the integrable majorant from CertTorus.
-/
namespace Heat
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Real
open Breakdown.FarField.Internal.KernelL1

noncomputable def C : ℝ := ((4 * π) ^ (3 / 2 : ℝ))⁻¹ * 40 ^ 5
noncomputable def maj (r : ℝ) (x : Space) := C / (‖x‖ + r)^4

lemma maj_nonneg {r : ℝ} (hr : 0 < r) (x : Space) : 0 ≤ maj r x := by
  unfold maj C
  positivity

lemma heat_pos {r : ℝ} (hr : 0 < r) (x : Space) : 0 < heatKernel (r^2) x := by
  rw [heatKernel_eq _ (sq_pos_of_pos hr), Real.sqrt_sq hr.le]
  positivity

lemma weighted {r : ℝ} (hr : 0 < r) (x : Space) :
    heatKernel (r^2) x * (‖x‖ + r) ≤ maj r x * r^2 := by
  have hh := pow_mul_gaussian_le ‖x‖ r (norm_nonneg _) hr 5 (by norm_num)
  rw [heatKernel_eq _ (sq_pos_of_pos hr), Real.sqrt_sq hr.le]
  have ha : 0 < ‖x‖ + r := by positivity
  unfold maj C
  field_simp
  rw [neg_div] at hh
  linarith only [hh]

lemma heat_bound {r : ℝ} (hr : 0 < r) (x : Space) :
    heatKernel (r^2) x ≤ maj r x * r := by
  apply le_of_mul_le_mul_right _ hr
  rw [mul_assoc, ← sq]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg x))
    (heat_pos hr x).le).trans (weighted hr x)

/-- A one-sided bound suffices. The two endpoints play interchangeable roles. -/
lemma shift {r : ℝ} (hr : 0 < r) (x y : Space) :
    heatKernel (r^2) x - heatKernel (r^2) y ≤ maj r x * ‖x-y‖ := by
  let d := ‖x-y‖
  have hd : 0 ≤ d := norm_nonneg _
  by_cases h : r ≤ d
  · have := (heat_bound hr x).trans (mul_le_mul_of_nonneg_left h (maj_nonneg hr x))
    exact (sub_le_self _ (heat_pos hr y).le).trans this
  let a := (‖x‖^2 - ‖y‖^2)/(4*r^2)
  have he : heatKernel (r^2) y = heatKernel (r^2) x * exp a := by
    unfold heatKernel
    rw [mul_assoc _ (exp _) (exp a), ← Real.exp_add]
    congr 2
    unfold a
    ring
  have hu : ‖y‖ ≤ ‖x‖ + d := by
    dsimp [d]
    linarith [norm_sub_norm_le y x, norm_sub_rev x y]
  have ha : 1 - exp a ≤ (‖x‖ + r) * d / r^2 := by
    apply le_trans (show 1 - exp a ≤ -a by linarith [Real.add_one_le_exp a])
    unfold a
    field_simp
    nlinarith [sq_le_sq.mpr (show |‖y‖| ≤ |‖x‖ + d| by
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]),
      mul_nonneg (norm_nonneg x) hd, mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hd]
  rw [he, ← mul_one_sub]
  refine (mul_le_mul_of_nonneg_left ha (heat_pos hr x).le).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hr)]
  have hw := mul_le_mul_of_nonneg_right (weighted hr x) hd
  dsimp [d] at *
  linarith only [hw]

lemma diff {r : ℝ} (hr : 0 < r) (x y z : Space) :
    |heatKernel (r^2) (y-z) - heatKernel (r^2) (x-z)| ≤
      (maj r (y-z) + maj r (x-z)) * ‖y-x‖ := by
  have h1 := shift hr (y-z) (x-z)
  have h2 := shift hr (x-z) (y-z)
  rw [sub_sub_sub_cancel_right] at h1 h2
  rw [norm_sub_rev] at h2
  exact abs_sub_le_iff.mpr ⟨h1.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (maj_nonneg hr _)) (norm_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (maj_nonneg hr _)) (norm_nonneg _))⟩

lemma integrable_free {r M : ℝ} (hr : 0 < r) {v : Space → Space} (hv : Continuous v)
    (hb : ∀ x, ‖v x‖ ≤ M) (x : Space) :
    Integrable (fun z => heatKernel (r^2) (x-z) • v z) := by
  have h : Continuous (fun z => heatKernel (r^2) (x-z) • v z) := by
    unfold heatKernel
    fun_prop
  refine ((((integrable_bound C hr).comp_sub_left x).mul_const r).mul_const M).mono'
    h.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (heat_pos hr _)]
  exact mul_le_mul (heat_bound hr _) (hb z) (norm_nonneg _) (mul_nonneg (maj_nonneg hr _) hr.le)

theorem lipschitz :
    ∃ L : ℝ, ∀ M : ℝ, 1 ≤ M → ∀ r : ℝ, 0 < r → ∀ v : Space → Space, Continuous v →
      (∀ x, ‖v x‖ ≤ M) → ∀ x y : Space,
      ‖(∫ z, heatKernel (r^2) (y-z) • v z) - (∫ z, heatKernel (r^2) (x-z) • v z)‖ ≤
        (L*M/r) * ‖y-x‖ := by
  let J := ∫ z : Space, (1 + ‖z‖) ^ (-(4 : ℝ))
  refine ⟨2*C*J,?_⟩
  intro M hm r hr v hv hb x y
  have hi (a : Space) : Integrable (fun z => maj r (a-z)) :=
    (integrable_bound C hr).comp_sub_left a
  have he (a : Space) : (∫ z, maj r (a-z)) = C * J * r⁻¹ := by
    rw [integral_sub_left_eq_self (maj r) volume a]
    exact integral_bound C hr
  rw [← integral_sub (integrable_free hr hv hb y) (integrable_free hr hv hb x)]
  refine le_trans (norm_integral_le_of_norm_le
    ((((hi y).add (hi x)).mul_const ‖y-x‖).mul_const M)
    (Filter.Eventually.of_forall fun z => ?_)) ?_
  · rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (diff hr x y z) (hb z) (norm_nonneg _)
      (mul_nonneg (add_nonneg (maj_nonneg hr _) (maj_nonneg hr _)) (norm_nonneg _))
  · simp only [Pi.add_apply, integral_mul_const, integral_add (hi y) (hi x), he]
    exact le_of_eq (by ring)

end Heat

#print axioms Heat.lipschitz
