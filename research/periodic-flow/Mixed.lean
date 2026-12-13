import PressureLimit

/-!
# Three integrations by parts for the mixed spatial derivatives

All derivatives are in the integration variable z, so the third derivative
has the opposite sign from the one used in the Leray kernel.
-/

namespace Pressure
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open Breakdown.FarField.Internal.KernelL1 InnerProductSpace Mild
noncomputable section
set_option maxHeartbeats 1400000

def mixed (a : ℝ) (y : Space) (i j : Fin 3) (z : Space) :=
  (y-z) i / (2*a) * K₁ a y j z - (if i = j then 1 else 0) / (2*a) * K a y z

variable {a : ℝ} (y : Space) (i j k : Fin 3)

lemma coord_deriv (z : Space) :
    HasFDerivAt (fun z : Space => (y-z) i / (2*a))
      (-(2*a)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub y)
  have he : (fun z : Space => (y-z) i / (2*a)) =
      (fun z => (EuclideanSpace.proj (𝕜 := ℝ) i ∘ (fun z => y-z)) z * (2*a)⁻¹) := by
    funext w
    simp [div_eq_mul_inv]
  rw [he]
  convert hd.mul_const ((2*a)⁻¹) using 1
  ext w
  simp [mul_comm]

lemma mixed_diff : Differentiable ℝ (mixed a y i j) :=
  fun z => ((coord_deriv y i z).differentiableAt.mul (K₁diff y j z)).sub
    ((Kdiff y z).const_mul _)

lemma first (z : Space) :
    fderiv ℝ (K₁ a y i) z (unitVector j) = mixed a y i j z := by
  have hd := (coord_deriv (a := a) y i z).mul ((Kdiff (a := a) y z).hasFDerivAt)
  unfold K₁
  erw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, dK]
  simp [mixed, unitVector, EuclideanSpace.single_apply, div_eq_mul_inv]
  split_ifs <;> ring

lemma second (z : Space) :
    fderiv ℝ (mixed a y i j) z (unitVector k) = -heatKernelThird i j k a (y-z) := by
  have hd := ((coord_deriv (a := a) y i z).mul ((K₁diff (a := a) y j z).hasFDerivAt)).sub
    (((Kdiff (a := a) y z).hasFDerivAt).const_mul ((if i = j then 1 else 0) / (2*a)))
  unfold mixed
  erw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, first, dK]
  simp [mixed,K₁,K,unitVector,EuclideanSpace.single_apply,heatKernelThird,div_eq_mul_inv]
  split_ifs <;> ring

lemma mixed_int (ha : 0 < a) : Integrable (mixed a y i j) := by
  have hm := (((K₂int y i ha).add (K₂int y j ha)).add ((Kint y ha).const_mul (2/a)))
  refine hm.mono' (mixed_diff y i j).continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  have hk : 0 < K a y z := by
    unfold K
    rw [← sq_sqrt ha.le]
    exact Heat.heat_pos (sqrt_pos_of_pos ha) _
  change |mixed a y i j z| ≤ K₂ a y i z + K₂ a y j z + 2/a * K a y z
  have hp := mul_pos ha hk
  unfold mixed K₁ K₂
  rw [abs_le]
  split_ifs <;> constructor <;> field_simp <;>
    nlinarith [mul_nonneg (sq_nonneg ((y-z) i - (y-z) j)) hk.le,
      mul_nonneg (sq_nonneg ((y-z) i + (y-z) j)) hk.le,
      mul_nonneg (sq_nonneg ((y-z) i)) hk.le, mul_nonneg (sq_nonneg ((y-z) j)) hk.le]

lemma third_int (ha : 0 < a) :
    Integrable (fun z => heatKernelThird i j k a (y-z)) := by
  obtain ⟨C,hC⟩ := heatKernelBounds_holds
  have hp : 0 ≤ C := by
    have hu := (abs_nonneg _).trans ((hC 1 zero_lt_one 0).2.2 i j k)
    simpa using hu
  have hm : Continuous (fun z => heatKernelThird i j k a (y-z)) := by
    unfold heatKernelThird heatKernel
    split_ifs <;> fun_prop
  have hr := sqrt_pos_of_pos ha
  refine (((integrable_bound C hr).comp_sub_left y).mul_const a⁻¹).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  refine ((hC a ha (y-z)).2.2 i j k).trans ?_
  have hd : 0 < ‖y-z‖ + √a := by positivity
  have he : a ≤ (‖y-z‖ + √a)^2 := by nlinarith [sq_sqrt ha.le, norm_nonneg (y-z)]
  field_simp
  exact mul_le_mul_of_nonneg_left he hp

theorem ibp₃ {u : Space → Space} (hu : SP u) (ha : 0 < a) :
    (∫ z, K a y z • D i (D j (D k u)) z) =
      (∫ z, heatKernelThird i j k a (y-z) • u z) := by
  rw [ibp y i ((hu.partial k).partial j) ha]
  have h₁ : (∫ z, K₁ a y i z • D j (D k u) z) = -(∫ z, mixed a y i j z • D k u z) := by
    simp_rw [← first]
    exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (by simp_rw [first]; exact (hu.partial k).smul (mixed_int y i j ha))
      (((hu.partial k).partial j).smul (K₁int y i ha))
      ((hu.partial k).smul (K₁int y i ha)) (K₁diff y i) (hu.partial k).diff
  rw [h₁, neg_neg]
  have h₂ : (∫ z, mixed a y i j z • D k u z) =
      -(∫ z, fderiv ℝ (mixed a y i j) z (unitVector k) • u z) :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (by simp_rw [second,neg_smul]; exact (hu.smul (third_int y i j k ha)).neg)
      ((hu.partial k).smul (mixed_int y i j ha)) (hu.smul (mixed_int y i j ha))
      (mixed_diff y i j) hu.diff
  simp_rw [h₂, second, neg_smul, integral_neg, neg_neg]

end
end Pressure

#print axioms Pressure.ibp₃
