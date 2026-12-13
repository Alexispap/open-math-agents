import MildSlice
/-!
# Differentiating the heat convolution on a fixed spatial slice.
-/

namespace Mild
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
noncomputable section

lemma forward_kernel {a : ℝ} (ha : 0 < a) (x : Space) :
    HasDerivAt (fun ρ => heatKernel ρ x) (-H a x) a := by
  have hh := (kernel_deriv (t := 0) (s := -a) (by linarith) x).comp a (hasDerivAt_id' a).neg
  simpa [Function.comp_def] using hh

lemma neg_H (a : ℝ) (y z : Space) : -H a (y-z) = ∑ l, K₂ a y l z := by
  rw [sumK₂, neg_neg]

lemma heat_lap {u : Space → Space} (hu : SP u) {a : ℝ} (ha : 0 < a) (y : Space) :
    (∫ z, -H a (y-z) • u z) = (∫ z, K a y z • (∑ l, D l (D l u) z)) := by
  simp_rw [neg_H, Finset.sum_smul, Finset.smul_sum]
  rw [integral_finset_sum _ (fun j _ => hu.smul (K₂int y j ha)),
    integral_finset_sum _ (fun j _ => ((hu.partial j).partial j).smul (Kint y ha))]
  exact Finset.sum_congr rfl fun j _ => (ibp₂ y j hu ha).symm

lemma heat_deriv {u : Space → Space} (hu : SP u) {a : ℝ} (ha : 0 < a) (y : Space) :
    HasDerivAt (fun ρ => heat ρ u y) (∫ z, K a y z • (∑ l, D l (D l u) z)) a := by
  rw [← heat_lap hu ha]
  let F (ρ : ℝ) (z : Space) := K ρ y z • u z
  let G (ρ : ℝ) (z : Space) := -H ρ (y-z) • u z
  have hb := half_pos ha
  have hr := sqrt_pos.2 hb
  have hc : Continuous (G a) := by
    refine Continuous.smul ?_ hu.smooth.continuous
    unfold H heatKernel
    fun_prop
  have hn := Ioi_mem_nhds (half_lt_self ha)
  have hi := (Breakdown.FarField.Internal.KernelL1.integrable_bound Heat.C hr).comp_sub_left y
  obtain ⟨B,hB⟩ := compact_cell.exists_bound_of_continuousOn hu.smooth.continuous.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hn
    (Filter.eventually_of_mem hn fun ρ hρ => (hu.smul (Kint y (hb.trans hρ))).aestronglyMeasurable)
    (hu.smul (Kint y ha)) hc.aestronglyMeasurable ?_ (hi.mul_const (2/√(a/2)*B)) ?_).2
  · refine Eventually.of_forall fun z ρ hρ => ?_
    obtain ⟨x,hx,he⟩ := cell_rep hu.per z
    have hz : ‖u z‖ ≤ B := he ▸ hB x hx
    have hp := hb.trans hρ
    have hle := sqrt_le_sqrt (le_of_lt (show a/2 < ρ from hρ))
    have hm := Heat.maj_nonneg hr (y-z)
    have hm' := Heat.maj_nonneg (sqrt_pos.2 hp) (y-z)
    have hm'' : Heat.maj (√ρ) (y-z) ≤ Heat.maj (√(a/2)) (y-z) := by
      unfold Heat.maj Heat.C
      gcongr
    change ‖-H ρ (y-z) • u z‖ ≤ Heat.maj (√(a/2)) (y-z) * _
    rw [norm_smul,norm_neg]
    have hh := H_bound (sqrt_pos.2 hp) (y-z)
    rw [sq_sqrt hp.le] at hh
    refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans ?_
    rw [← mul_assoc,← mul_div_assoc,mul_comm _ (2:ℝ)]
    gcongr
  · refine Eventually.of_forall fun z ρ hρ => ?_
    exact (forward_kernel (hb.trans hρ) (y-z)).smul_const (u z)

#print axioms heat_deriv
end
end Mild
