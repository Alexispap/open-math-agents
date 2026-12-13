import Heat
import Mild
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Backward heat path on a compact regular slab

Rescale before taking the endpoint limits. The majorant for dominated
convergence is now independent of the lag even at the terminal slice.
-/

namespace Heat
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Real
open Breakdown.FarField.Internal.KernelL1 Set Filter Topology
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

theorem mass : (∫ z, heatKernel 1 z) = 1 := by
  have he : heatKernel 1 = fun z : Space =>
      (4 * π) ^ (-(3/2 : ℝ)) * exp (-(1/4:ℝ) * ‖z‖^2) := by
    funext z
    unfold heatKernel
    rw [mul_one, mul_one]
    congr 2
    ring
  rw [he, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  rw [finrank_euclideanSpace_fin, show π / (1 / 4) = 4 * π by ring, Real.rpow_neg (by positivity)]
  norm_num
  exact inv_mul_cancel₀ (by positivity)

theorem scale {r : ℝ} (hr : 0 < r) (z : Space) :
    heatKernel (r^2) (r • z) = (r^3)⁻¹ * heatKernel 1 z := by
  rw [heatKernel_eq _ (sq_pos_of_pos hr), Real.sqrt_sq hr.le, heatKernel_eq 1 zero_lt_one,
    Real.sqrt_one, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  rw [show -(r * ‖z‖)^2 / (4*r^2) = -‖z‖^2 / (4*(1:ℝ)^2) by field_simp]
  ring

theorem free_rescaled {r : ℝ} (hr : 0 < r) (v : Space → Space) (y : Space) :
    Mild.heat (r^2) v y = ∫ z, heatKernel 1 z • v (y - r • z) := by
  let g := fun z : Space => heatKernel (r^2) z • v (y-z)
  have changeVar := Measure.integral_comp_smul volume g r
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at changeVar
  have he : Mild.heat (r^2) v y = ∫ z, g z := by
    rw [← integral_sub_left_eq_self g volume y]
    simp only [Mild.heat, g, sub_sub_cancel]
  rw [he]
  have hg : (fun z => g (r • z)) =
      (fun z => (r^3)⁻¹ • (heatKernel 1 z • v (y-r • z))) := by
    funext z
    rw [show g (r • z) = heatKernel (r^2) (r • z) • v (y-r • z) from rfl,
      scale hr, mul_smul]
  rw [hg, integral_smul] at changeVar
  exact smul_right_injective _ (by positivity : (r^3)⁻¹ ≠ 0) changeVar.symm

theorem bounded_slab (f : Slab.Solution) {t : ℝ} (ht : t ∈ Ico 0 f.T) :
    ∃ B : ℝ, ∀ x, ∀ s ∈ Icc 0 t, ‖f.v x s‖ ≤ B := by
  have hc := compact_cell.prod (isCompact_Icc (a := (0:ℝ)) (b := t))
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (f := ↿f.v)
    (f.eqn.2.2.2.1.continuousOn.mono (fun _ hz =>
      ⟨mem_univ _,Icc_subset_Ico_right ht.2 hz.2⟩))
  refine ⟨B,?_⟩
  intro x s hs
  obtain ⟨y,hy,he⟩ := cell_rep (f.eqn.2.2.2.2.2.1 s (Icc_subset_Ico_right ht.2 hs)) x
  rw [← he]
  exact hB (y,s) ⟨hy,hs⟩

noncomputable def regularized (f : Slab.Solution) (t : ℝ) (y : Space) (s : ℝ) :=
  ∫ z, heatKernel 1 z • f.v (y - √(t-s) • z) s

theorem regularized_eq (f : Slab.Solution) (t : ℝ) (y : Space) {s : ℝ} (hs : s < t) :
    Mild.path f t y s = regularized f t y s := by
  have h := free_rescaled (Real.sqrt_pos.mpr (sub_pos.mpr hs)) (f.v · s) y
  rw [Real.sq_sqrt (sub_nonneg.mpr hs.le)] at h
  exact h

theorem regularized_self (f : Slab.Solution) (t : ℝ) (y : Space) :
    regularized f t y t = f.v y t := by
  simp only [regularized, sub_self, Real.sqrt_zero, zero_smul, sub_zero, integral_smul_const,
    mass, one_smul]

theorem regularized_continuous (f : Slab.Solution) {t : ℝ} (ht : t ∈ Ico 0 f.T) (y : Space) :
    ContinuousOn (regularized f t y) (Icc 0 t) := by
  obtain ⟨B,hB⟩ := bounded_slab f ht
  have hkg : Integrable (heatKernel 1) := by
    have hc : Continuous (heatKernel 1) := by unfold heatKernel; fun_prop
    refine (integrable_bound C zero_lt_one).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    have hz := heat_bound zero_lt_one z
    have hp := heat_pos zero_lt_one z
    rw [one_pow] at hz hp
    rw [Real.norm_eq_abs, abs_of_pos hp]
    exact hz.trans_eq (mul_one _)
  have hv := f.eqn.2.2.2.1.continuousOn
  intro s hs
  let g := fun (q : ℝ) (z : Space) => heatKernel 1 z • f.v (y - √(t-q) • z) q
  refine tendsto_integral_filter_of_dominated_convergence (F := g) (f := g s)
    (fun z => heatKernel 1 z * B) ?_ ?_ (hkg.mul_const B) ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hu : Continuous (fun x => f.v x q) := continuousOn_univ.mp
      (hv.comp (f := fun x => (x,q)) (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ => ⟨mem_univ _,Icc_subset_Ico_right ht.2 hq⟩))
    have hg : Continuous (g q) := by
      unfold g heatKernel
      apply Continuous.smul
      · fun_prop
      · exact hu.comp (continuous_const.sub (continuous_const.smul continuous_id))
    exact hg.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with q hq
    refine Filter.Eventually.of_forall fun z => ?_
    have hp := heat_pos zero_lt_one z
    rw [one_pow] at hp
    simp only [g, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (hB _ _ hq) hp.le
  · refine Filter.Eventually.of_forall fun z => ?_
    have hu : ContinuousOn (fun q => f.v (y - √(t-q) • z) q) (Icc 0 t) :=
      hv.comp (f := fun q => (y - √(t-q) • z,q)) (by fun_prop)
        (fun _ hq => ⟨mem_univ _, Icc_subset_Ico_right ht.2 hq⟩)
    exact tendsto_const_nhds.smul (hu s hs)

theorem endLimits (f : Slab.Solution) : Mild.EndLimits f := by
  intro t ht y a ha
  have hc := regularized_continuous f ht y
  constructor
  · rw [regularized_eq f t y ha.2]
    have sub : Icc 0 t ∈ 𝓝[>] a := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha.2)]
        with s hs hst
      exact ⟨ha.1.trans (le_of_lt hs), le_of_lt hst⟩
    have lim := (hc a ⟨ha.1,ha.2.le⟩).mono_of_mem_nhdsWithin sub
    apply Tendsto.congr' _ lim
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha.2)] with s hst
    exact (regularized_eq f t y hst).symm
  · rw [← regularized_self f t y]
    have sub : Icc 0 t ∈ 𝓝[<] t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (ha.1.trans_lt ha.2))] with s hs hst
      exact ⟨le_of_lt hst,le_of_lt hs⟩
    have lim := (hc t ⟨ht.1,le_rfl⟩).mono_of_mem_nhdsWithin sub
    apply Tendsto.congr' _ lim
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (regularized_eq f t y hs).symm

end Heat
#print axioms Heat.mass
#print axioms Heat.free_rescaled
#print axioms Heat.endLimits
