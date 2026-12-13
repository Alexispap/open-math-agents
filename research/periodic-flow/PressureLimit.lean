import Pressure
import MildSlice

/-!
# Large heat times

Integration by parts puts the derivative on the Gaussian. Boundedness
of the pressure on a single periodic slice suffices.
-/

namespace Pressure
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open Breakdown.FarField.Internal.KernelL1 InnerProductSpace Mild
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
open scoped ContDiff
noncomputable section

lemma uniform_bound {u : Space → Space} (hu : SP u) : ∃ B, 0 ≤ B ∧ ∀ z, ‖u z‖ ≤ B := by
  obtain ⟨B,hB⟩ := compact_cell.exists_bound_of_continuousOn hu.smooth.continuous.continuousOn
  refine ⟨max 0 B,le_max_left _ _, fun z => ?_⟩
  obtain ⟨x,hx,he⟩ := cell_rep hu.per z
  exact he ▸ (hB x hx).trans (le_max_right _ _)

lemma decay {u : Space → Space} (hu : SP u) (y : Space) (i : Fin 3) :
    Tendsto (fun ρ => ∫ z, K ρ y z • D i u z) atTop (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := uniform_bound hu
  obtain ⟨C,hC⟩ := heatKernelBounds_holds
  let J := ∫ z : Space, (1 + ‖z‖) ^ (-(4 : ℝ))
  have hl := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (C*J*B)
  rw [mul_zero] at hl
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hl)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with ρ hρ
  have hr := sqrt_pos_of_pos hρ
  rw [ibp y i hu hρ, norm_neg]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := ((integrable_bound C hr).comp_sub_left y).mul_const B
  refine (integral_mono (hu.smul (K₁int y i hρ)).norm hi (fun z => ?_)).trans ?_
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ((hC ρ hρ (y-z)).2.1 i) (h z) (norm_nonneg _)
      ((abs_nonneg _).trans ((hC ρ hρ (y-z)).2.1 i))
  · rw [integral_mul_const, integral_sub_left_eq_self (fun z : Space => C / (‖z‖ + √ρ)^4)
      volume y, integral_bound C hr]
    change C*J*(√ρ)⁻¹*B ≤ C*J*B*(√ρ)⁻¹
    exact le_of_eq (by ring)

theorem limit (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T)
    (y : Space) (i : Fin 3) : Tendsto (q f s y i) atTop (𝓝 0) := by
  have hs' : s ∈ Ico 0 f.T := ⟨hs.1.le,hs.2⟩
  let p := (f.p · s)
  let v (j : Fin 3) (z : Space) := p z • unitVector j
  have hp : ContDiff ℝ ∞ p := f.eqn.2.2.2.2.1.comp_contDiff
    (contDiff_id.prodMk contDiff_const) (fun z => ⟨mem_univ _,hs'⟩)
  have hv (j : Fin 3) : SP (v j) :=
    ⟨hp.smul contDiff_const, fun z k => congrArg (· • unitVector j) (f.eqn.2.2.2.2.2.2 s hs' z k)⟩
  have he (z : Space) : gradient p z = ∑ j : Fin 3, D j (v j) z := by
    rw [← FirstRecordBridge.gradient_eq p z (hp.differentiable (by simp) z), gradientAt]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd := ((hp.differentiable (by simp) z).hasFDerivAt).smul_const (unitVector j)
    unfold D v
    rw [hd.fderiv]
    simp
  have ht : Tendsto (fun ρ => ∑ j : Fin 3, ∫ z, K ρ y z • D j (v j) z)
      atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun j _ => decay (hv j) y j)
  have hvlim : Tendsto (fun ρ => ∫ z, K ρ y z • gradient p z) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with ρ hρ
    simp_rw [he,Finset.smul_sum]
    exact (integral_finset_sum _ (fun j _ => ((hv j).partial j).smul (Kint y hρ))).symm
  exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).continuousAt.tendsto.comp hvlim

theorem pair (f : Slab.Solution) (h : PoissonTest f) : PressurePair f := by
  intro s τ hs hτ y
  simp_rw [← scalar f h hs hτ y _ (limit f hs y _)]
  exact (vec_eq _).symm

end
end Pressure

#print axioms Pressure.limit
#print axioms Pressure.pair
