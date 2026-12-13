import LocalMap

/-!
# Spatial regularity of bounded mild solutions

The map commutes with spatial translations after translating the initial
datum. The fixed point inherits its periods and at most twice its spatial
modulus of continuity throughout the contraction interval.
-/

namespace LocalSlab

open Breakdown Breakdown.FarField NavierStokes Restart FirstRecordConclusion
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
open Set MeasureTheory Filter Topology Real

noncomputable section
variable {T C M : ℝ} {a : Space → Space} {u : Path T}

def shift (u : Path T) (h : Space) : Path T :=
  u.compContinuous ⟨fun p : Domain T => (p.1+h, p.2),
    (continuous_fst.add continuous_const).prodMk continuous_snd⟩

lemma shift_apply (h : Space) (p : Domain T) : shift u h p = u (p.1+h,p.2) := rfl

lemma shift_norm (h : Space) : ‖shift u h‖ ≤ ‖u‖ :=
  BoundedContinuousFunction.norm_compContinuous_le _ _

lemma shift_nonlin (hT : 0 ≤ T) (h : Space) (p : Domain T) :
    nonlin hT (shift u h) p = nonlin hT u (p.1+h,p.2) := by
  simp only [nonlin,lag,term,quad,shift_apply,sub_add_eq_add_sub]

lemma free_int (ha : InitialVelocityConditionPeriodic a) (p : Domain T) :
    Integrable (fun z => heatKernel 1 z • a (p.1 - √p.2.val • z)) := by
  obtain ⟨M,_,hb⟩ := bounded_datum ha
  have hc : Continuous (fun z => heatKernel 1 z • a (p.1 - √p.2.val • z)) := by
    have := ha.smooth.continuous
    unfold heatKernel
    fun_prop
  refine (gaussian_int.mul_const M).mono' hc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (gaussian_pos z)]
  exact mul_le_mul_of_nonneg_left (hb _) (gaussian_pos z).le

lemma free_shift_bound (ha : InitialVelocityConditionPeriodic a) (h : Space)
    {B : ℝ} (hb : ∀ x, ‖a (x+h) - a x‖ ≤ B) (p : Domain T) :
    ‖freePath a (p.1+h,p.2) - freePath a p‖ ≤ B := by
  rw [freePath,freePath,← integral_sub (free_int ha (p.1+h,p.2)) (free_int ha p)]
  refine (norm_integral_le_of_norm_le (gaussian_int.mul_const B)
    (Eventually.of_forall fun z => ?_)).trans_eq ?_
  · rw [← smul_sub, norm_smul,Real.norm_eq_abs,abs_of_pos (gaussian_pos z)]
    simp only [← sub_add_eq_add_sub]
    exact mul_le_mul_of_nonneg_left (hb _) (gaussian_pos z).le
  · rw [integral_mul_const,Heat.mass,one_mul]

lemma shift_bound (ha : InitialVelocityConditionPeriodic a) (hc : 0 < C) (hC : SpatialBound C)
    (hm : 0 < M) (hT : 0 < T) (hs : T ≤ lifespan C M) (hu : ‖u‖ ≤ 2*M)
    (hf : actual.P a T u = u) (h : Space) {B : ℝ} (hb : ∀ x, ‖a (x+h) - a x‖ ≤ B) :
    ‖shift u h - u‖ ≤ 2*B := by
  have hb' := (norm_nonneg _).trans (hb 0)
  have he (p : Domain T) : u p = freePath a p + nonlin hT.le u p :=
    (congrArg (fun w : Path T => w p) hf.symm).trans (iterate_eq hT.le ha u p)
  have hh : ‖shift u h - actual.P a T (shift u h)‖ ≤ B := by
    apply (BoundedContinuousFunction.norm_le hb').mpr
    intro p
    change ‖shift u h p - iterate a T (shift u h) p‖ ≤ B
    rw [shift_apply,he,iterate_eq hT.le ha,shift_nonlin,add_sub_add_right_eq_sub]
    exact free_shift_bound ha h hb p
  have hq := contraction actual ha hc hC hm hT hs ((shift_norm h).trans hu) hu
  rw [hf] at hq
  linarith [norm_sub_le_norm_sub_add_norm_sub (shift u h) (actual.P a T (shift u h)) u]

theorem periodic (ha : InitialVelocityConditionPeriodic a) (hc : 0 < C) (hC : SpatialBound C)
    (hm : 0 < M) (hT : 0 < T) (hs : T ≤ lifespan C M) (hu : ‖u‖ ≤ 2*M)
    (hf : actual.P a T u = u) (t : Icc (0:ℝ) T) : IsOnePeriodic (fun x => u (x,t)) := by
  intro x i
  let h := EuclideanSpace.single i (1:ℝ)
  have hb (z) : ‖a (z+h) - a z‖ ≤ 0 := by rw [ha.isOnePeriodic z i, sub_self, norm_zero]
  have hh := shift_bound ha hc hC hm hT hs hu hf h hb
  have eq : shift u h = u := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  exact congrArg (fun w : Path T => w (x,t)) eq

lemma datum_lipschitz (ha : InitialVelocityConditionPeriodic a) :
    ∃ L ≥ (0:ℝ), ∀ x y, ‖a y - a x‖ ≤ L*‖y-x‖ := by
  have hc := ha.smooth.continuous_fderiv (by simp)
  have hd := ha.smooth.differentiable (by simp)
  obtain ⟨K,hK⟩ := compact_cell.exists_bound_of_continuousOn hc.continuousOn
  have hp (v : Space) : IsOnePeriodic (fun z => fderiv ℝ a z v) := by
    intro z i
    let e := EuclideanSpace.single i (1:ℝ)
    have he : (fun x => a (x+e)) = a := funext (fun x => ha.isOnePeriodic x i)
    have hh := (hd (z+e)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const e)
    change HasFDerivAt (fun x => a (x+e)) _ z at hh
    rw [he] at hh
    exact congrArg (fun l : Space →L[ℝ] Space => l v) hh.fderiv.symm
  have hb (x : Space) : ‖fderiv ℝ a x‖ ≤ max 0 K := by
    refine ContinuousLinearMap.opNorm_le_bound _ (le_max_left _ _) fun v => ?_
    obtain ⟨y,hy,he⟩ := cell_rep (hp v) x
    rw [← he]
    exact ContinuousLinearMap.le_of_opNorm_le _ ((hK y hy).trans (le_max_right _ _)) v
  exact ⟨max 0 K,le_max_left _ _,fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z) (fun z _ => hb z)
      (mem_univ x) (mem_univ y)⟩

lemma path_lipschitz (ha : InitialVelocityConditionPeriodic a) (hc : 0 < C) (hC : SpatialBound C)
    (hm : 0 < M) (hT : 0 < T) (hs : T ≤ lifespan C M) (hu : ‖u‖ ≤ 2*M)
    (hf : actual.P a T u = u) {L : ℝ} (hL : ∀ x y, ‖a y - a x‖ ≤ L*‖y-x‖)
    (t : Icc (0:ℝ) T) (x y : Space) : ‖u (y,t) - u (x,t)‖ ≤ 2*L*‖y-x‖ := by
  have hb (z : Space) : ‖a (z+(y-x)) - a z‖ ≤ L*‖y-x‖ := by
    simpa only [add_sub_cancel_left] using hL z (z+(y-x))
  have hh := shift_bound ha hc hC hm hT hs hu hf (y-x) hb
  have hz := ((shift u (y-x) - u).norm_coe_le_norm (x,t)).trans hh
  simpa only [BoundedContinuousFunction.sub_apply,shift_apply,add_sub_cancel,mul_assoc] using hz

theorem mild_periodic_exists :
    ∃ δ > (0:ℝ), ∀ (a : Space → Space), InitialVelocityConditionPeriodic a →
      ∃ L ≥ (0:ℝ), (∀ x y, ‖a y - a x‖ ≤ L*‖y-x‖) ∧
        ∀ M : ℝ, 1 ≤ M → (∀ x, ‖a x‖ ≤ M) → ∀ T ∈ Ioc (0:ℝ) (δ/M^2),
          ∃ u : Path T, ‖u‖ ≤ 2*M ∧ actual.P a T u = u ∧
            (∀ t : Icc (0:ℝ) T, IsOnePeriodic (fun x => u (x,t))) ∧
            ∀ t : Icc (0:ℝ) T, ∀ x y, ‖u (y,t) - u (x,t)‖ ≤ 2*L*‖y-x‖ := by
  obtain ⟨C,hc,hC⟩ := positive_spatial
  refine ⟨(1/(16*C))^2, by positivity, ?_⟩
  intro a ha
  obtain ⟨L,hl,hL⟩ := datum_lipschitz ha
  refine ⟨L,hl,hL,?_⟩
  intro M hm hM T ht
  have hm' : 0 < M := by linarith
  have hs : T ≤ lifespan C M := ht.2.trans_eq (by unfold lifespan; rw [← div_pow,div_div])
  obtain ⟨u,hu,hf⟩ := fixed actual ha hc hC hm hM ht.1 hs
  exact ⟨u,hu,hf,periodic ha hc hC hm' ht.1 hs hu hf,
    path_lipschitz ha hc hC hm' ht.1 hs hu hf hL⟩

#print axioms shift_bound
#print axioms periodic
#print axioms path_lipschitz
#print axioms mild_periodic_exists

end
end LocalSlab
