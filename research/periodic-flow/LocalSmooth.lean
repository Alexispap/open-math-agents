import LocalRegular
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Smooth dependence on the free term
Polarize the integrated quadratic map exactly. The derivative of id minus
the nonlinear term is invertible inside the contraction ball.
-/

namespace LocalSlab

open Breakdown NavierStokes MeasureTheory Set Topology Filter
open scoped ContDiff

noncomputable section

variable {T C M : ℝ} {a : Space → Space} (ha : InitialVelocityConditionPeriodic a) (hT : 0 ≤ T)

def N (ha : InitialVelocityConditionPeriodic a) (hT : 0 ≤ T) (u : Path T) :=
  update ha hT u - update ha hT 0

lemma N_eq (u : Path T) (p : Domain T) : N ha hT u p = nonlin hT u p := by
  change freePath a p + nonlin hT u p - (freePath a p + nonlin hT 0 p) = _
  rw [nonlin_zero,add_zero,add_sub_cancel_left]

def cross {X Y : Type} [Add X] [Sub Y] (f : X → Y) (u w : X) :=
  f (u+w) - f u - f w

lemma cross_comm {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (f : X → Y) (u w : X) :
    cross f u w = cross f w u := by unfold cross; rw [add_comm u w]; abel

variable (u v w : Path T) (p : Domain T) {τ : ℝ}

def pair (hT : 0 ≤ T) (u w : Path T) (p : Domain T) (τ : ℝ) (i j k : Fin 3) (z : Space) :=
  cross (fun b => term hT b p τ i j k z) u w

lemma pair_int (hτ : 0 < τ) (i j k : Fin 3) :
    Integrable (pair hT u w p τ i j k) :=
  ((term_int hT (u+w) p hτ i j k).sub (term_int hT u p hτ i j k)).sub (term_int hT w p hτ i j k)

lemma pair_add (c : ℝ) (τ : ℝ) (i j k : Fin 3) (z : Space) :
    pair hT (c • u + v) w p τ i j k z =
      c * pair hT u w p τ i j k z + pair hT v w p τ i j k z := by
  simp only [pair,cross,term,quad,BoundedContinuousFunction.add_apply,
    BoundedContinuousFunction.smul_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  ring

def crossLag (hT : 0 ≤ T) (u w : Path T) (p : Domain T) (τ : ℝ) :=
  cross (fun b => lag hT b p τ) u w

lemma crossLag_eq (hτ : 0 < τ) :
    crossLag hT u w p τ =
      -(∑ i, (∑ j, ∑ k, ∫ z, pair hT u w p τ i j k z) • unitVector i) := by
  have he (i j k : Fin 3) : (∫ z, pair hT u w p τ i j k z) =
      (∫ z, term hT (u+w) p τ i j k z) - (∫ z, term hT u p τ i j k z) -
        (∫ z, term hT w p τ i j k z) := by
    unfold pair cross
    erw [integral_sub ((term_int hT (u+w) p hτ i j k).sub (term_int hT u p hτ i j k))
      (term_int hT w p hτ i j k), integral_sub (term_int hT (u+w) p hτ i j k)
        (term_int hT u p hτ i j k)]
  simp only [crossLag,cross,lag,he,Finset.sum_sub_distrib,sub_smul]
  abel

lemma crossLag_add (hτ : 0 < τ) (c : ℝ) :
    crossLag hT (c • u + v) w p τ =
      c • crossLag hT u w p τ + crossLag hT v w p τ := by
  have he (i j k : Fin 3) : (∫ z, pair hT (c • u + v) w p τ i j k z) =
      c * (∫ z, pair hT u w p τ i j k z) + (∫ z, pair hT v w p τ i j k z) := by
    simp_rw [pair_add]
    rw [integral_add ((pair_int hT u w p hτ i j k).const_mul c)
      (pair_int hT v w p hτ i j k), integral_const_mul]
  rw [crossLag_eq hT _ _ _ hτ,crossLag_eq hT _ _ _ hτ,crossLag_eq hT _ _ _ hτ]
  simp only [he,Finset.sum_add_distrib,← Finset.mul_sum,add_smul,mul_smul,← Finset.smul_sum,
    neg_add,smul_neg]

lemma crossLag_int : IntervalIntegrable (crossLag hT u w p) volume 0 p.2.val :=
  ((lag_int hT (u+w) p).sub (lag_int hT u p)).sub (lag_int hT w p)

lemma cross_eq :
    cross (N ha hT) u w p = ∫ τ in (0:ℝ)..p.2.val, crossLag hT u w p τ := by
  simp only [cross,BoundedContinuousFunction.sub_apply,N_eq,nonlin]
  unfold crossLag cross
  rw [intervalIntegral.integral_sub ((lag_int hT (u+w) p).sub (lag_int hT u p)) (lag_int hT w p),
    intervalIntegral.integral_sub (lag_int hT (u+w) p) (lag_int hT u p)]

lemma cross_add (c : ℝ) :
    cross (N ha hT) (c • u + v) w =
      c • cross (N ha hT) u w + cross (N ha hT) v w := by
  apply BoundedContinuousFunction.ext
  intro p
  simp only [BoundedContinuousFunction.add_apply,BoundedContinuousFunction.smul_apply,cross_eq]
  erw [← intervalIntegral.integral_smul,
    ← intervalIntegral.integral_add ((crossLag_int hT u w p).smul c) (crossLag_int hT v w p)]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hh => ?_)
  rw [uIoc_of_le p.2.property.1] at hh
  exact crossLag_add hT u v w p hh.1 c

lemma cross_self : cross (N ha hT) u u = (2:ℝ) • N ha hT u := by
  apply BoundedContinuousFunction.ext
  intro p
  rw [cross_eq,BoundedContinuousFunction.smul_apply,N_eq,nonlin,← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hh => ?_)
  rw [uIoc_of_le p.2.property.1] at hh
  rw [crossLag_eq hT _ _ _ hh.1]
  have he (i j k : Fin 3) (z : Space) : pair hT u u p τ i j k z = 2 * term hT u p τ i j k z := by
    simp only [pair,cross,term,quad,BoundedContinuousFunction.add_apply,PiLp.add_apply]
    ring
  simp only [he,integral_const_mul,← Finset.mul_sum,mul_smul,← Finset.smul_sum,lag,smul_neg]

lemma N_bound (hc : 0 < C) (hC : SpatialBound C) :
    ∃ B > (0:ℝ), ∀ u : Path T, ‖N ha hT u‖ ≤ B * ‖u‖^2 := by
  let K := ∫ τ in Ioo 0 T, C * τ^(-(1/2:ℝ))
  have hk : 0 < max 1 K := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨max 1 K,hk,fun u => (BoundedContinuousFunction.norm_le (by positivity)).mpr ?_⟩
  intro p
  rw [N_eq]
  have h := nonlin_norm hT hc hC u p
  unfold major at h
  rw [integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

lemma cross_left (c : ℝ) :
    cross (N ha hT) (c • u) w = c • cross (N ha hT) u w := by
  have he : N ha hT 0 = 0 := sub_self _
  have hz : cross (N ha hT) 0 w = 0 := by simp [cross,he]
  simpa only [zero_add,hz,add_zero] using cross_add ha hT u 0 w c

lemma cross_right (c : ℝ) :
    cross (N ha hT) u (c • w) = c • cross (N ha hT) u w := by
  rw [cross_comm,cross_left,cross_comm]

lemma cross_bilin : IsBoundedBilinearMap ℝ (fun q : Path T × Path T => cross (N ha hT) q.1 q.2) := by
  have add (u v w : Path T) : cross (N ha hT) (u+v) w =
      cross (N ha hT) u w + cross (N ha hT) v w := by
    simpa only [one_smul] using cross_add ha hT u v w 1
  refine ⟨add,fun c u w => cross_left ha hT u w c,?_,fun c u w => cross_right ha hT u w c,?_⟩
  · intro u v w
    change cross _ u (v+w) = cross _ u v + cross _ u w
    rw [cross_comm,add,cross_comm _ v,cross_comm _ w]
  obtain ⟨C,hc,hC⟩ := positive_spatial
  obtain ⟨B,hb,hB⟩ := N_bound ha hT hc hC
  have unit (u v : Path T) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
      ‖cross (N ha hT) u v‖ ≤ 6*B := by
    refine (norm_sub_le _ _).trans ?_
    have h₁ := (hB (u+v)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (show ‖u+v‖ ≤ 2 by linarith [norm_add_le u v]) 2) hb.le)
    have h₂ := hB u
    have h₃ := hB v
    rw [hu] at h₂
    rw [hv] at h₃
    linarith [norm_sub_le (N ha hT (u+v)) (N ha hT u)]
  refine ⟨6*B,by positivity,fun u v => ?_⟩
  change ‖cross (N ha hT) u v‖ ≤ 6*B*‖u‖*‖v‖
  by_cases hu : u = 0
  · simp [hu,cross,N]
  by_cases hv : v = 0
  · simp [hv,cross,N]
  have hp := norm_pos_iff.mpr hu
  have hq := norm_pos_iff.mpr hv
  have hh := unit (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) (norm_smul_inv_norm hu) (norm_smul_inv_norm hv)
  rw [cross_left,cross_right,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (by positivity),abs_of_pos (by positivity)] at hh
  field_simp at hh
  linarith

lemma smooth_diagonal {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {b : E × E → E}
    (hb : IsBoundedBilinearMap ℝ b) (he : ∀ x, b (x,x) = (2:ℝ) • f x) :
    ContDiff ℝ ∞ f := by
  have hh : ContDiff ℝ ∞ (fun q : E => (q,q)) := contDiff_id.prodMk contDiff_id
  have h : ContDiff ℝ ∞ (fun q : E => b (q,q)) := (hb.contDiff (n := ∞)).comp hh
  have hl : f = fun x => (1/2 : ℝ) • b (x,x) := by
    funext x
    rw [he,smul_smul]
    norm_num
  rw [hl]
  exact contDiff_const.smul h

lemma N_smooth : ContDiff ℝ ∞ (N ha hT) :=
  smooth_diagonal (cross_bilin ha hT) (cross_self ha hT)

lemma N_eq_update (u : Path T) : N ha hT u = actual.P a T u - actual.P a T 0 := by
  apply BoundedContinuousFunction.ext
  intro p
  change N ha hT u p = iterate a T u p - iterate a T 0 p
  rw [N_eq,iterate_eq hT ha,iterate_eq hT ha,nonlin_zero,add_zero,add_sub_cancel_left]

lemma smooth_lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} (hs : ContDiff ℝ ∞ f) {g : Space → E} (hc : Continuous g)
    (hfg : ContDiff ℝ ∞ (fun h => g h - f (g h)))
    (hd : ∀ h, ‖fderiv ℝ f (g h)‖ < 1) : ContDiff ℝ ∞ g := by
  rw [contDiff_iff_contDiffAt]
  intro h
  let A : E ≃L[ℝ] E := ContinuousLinearEquiv.ofUnit (Units.oneSub (fderiv ℝ f (g h)) (hd h))
  let F := fun x => x - f x
  have hF : ContDiffAt ℝ ∞ F (g h) := (contDiff_id.sub hs).contDiffAt
  have hdF : HasFDerivAt F A.toContinuousLinearMap (g h) :=
    (hasFDerivAt_id (𝕜 := ℝ) (g h)).sub ((hs.differentiable (by simp)) (g h)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hI := hF.to_localInverse hdF hn
  have hI' : ∀ᶠ x in 𝓝 (g h), hF.localInverse hdF hn (F x) = x :=
    (hF.hasStrictFDerivAt' hdF hn).eventually_left_inverse
  have hfg' : ContDiffAt ℝ ∞ (F ∘ g) h := hfg.contDiffAt
  refine (hI.comp h hfg').congr_of_eventuallyEq ?_
  exact ((hc.tendsto h).eventually hI').mono (fun _ hx => hx.symm)

lemma shifted_free {u : Path T} (hf : actual.P a T u = u) (h : Space) :
    shift u h - N ha hT (shift u h) = shift (actual.P a T 0) h := by
  apply BoundedContinuousFunction.ext
  intro p
  change shift u h p - N ha hT (shift u h) p = shift (iterate a T 0) h p
  have he (q : Domain T) : u q = freePath a q + nonlin hT u q :=
    (congrArg (fun w : Path T => w q) hf.symm).trans (iterate_eq hT ha u q)
  rw [shift_apply,he,N_eq,shift_nonlin,add_sub_cancel_right,shift_apply,
    iterate_eq hT ha,nonlin_zero,add_zero]

set_option maxHeartbeats 700000 in
include ha in
theorem smooth_shift (hc : 0 < C) (hC : SpatialBound C) (hm : 0 < M) (ht : 0 < T)
    (hs : T ≤ lifespan C M) {u : Path T} (hu : ‖u‖ < 2*M) (hf : actual.P a T u = u)
    (hfree : ContDiff ℝ ∞ (shift (actual.P a T 0))) : ContDiff ℝ ∞ (shift u) := by
  obtain ⟨L,hl,hL⟩ := datum_lipschitz ha
  have hcont : Continuous (shift u) := by
    let B : NNReal := ⟨2*L, by positivity⟩
    refine LipschitzWith.continuous (K := B) (LipschitzWith.of_dist_le_mul fun x y => ?_)
    rw [dist_eq_norm,dist_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun p => ?_
    have he := path_lipschitz ha hc hC hm ht hs hu.le hf hL p.2 (p.1+y) (p.1+x)
    rw [add_sub_add_left_eq_sub] at he
    exact he
  refine smooth_lift (N_smooth ha ht.le) hcont ?_ ?_
  · simp_rw [shifted_free ha ht.le hf]
    exact hfree
  intro h
  have hz : ‖shift u h‖ < 2*M := (shift_norm _).trans_lt hu
  have hD := ((N_smooth ha ht.le).differentiable (by simp) (shift u h)).hasFDerivAt
  refine lt_of_le_of_lt (hD.le_of_lip' (by norm_num : (0:ℝ) ≤ 1/2) ?_) (by norm_num)
  filter_upwards [(continuous_norm.tendsto (shift u h)).eventually_lt_const hz] with v hv
  rw [N_eq_update,N_eq_update,sub_sub_sub_cancel_right]
  exact (contraction actual ha hc hC hm ht hs (le_of_lt hv) hz.le).trans_eq (by ring)

#print axioms cross_bilin
#print axioms N_smooth
#print axioms smooth_shift

end
end LocalSlab
