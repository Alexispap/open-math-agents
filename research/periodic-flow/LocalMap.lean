import LocalFixed
import Endpoint

/-!
# Construction of the actual mild map on bounded continuous paths

Use the positive lag τ and spatial displacement z as integration variables,
so all dominating functions are independent of the evaluation point.
The values of the Leray kernel at zero lag play no role.
-/

namespace LocalSlab

open Breakdown Breakdown.FarField NavierStokes Restart FirstRecordConclusion
open Set MeasureTheory Filter Topology Real

noncomputable section

abbrev Domain (T : ℝ) := Space × Icc (0:ℝ) T
variable {T τ : ℝ} {a : Space → Space} (hT : 0 ≤ T)

def freePath (a : Space → Space) (p : Domain T) :=
  ∫ z, heatKernel 1 z • a (p.1 - √p.2.val • z)

lemma gaussian_pos (z : Space) : 0 < heatKernel 1 z := by
  simpa only [one_pow] using Heat.heat_pos zero_lt_one z

lemma gaussian_int : Integrable (heatKernel 1) := by
  have hc : Continuous (heatKernel 1) := by unfold heatKernel; fun_prop
  refine (Breakdown.FarField.Internal.KernelL1.integrable_bound Heat.C zero_lt_one).mono'
    hc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (gaussian_pos z)]
  simpa only [one_pow, mul_one] using Heat.heat_bound zero_lt_one z

lemma free_norm {M : ℝ} (hb : ∀ x, ‖a x‖ ≤ M) (p : Domain T) :
    ‖freePath a p‖ ≤ M := by
  refine (norm_integral_le_of_norm_le (gaussian_int.mul_const M)
    (Eventually.of_forall fun z => ?_)).trans_eq ?_
  · rw [norm_smul,Real.norm_eq_abs, abs_of_pos (gaussian_pos z)]
    exact mul_le_mul_of_nonneg_left (hb _) (gaussian_pos z).le
  · rw [integral_mul_const, Heat.mass, one_mul]

lemma free_continuous (ha : InitialVelocityConditionPeriodic a) :
    Continuous (freePath (T := T) a) := by
  obtain ⟨M,_,hb⟩ := bounded_datum ha
  have hc := ha.smooth.continuous
  rw [continuous_iff_continuousAt]
  intro p
  let g := fun (q : Domain T) (z : Space) => heatKernel 1 z • a (q.1 - √q.2.val • z)
  refine tendsto_integral_filter_of_dominated_convergence (F := g) (f := g p)
    (fun z => heatKernel 1 z * M) ?_ ?_ (gaussian_int.mul_const M) ?_
  · refine Eventually.of_forall fun q => Continuous.aestronglyMeasurable ?_
    unfold g heatKernel
    fun_prop
  · refine Eventually.of_forall fun q => Eventually.of_forall fun z => ?_
    rw [show g q z = _ from rfl, norm_smul,Real.norm_eq_abs,abs_of_pos (gaussian_pos _)]
    exact mul_le_mul_of_nonneg_left (hb _) (gaussian_pos z).le
  · refine Eventually.of_forall fun z => Continuous.tendsto ?_ _
    unfold g
    fun_prop

def quad (hT : 0 ≤ T) (u : Path T) (p : Domain T) (τ : ℝ) (z : Space) (j k : Fin 3) :=
  let v := u (p.1-z, projIcc 0 T hT (p.2.val-τ))
  v j * v k

lemma coord (u : Path T) (j : Fin 3) : Continuous (fun p => u p j) :=
  (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j).comp u.continuous

lemma quad_norm (u : Path T) (p : Domain T) (τ : ℝ) (z : Space) (j k : Fin 3) :
    ‖quad hT u p τ z j k‖ ≤ ‖u‖^2 := by
  have h (q : Domain T) (i : Fin 3) := (PiLp.norm_apply_le (u q) i).trans (u.norm_coe_le_norm q)
  unfold quad
  rw [norm_mul, sq]
  exact mul_le_mul (h _ j) (h _ k) (norm_nonneg _) (norm_nonneg _)

lemma quad_joint (u : Path T) (p : Domain T) (j k : Fin 3) :
    Continuous (fun v : ℝ × Space => quad hT u p v.1 v.2 j k) := by
  have hc : Continuous (fun v : ℝ × Space => (p.1-v.2, projIcc 0 T hT (p.2.val-v.1))) :=
    (continuous_const.sub continuous_snd).prodMk
      (continuous_projIcc.comp (continuous_const.sub continuous_fst))
  exact ((coord u j).comp hc).mul ((coord u k).comp hc)

lemma quad_param (u : Path T) (τ : ℝ) (z : Space) (j k : Fin 3) :
    Continuous (fun p : Domain T => quad hT u p τ z j k) := by
  have hc : Continuous (fun p : Domain T => (p.1-z, projIcc 0 T hT (p.2.val-τ))) :=
    (continuous_fst.sub continuous_const).prodMk
      (continuous_projIcc.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_const))
  exact ((coord u j).comp hc).mul ((coord u k).comp hc)

lemma l1 (hτ : 0 < τ) (i j k : Fin 3) : Integrable (lerayKernel i j k τ) := by
  obtain ⟨_,h⟩ := kernelL1Bound_of_bound (lerayKernelBound_of_heatKernelBounds heatKernelBounds_holds)
    Breakdown.FarField.Internal.lerayKernel_measurable_all
  exact (h i j k τ hτ).1

def term (hT : 0 ≤ T) (u : Path T) (p : Domain T) (τ : ℝ) (i j k : Fin 3) (z : Space) :=
  lerayKernel i j k τ z * quad hT u p τ z j k

lemma term_meas (u : Path T) (p : Domain T) (i j k : Fin 3) :
    Measurable (fun v : ℝ × Space => term hT u p v.1 i j k v.2) :=
  (Breakdown.FarField.Internal.lerayKernel_measurable_all i j k).mul (quad_joint hT u p j k).measurable

lemma term_int (u : Path T) (p : Domain T) (hτ : 0 < τ) (i j k : Fin 3) :
    Integrable (term hT u p τ i j k) := by
  have hc := (quad_joint hT u p j k).comp (continuous_const (y := τ) |>.prodMk continuous_id)
  exact (l1 hτ i j k).mul_bdd hc.aestronglyMeasurable
    (Eventually.of_forall fun z => quad_norm hT u p τ z j k)

lemma term_cont (u : Path T) (hτ : 0 < τ) (i j k : Fin 3) :
    Continuous (fun p => ∫ z, term hT u p τ i j k z) := by
  rw [continuous_iff_continuousAt]
  intro p
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun q => term hT u q τ i j k) (f := term hT u p τ i j k)
    _ (Eventually.of_forall fun q => (term_int hT u q hτ i j k).aestronglyMeasurable)
    ?_ ((l1 hτ i j k).norm.mul_const (‖u‖^2)) ?_
  · refine Eventually.of_forall fun q => Eventually.of_forall fun z => ?_
    unfold term
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (quad_norm hT u q τ z j k) (norm_nonneg _)
  · exact Eventually.of_forall fun z =>
      (continuous_const.mul (quad_param hT u τ z j k)).tendsto _

def lag (hT : 0 ≤ T) (u : Path T) (p : Domain T) (τ : ℝ) :=
  -(∑ i : Fin 3, (∑ j : Fin 3, ∑ k : Fin 3, ∫ z, term hT u p τ i j k z) • unitVector i)

lemma lag_meas (u : Path T) (p : Domain T) : Measurable (lag hT u p) := by
  apply Measurable.neg
  refine Finset.measurable_sum _ fun i _ => Measurable.smul ?_ measurable_const
  refine Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun k _ => ?_
  exact (StronglyMeasurable.integral_prod_right
    (f := fun τ z => term hT u p τ i j k z) (term_meas hT u p i j k).stronglyMeasurable).measurable

lemma lag_cont (u : Path T) (hτ : 0 < τ) : Continuous (fun p => lag hT u p τ) := by
  apply Continuous.neg
  refine continuous_finset_sum _ fun i _ => Continuous.smul ?_ continuous_const
  refine continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ => ?_
  exact term_cont hT u hτ i j k

lemma identify (m : Fin 3 → Fin 3 → Fin 3 → Space → ℝ)
    (F : Space → Fin 3 → Fin 3 → ℝ) (x : Space)
    (hi : ∀ i j k, Integrable (m i j k))
    (he : ∀ i j k z, m i j k z = lerayKernel i j k τ z * F (x-z) j k) :
    -(∑ i, (∑ j, ∑ k, ∫ z, m i j k z) • unitVector i) = signedKernel τ F x := by
  unfold signedKernel kernelConv
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [← integral_sub_left_eq_self (fun z => ∑ j, ∑ k, lerayKernel i j k τ (x-z) * F z j k)
    volume x]
  simp only [sub_sub_cancel, ← he]
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun k _ => hi i j k)]
  exact Finset.sum_congr rfl fun j _ => (integral_finset_sum _ fun k _ => hi i j k).symm

lemma lag_norm {C : ℝ} (hC : SpatialBound C) (u : Path T) (p : Domain T) (hτ : 0 < τ) :
    ‖lag hT u p τ‖ ≤ C * τ^(-(1/2:ℝ)) * ‖u‖^2 := by
  let F := fun z => quad hT u p τ (p.1-z)
  have he : lag hT u p τ = signedKernel τ F p.1 := by
    refine identify _ _ _ (term_int hT u p hτ) ?_
    intro i j k z
    simp only [term,F,sub_sub_cancel]
  have hc : Continuous F := continuous_pi fun j => continuous_pi fun k =>
    (quad_joint hT u p j k).comp (continuous_const.prodMk (continuous_const.sub continuous_id))
  rw [he]
  refine hC _ hτ _ hc.measurable _ (fun z => ?_) _
  exact (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun j =>
    (pi_norm_le_iff_of_nonneg (sq_nonneg _)).mpr fun k => quad_norm hT u p τ _ j k

lemma lag_sub (u w : Path T) (p : Domain T) (hτ : τ ∈ Ioc 0 p.2.val) :
    lag hT u p τ - lag hT w p τ = diffFlux u w p.1 p.2 (p.2.val-τ) := by
  let m := fun i j k z => term hT u p τ i j k z - term hT w p τ i j k z
  have hi (i j k : Fin 3) : Integrable (m i j k) :=
    (term_int hT u p hτ.1 i j k).sub (term_int hT w p hτ.1 i j k)
  have hs : p.2.val-τ ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr hτ.2, (sub_le_self _ hτ.1.le).trans p.2.property.2⟩
  unfold diffFlux
  rw [sub_sub_cancel, ← identify m _ _ hi]
  · have hh (i j k : Fin 3) : (∫ z, m i j k z) =
        (∫ z, term hT u p τ i j k z) - (∫ z, term hT w p τ i j k z) :=
      integral_sub (term_int hT u p hτ.1 i j k) (term_int hT w p hτ.1 i j k)
    simp only [hh, Finset.sum_sub_distrib, sub_smul, lag]
    abel
  · intro i j k z
    simp only [m,term,quad,diffTensor,val,projIcc_of_mem hT hs,dif_pos hs,mul_sub]

def cut (hT : 0 ≤ T) (u : Path T) (p : Domain T) :=
  (Ioo 0 p.2.val).indicator (lag hT u p)

def major (C : ℝ) (u : Path T) (τ : ℝ) := C * τ^(-(1/2:ℝ)) * ‖u‖^2

include hT in
lemma major_int (C : ℝ) (u : Path T) :
    IntegrableOn (major C u) (Ioo 0 T) := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hT).mp
  exact ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : -(1:ℝ)< -(1/2:ℝ))).const_mul
    C).mul_const _

lemma cut_meas (u : Path T) (p : Domain T) : Measurable (cut hT u p) :=
  (lag_meas hT u p).indicator measurableSet_Ioo

lemma cut_norm {C : ℝ} (hc : 0 < C) (hC : SpatialBound C) (u : Path T) (p : Domain T)
    (hτ : τ ∈ Ioo 0 T) : ‖cut hT u p τ‖ ≤ major C u τ := by
  by_cases hh : τ ∈ Ioo 0 p.2.val
  · rw [cut,indicator_of_mem hh]
    exact lag_norm hT hC u p hτ.1
  · rw [cut,indicator_of_notMem hh,norm_zero,major]
    have := hτ.1
    positivity

lemma lag_int (u : Path T) (p : Domain T) :
    IntervalIntegrable (lag hT u p) volume 0 p.2.val := by
  obtain ⟨C,_,hC⟩ := positive_spatial
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le p.2.property.1]
  refine Integrable.mono' ((major_int hT C u).mono_set (Ioo_subset_Ioo_right p.2.property.2))
    (lag_meas hT u p).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioo ?_)
  exact fun _ hh => lag_norm hT hC u p hh.1

def nonlin (hT : 0 ≤ T) (u : Path T) (p : Domain T) :=
  ∫ τ in (0:ℝ)..p.2.val, lag hT u p τ

lemma nonlin_eq (u : Path T) (p : Domain T) :
    nonlin hT u p = ∫ τ in Ioo 0 T, cut hT u p τ := by
  rw [nonlin,intervalIntegral.integral_of_le p.2.property.1,integral_Ioc_eq_integral_Ioo,cut,
    setIntegral_indicator measurableSet_Ioo,inter_eq_self_of_subset_right (Ioo_subset_Ioo_right p.2.property.2)]

lemma nonlin_norm {C : ℝ} (hc : 0 < C) (hC : SpatialBound C) (u : Path T) (p : Domain T) :
    ‖nonlin hT u p‖ ≤ ∫ τ in Ioo 0 T, major C u τ := by
  rw [nonlin_eq]
  exact norm_integral_le_of_norm_le (major_int hT C u)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ h => cut_norm hT hc hC u p h)

lemma cut_limit (u : Path T) (p : Domain T) (hτ : 0 < τ) (hne : τ ≠ p.2.val) :
    Tendsto (fun q => cut hT u q τ) (𝓝 p) (𝓝 (cut hT u p τ)) := by
  have ht : Tendsto (fun q : Domain T => q.2.val) (𝓝 p) (𝓝 p.2.val) :=
    (continuous_subtype_val.comp continuous_snd).tendsto _
  rcases hne.lt_or_gt with h | h
  · rw [cut,indicator_of_mem (show τ ∈ Ioo 0 p.2.val from ⟨hτ,h⟩)]
    refine ((lag_cont hT u hτ).tendsto p).congr' ?_
    filter_upwards [ht.eventually_const_lt h] with q hq
    exact (indicator_of_mem (show τ ∈ Ioo 0 q.2.val from ⟨hτ,hq⟩) _).symm
  · rw [cut,indicator_of_notMem (show τ ∉ Ioo 0 p.2.val from fun he => h.not_gt he.2)]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually_lt_const h] with q hq
    exact (indicator_of_notMem (show τ ∉ Ioo 0 q.2.val from fun he => hq.not_gt he.2) _).symm

lemma nonlin_continuous (u : Path T) : Continuous (nonlin hT u) := by
  have he := funext (nonlin_eq hT u)
  rw [he,continuous_iff_continuousAt]
  intro p
  obtain ⟨C,hc,hC⟩ := positive_spatial
  refine tendsto_integral_filter_of_dominated_convergence (F := cut hT u) (f := cut hT u p)
    (major C u) (Eventually.of_forall fun q => (cut_meas hT u q).aestronglyMeasurable)
    (Eventually.of_forall fun q => ae_restrict_of_forall_mem measurableSet_Ioo
      fun _ hh => cut_norm hT hc hC u q hh) (major_int hT C u) ?_
  have hne : ∀ᵐ τ : ℝ ∂volume, τ ≠ p.2.val := by simp [ae_iff]
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hne] with τ hτ hh
  exact cut_limit hT u p hτ.1 hh

lemma nonlin_zero (p : Domain T) : nonlin hT 0 p = 0 := by
  simp [nonlin,lag,term,quad]

theorem nonlin_sub (u w : Path T) (p : Domain T) :
    IntervalIntegrable (diffFlux u w p.1 p.2) volume 0 p.2.val ∧
    nonlin hT u p - nonlin hT w p = ∫ s in (0:ℝ)..p.2.val, diffFlux u w p.1 p.2 s := by
  let f := diffFlux u w p.1 p.2
  have he : EqOn (fun τ => lag hT u p τ - lag hT w p τ)
      (fun τ => f (p.2.val-τ)) (uIoc 0 p.2.val) := by
    rw [uIoc_of_le p.2.property.1]
    exact fun _ hh => lag_sub hT u w p hh
  have hu := lag_int hT u p
  have hw := lag_int hT w p
  constructor
  · have hi := ((IntervalIntegrable.congr he (hu.sub hw)).comp_sub_left p.2.val).symm
    simpa only [sub_self,sub_zero,sub_sub_cancel] using hi
  · rw [nonlin,nonlin,← intervalIntegral.integral_sub hu hw,
      intervalIntegral.integral_congr_ae (Eventually.of_forall fun _ h => he h),
      intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

def update (ha : InitialVelocityConditionPeriodic a) (hT : 0 ≤ T) (u : Path T) : Path T := by
  let f : C(Domain T,Space) := ⟨_,(free_continuous ha).add (nonlin_continuous hT u)⟩
  have hb : ∃ K : ℝ, ∀ x y, dist (f x) (f y) ≤ K := by
    obtain ⟨C,hc,hC⟩ := positive_spatial
    obtain ⟨M,_,hm⟩ := bounded_datum ha
    let B := M + ∫ τ in Ioo 0 T, major C u τ
    have hh (p : Domain T) : ‖f p‖ ≤ B :=
      (norm_add_le _ _).trans (add_le_add (free_norm hm p) (nonlin_norm hT hc hC u p))
    refine ⟨2*B,fun x y => ?_⟩
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hh x,hh y])
  exact BoundedContinuousFunction.mkOfBound f hb.choose hb.choose_spec

open Classical in
def iterate (a : Space → Space) (T : ℝ) (u : Path T) : Path T :=
  if ha : InitialVelocityConditionPeriodic a then
    if hT : 0 ≤ T then update ha hT u else 0
  else 0

lemma iterate_eq (ha : InitialVelocityConditionPeriodic a) (u : Path T) (p : Domain T) :
    iterate a T u p = freePath a p + nonlin hT u p := by
  rw [iterate,dif_pos ha,dif_pos hT]
  rfl

def actual : Iteration where
  P := iterate
  free := by
    intro a ha T ht M hm hM
    apply (BoundedContinuousFunction.norm_le (show 0 ≤ M by linarith)).mpr
    intro p
    rw [iterate_eq ht.le ha, nonlin_zero, add_zero]
    exact free_norm hM _
  diff := by
    intro a ha T ht u w x t
    rw [iterate_eq ht.le ha, iterate_eq ht.le ha, add_sub_add_left_eq_sub]
    exact nonlin_sub ht.le u w (x,t)

theorem on_zero (ha : InitialVelocityConditionPeriodic a) (u : Path T)
    (x : Space) (t : Icc (0:ℝ) T) (ht : t.val = 0) : actual.P a T u (x,t) = a x := by
  change iterate a T u (x,t) = _
  rw [iterate_eq (t.2.1.trans t.2.2) ha]
  simp only [nonlin,freePath,ht,Real.sqrt_zero,zero_smul,sub_zero,integral_smul_const,
    Heat.mass,one_smul,intervalIntegral.integral_same,add_zero]

lemma diff_zero (u : Path T) (x : Space) (t s : ℝ) :
    diffFlux u 0 x t s = signedKernel (t-s) (fun z i j => val u s z i * val u s z j) x := by
  have he (z : Space) : val (0 : Path T) s z = 0 := by simp [val]
  unfold diffFlux
  congr 1
  funext z i j
  simp [diffTensor, he]

theorem on_pos (ha : InitialVelocityConditionPeriodic a) (u : Path T)
    (x : Space) (t : Icc (0:ℝ) T) (ht : 0 < t.val) :
    actual.P a T u (x,t) = Mild.heat t.val a x +
      ∫ s in (0:ℝ)..t.val, signedKernel (t.val-s) (fun z i j => val u s z i * val u s z j) x := by
  have hh := Heat.free_rescaled (Real.sqrt_pos.mpr ht) a x
  rw [Real.sq_sqrt ht.le] at hh
  have hn := (nonlin_sub (t.2.1.trans t.2.2) u 0 (x,t)).2
  simp only [nonlin_zero, sub_zero, diff_zero] at hn
  change iterate a T u (x,t) = _
  rw [iterate_eq (t.2.1.trans t.2.2) ha, hn, hh]
  rfl

theorem integral_exists (u : Path T) (x : Space) (t : Icc (0:ℝ) T) :
    IntervalIntegrable (fun s => signedKernel (t.val-s)
      (fun z i j => val u s z i * val u s z j) x) volume 0 t.val := by
  have hn := (nonlin_sub (t.2.1.trans t.2.2) u 0 (x,t)).1
  simpa only [show diffFlux u 0 x t.val = _ from funext (diff_zero u x t.val)] using hn

theorem mild_exists :
    ∃ δ > (0:ℝ), ∀ (a : Space → Space), InitialVelocityConditionPeriodic a →
    ∀ M : ℝ, 1 ≤ M → (∀ x, ‖a x‖ ≤ M) → ∀ T ∈ Ioc (0:ℝ) (δ/M^2),
      ∃ u : Path T, ‖u‖ ≤ 2*M ∧ actual.P a T u = u := by
  obtain ⟨C,hc,hC⟩ := positive_spatial
  refine ⟨(1/(16*C))^2, by positivity, ?_⟩
  intro a ha M hm hM T ht
  exact fixed actual ha hc hC hm hM ht.1 (ht.2.trans_eq (by unfold lifespan; rw [← div_pow,div_div]))

theorem of_actual (hreg : Regularizes actual) (hrep : Represents actual) : LocalTheory :=
  localTheory (short actual hreg) (unique actual hrep)

#print axioms actual
#print axioms on_zero
#print axioms on_pos
#print axioms integral_exists
#print axioms mild_exists
#print axioms of_actual

end
end LocalSlab
