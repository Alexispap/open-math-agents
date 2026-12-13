import MildDerivative
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Spatial integration by parts on a time slice
-/

namespace Mild
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open InnerProductSpace NavierStokes FirstRecordConclusion
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
open scoped Laplacian ContDiff RealInnerProductSpace
noncomputable section

def PressurePair (f : Slab.Solution) : Prop :=
  ∀ {s τ : ℝ}, s ∈ Ioo 0 f.T → 0 < τ → ∀ y : Space,
    (∫ z, heatKernel τ (y-z) • gradient (f.p · s) z) =
      ∑ i : Fin 3, (∫ z, ∑ j : Fin 3, ∑ k : Fin 3,
        (∫ ρ in Ioi τ, heatKernelThird i j k ρ (y-z)) *
          Slab.stress f s z j k) • unitVector i

structure SP (u : Space → Space) : Prop where
  smooth : ContDiff ℝ ∞ u
  per : IsOnePeriodic u

def D (i : Fin 3) (u : Space → Space) (z : Space) := fderiv ℝ u z (unitVector i)

def U (i : Fin 3) (u : Space → Space) (z : Space) := u z i • u z

variable {u : Space → Space}

lemma SP.diff (hu : SP u) : Differentiable ℝ u :=
  hu.smooth.differentiable (by simp)

lemma SP.partial (hu : SP u) (i : Fin 3) : SP (D i u) := by
  refine ⟨(hu.smooth.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
  intro z j
  let c := EuclideanSpace.single j (1:ℝ)
  have he : (fun x => u (x+c)) = u := funext (fun x => hu.per x j)
  have hd := (hu.diff (z+c)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const c)
  change HasFDerivAt (fun x => u (x+c)) _ z at hd
  rw [he] at hd
  exact congrArg (fun l : Space →L[ℝ] Space => l (unitVector i)) hd.fderiv.symm

lemma SP.tensor (hu : SP u) (i : Fin 3) : SP (U i u) := by
  refine ⟨(((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp hu.smooth).smul hu.smooth, ?_⟩
  intro z j
  simp only [U, hu.per z j]

lemma SP.bounded (hu : SP u) : MemLp u ⊤ (volume : Measure Space) := by
  obtain ⟨B,hB⟩ := compact_cell.exists_bound_of_continuousOn hu.smooth.continuous.continuousOn
  refine memLp_top_of_bound hu.smooth.continuous.aestronglyMeasurable B
    (Eventually.of_forall fun z => ?_)
  obtain ⟨x,hx,he⟩ := cell_rep hu.per z
  exact he ▸ hB x hx

lemma SP.smul {g : Space → ℝ} (hu : SP u) (hg : Integrable g) :
    Integrable (fun z => g z • u z) := hg.smul_of_top_left hu.bounded

def K (a : ℝ) (y z : Space) := heatKernel a (y-z)

def K₁ (a : ℝ) (y : Space) (i : Fin 3) (z : Space) :=
  (y-z) i / (2*a) * K a y z

def K₂ (a : ℝ) (y : Space) (i : Fin 3) (z : Space) :=
  ((y-z) i ^ 2 / (4*a^2) - 1/(2*a)) * K a y z

variable {a : ℝ} (y : Space) (i : Fin 3)

lemma Kdiff : Differentiable ℝ (K a y) := by
  unfold K heatKernel
  simp_rw [← real_inner_self_eq_norm_sq]
  change Differentiable ℝ (fun z => _ * exp (-((innerSL ℝ (y-z)) (y-z)) / (4*a)))
  have hd : Differentiable ℝ (fun z : Space => y-z) := (differentiable_const _).sub differentiable_id
  have hn := (((innerSL ℝ (E := Space)).differentiable.comp hd).clm_apply hd)
  simp_rw [div_eq_mul_inv]
  exact ((hn.neg.mul_const ((4*a)⁻¹)).exp).const_mul _

lemma K₁diff : Differentiable ℝ (K₁ a y i) := by
  unfold K₁
  simp_rw [div_eq_mul_inv]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp
    (differentiable_const y |>.sub (differentiable_id (𝕜 := ℝ)))).mul_const ((2*a)⁻¹)).mul (Kdiff (a := a) y)

lemma dK (z : Space) : fderiv ℝ (K a y) z (unitVector i) = K₁ a y i z := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) z).const_sub y
  have hn := (((innerSL ℝ).hasFDerivAt.comp z hd).clm_apply hd)
  have hh := ((hn.neg.mul_const ((4*a)⁻¹)).exp).const_mul ((4 * π * a) ^ (-(3/2:ℝ)))
  have he : K a y = (fun z => (4*π*a)^(-(3/2:ℝ)) *
      exp (-((innerSL ℝ (y-z)) (y-z)) * (4*a)⁻¹)) := by
    funext w
    simp only [K,heatKernel,innerSL_apply_apply, real_inner_self_eq_norm_sq, div_eq_mul_inv]
  rw [he]
  erw [hh.fderiv]
  simp only [Function.comp_apply, id_eq, Pi.neg_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
  change (4*π*a)^(-(3/2:ℝ)) * (exp (-⟪y-z,y-z⟫ * (4*a)⁻¹) *
    ((4*a)⁻¹ * -(⟪y-z, -unitVector i⟫ + ⟪-unitVector i,y-z⟫))) = _
  rw [real_inner_self_eq_norm_sq, inner_neg_left, inner_neg_right]
  simp only [K₁,K,heatKernel,unitVector,EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, div_eq_mul_inv, starRingEnd_apply, star_trivial]
  ring

lemma dK₁ (z : Space) : fderiv ℝ (K₁ a y i) z (unitVector i) = K₂ a y i z := by
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub y)
  have hh := (hd.mul_const ((2*a)⁻¹)).mul ((Kdiff (a := a) y z).hasFDerivAt)
  have he : K₁ a y i = (fun z => (y-z) i * (2*a)⁻¹ * K a y z) := by
    funext w
    simp [K₁, div_eq_mul_inv]
  rw [he]
  erw [hh.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, dK]
  simp [K₂,K₁,unitVector,EuclideanSpace.single_apply,div_eq_mul_inv]
  ring

lemma Kint (ha : 0 < a) : Integrable (K a y) := by
  have hr := sqrt_pos.2 ha
  have h := (Breakdown.FarField.Internal.KernelL1.integrable_bound Heat.C hr).comp_sub_left y
  refine (h.mul_const (√a)).mono' (Kdiff y).continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [K, Real.norm_eq_abs, ← sq_sqrt ha.le, abs_of_pos (Heat.heat_pos hr _)]
  simpa only [Real.sqrt_sq hr.le] using Heat.heat_bound hr (y-z)

lemma K₁int (ha : 0 < a) : Integrable (K₁ a y i) := by
  obtain ⟨C,hC⟩ := heatKernelBounds_holds
  have h := (Breakdown.FarField.Internal.KernelL1.integrable_bound C (sqrt_pos.2 ha)).comp_sub_left y
  refine h.mono' (K₁diff y i).continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (hC a ha (y-z)).2.1 i

lemma K₂int (ha : 0 < a) : Integrable (K₂ a y i) := by
  have hr := sqrt_pos.2 ha
  have h := (Breakdown.FarField.Internal.KernelL1.integrable_bound Heat.C hr).comp_sub_left y
  have hc : Continuous (K₂ a y i) := by unfold K₂ K heatKernel; fun_prop
  refine (h.mul_const (2/√a)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  let r := √a
  let x := y-z
  have hp := Heat.heat_pos hr x
  have hm := Heat.maj_nonneg hr x
  have hs : heatKernel (r^2) x * (x i)^2 ≤ Heat.maj r x * r^3 :=
    (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
      rw [abs_of_pos (by positivity : 0 < ‖x‖+r), ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i).trans (le_add_of_nonneg_right hr.le))) hp.le).trans
        (kernel_weight hr x)
  change ‖((x i)^2 / (4*a^2) - 1/(2*a)) * heatKernel a x‖ ≤ Heat.maj r x * (2/r)
  have he : a = r^2 := (sq_sqrt ha.le).symm
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hp.le).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (x i)^2/(4*(r^2)^2)),
      abs_of_nonneg (by positivity : 0 ≤ 1/(2*r^2))]
  change 0 < r at hr
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (Heat.heat_bound hr x) (sq_nonneg r),
    mul_nonneg hm (pow_pos hr 3).le]

lemma ibp (hu : SP u) (ha : 0 < a) :
    (∫ z, K a y z • D i u z) = -(∫ z, K₁ a y i z • u z) := by
  simp_rw [← dK]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (by simp_rw [dK]; exact hu.smul (K₁int y i ha))
    ((hu.partial i).smul (Kint y ha)) (hu.smul (Kint y ha)) (Kdiff y) hu.diff

lemma ibp₂ (hu : SP u) (ha : 0 < a) :
    (∫ z, K a y z • D i (D i u) z) = (∫ z, K₂ a y i z • u z) := by
  rw [ibp y i (hu.partial i) ha, neg_eq_iff_eq_neg]
  simp_rw [← dK₁]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (by simp_rw [dK₁]; exact hu.smul (K₂int y i ha))
    ((hu.partial i).smul (K₁int y i ha)) (hu.smul (K₁int y i ha)) (K₁diff y i) hu.diff

lemma sum₂ (z : Space) (hu : SP u) : Δ u z = ∑ j : Fin 3, D j (D j u) z := by
  rw [← FirstRecordBridge.laplace_eq, sumSecondPartialsAt]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_succ_apply_right (n := 1),iteratedFDeriv_one_apply]
  have hd : Differentiable ℝ (fderiv ℝ u) :=
    (hu.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have he := (hd z).hasFDerivAt.clm_apply (hasFDerivAt_const (unitVector j) z)
  unfold D
  erw [he.fderiv]
  simp [Fin.init]

lemma vec_eq (v : Space) : ∑ j : Fin 3, v j • unitVector j = v := by
  have he := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  simpa only [unitVector,EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using he

lemma sumU (z : Space) (hu : SP u) (hdiv : divergenceAt u z = 0) :
    fderiv ℝ u z (u z) = ∑ j : Fin 3, D j (U j u) z := by
  have hp (j : Fin 3) : D j (U j u) z =
      u z j • D j u z + (D j u z) j • u z := by
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z
      ((hu.diff z).hasFDerivAt)
    unfold D U
    erw [(hc.smul (hu.diff z).hasFDerivAt).fderiv]
    rfl
  simp_rw [hp]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, show (∑ j, (D j u z) j) = 0 from hdiv,
    zero_smul, add_zero]
  have h := congrArg (fderiv ℝ u z) (vec_eq (u z))
  rw [map_sum] at h
  simp_rw [map_smul] at h
  exact h.symm

lemma sumK₂ (z : Space) : H a (y-z) = -(∑ j : Fin 3, K₂ a y j z) := by
  unfold H K₂ K
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div]
  have he : ‖y-z‖^2 = ∑ i, (y-z) i ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
  rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

lemma sp_v (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ico 0 f.T) : SP (f.v · s) :=
  ⟨contDiffOn_univ.mp (f.eqn.2.2.2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ hz => ⟨hz,hs⟩)),f.eqn.2.2.2.2.2.1 s hs⟩

lemma sp_p (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ico 0 f.T) : SP (gradient (f.p · s)) := by
  let p := (f.p · s)
  have hc : ContDiff ℝ ∞ p := contDiffOn_univ.mp
    (f.eqn.2.2.2.2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun z hz => ⟨hz,hs⟩))
  have hp : IsOnePeriodic p := f.eqn.2.2.2.2.2.2 s hs
  have he : gradient p = fun z => ∑ j : Fin 3,
      (fderiv ℝ p z (unitVector j)) • unitVector j :=
    funext fun z => (FirstRecordBridge.gradient_eq p z (hc.differentiable (by simp) z)).symm
  change SP (gradient p)
  rw [he]
  refine ⟨ContDiff.sum fun j _ =>
    ((hc.fderiv_right (by simp)).clm_apply contDiff_const).smul contDiff_const, ?_⟩
  intro z j
  let c := EuclideanSpace.single j (1:ℝ)
  have he : (fun x => p (x+c)) = p := funext (fun x => hp x j)
  have hd := (hc.differentiable (by simp) (z+c)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).add_const c)
  change HasFDerivAt (fun x => p (x+c)) _ z at hd
  rw [he] at hd
  have hh : fderiv ℝ p (z+c) = fderiv ℝ p z := hd.fderiv.symm
  simp_rw [show EuclideanSpace.single j (1:ℝ) = c from rfl,hh]

def adv (a : ℝ) (y : Space) (u : Space → Space) (z : Space) :=
  ∑ j : Fin 3, K₁ a y j z • U j u z

lemma adv_int (ha : 0 < a) (hu : SP u) : Integrable (adv a y u) :=
  integrable_finset_sum _ fun j _ => (hu.tensor j).smul (K₁int y j ha)

lemma direct (f : Slab.Solution) {s : ℝ} (ha : 0 < a) (hs : s ∈ Ico 0 f.T) :
    (∫ z, heatKernel a (y-z) • rhs f z s + H a (y-z) • f.v z s) =
      (∫ z, adv a y (f.v · s) z) - (∫ z, heatKernel a (y-z) • gradient (f.p · s) z) := by
  let v := (f.v · s)
  have hu : SP v := sp_v f hs
  let A (j : Fin 3) (z : Space) := K a y z • D j (D j v) z
  let B (j : Fin 3) (z : Space) := K₂ a y j z • v z
  let C (j : Fin 3) (z : Space) := K a y z • D j (U j v) z
  let P (z : Space) := K a y z • gradient (f.p · s) z
  have ha' (j) (_ : j ∈ Finset.univ) : Integrable (A j) :=
    ((hu.partial j).partial j).smul (Kint y ha)
  have hb' (j) (_ : j ∈ Finset.univ) : Integrable (B j) := hu.smul (K₂int y j ha)
  have hc' (j) (_ : j ∈ Finset.univ) : Integrable (C j) :=
    ((hu.tensor j).partial j).smul (Kint y ha)
  have hp' : Integrable P := (sp_p f hs).smul (Kint y ha)
  have he (z) : heatKernel a (y-z) • rhs f z s + H a (y-z) • f.v z s =
      ((∑ j, A j z) - (∑ j, B j z)) - (∑ j, C j z) - P z := by
    have hd : divergenceAt v z = 0 := (FirstRecordBridge.divergence_eq v z).trans (f.eqn.2.1 z s hs)
    change K a y z • (Δ v z - gradient (f.p · s) z - fderiv ℝ v z (v z)) +
      H a (y-z) • v z = _
    rw [sum₂ z hu, sumU z hu hd, sumK₂, neg_smul]
    simp only [A,B,C,P,smul_sub,Finset.smul_sum,Finset.sum_smul]
    abel
  simp_rw [he]
  have hi := (integrable_finset_sum _ ha').sub (integrable_finset_sum _ hb')
  have hj := integrable_finset_sum _ hc'
  erw [integral_sub (hi.sub hj) hp', integral_sub hi hj,
    integral_sub (integrable_finset_sum _ ha') (integrable_finset_sum _ hb'),
    integral_finset_sum _ ha', integral_finset_sum _ hb', integral_finset_sum _ hc']
  unfold adv A B C P
  rw [integral_finset_sum _ (fun j _ => (hu.tensor j).smul (K₁int y j ha))]
  simp_rw [fun j => ibp₂ y j hu ha, fun j => ibp y j (hu.tensor j) ha]
  rw [Finset.sum_neg_distrib, sub_self, zero_sub,neg_neg]
  rfl

lemma split (f : Slab.Solution) {s : ℝ} (ha : 0 < a) (hs : s ∈ Ico 0 f.T) :
    (∑ i : Fin 3, (∫ z, ∑ j : Fin 3, ∑ k : Fin 3,
        (∫ ρ in Ioi a, heatKernelThird i j k ρ (y-z)) *
          Slab.stress f s z j k) • unitVector i) =
    kernelConv a (Slab.stress f s) y + (∫ z, adv a y (f.v · s) z) := by
  let v := (f.v · s)
  have hu : SP v := sp_v f hs
  let L (i : Fin 3) := EuclideanSpace.proj (𝕜 := ℝ) i
  let W (i : Fin 3) (z : Space) :=
    ∑ j : Fin 3, ∑ k : Fin 3, lerayKernel i j k a (y-z) * Slab.stress f s z j k
  obtain ⟨_,hk⟩ := kernelL1Bound_of_bound (lerayKernelBound_of_heatKernelBounds heatKernelBounds_holds)
    Breakdown.FarField.Internal.lerayKernel_measurable_all
  have hw (i) : Integrable (W i) := by
    refine integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ => ?_
    have hi := (hu.tensor j).smul ((hk i j k a ha).1.comp_sub_left y)
    exact (L k).integrable_comp hi
  have he (i : Fin 3) (z : Space) :
      (∑ j : Fin 3, ∑ k : Fin 3, (∫ ρ in Ioi a, heatKernelThird i j k ρ (y-z)) *
          Slab.stress f s z j k) = W i z + L i (adv a y v z) := by
    unfold W lerayKernel adv
    simp_rw [add_mul, Finset.sum_add_distrib, map_sum, map_smul]
    have h (j : Fin 3) : (∑ k : Fin 3,
          (if i = j then -((y-z) k / (2*a)) * heatKernel a (y-z) else 0) *
          Slab.stress f s z j k) =
        if i = j then -(∑ k : Fin 3, K₁ a y k z • L i (U k v z)) else 0 := by
      by_cases h : i = j
      · subst j
        rw [if_pos rfl, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        change (if i = i then _ else _) * (v z i * v z k) =
          -(K₁ a y k z * (v z k * v z i))
        rw [if_pos rfl]
        unfold K₁ K
        ring
      · simp [h]
    simp_rw [h]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    abel
  simp_rw [he,fun i => integral_add (hw i) ((L i).integrable_comp (adv_int y ha hu)),
    fun i => (L i).integral_comp_comm (adv_int y ha hu), add_smul]
  rw [Finset.sum_add_distrib]
  exact congrArg (fun w => kernelConv a (Slab.stress f s) y + w)
    (vec_eq (∫ z, adv a y v z))

theorem projected (f : Slab.Solution) (hp : PressurePair f) : ProjectedSlice f := by
  intro t ht y s hs
  have ha := sub_pos.mpr hs.2
  have hi : s ∈ Ioo 0 f.T := ⟨hs.1, hs.2.trans ht.2⟩
  have hi' : s ∈ Ico 0 f.T := ⟨hi.1.le,hi.2⟩
  rw [direct y f ha hi', hp hi ha y, split y f ha hi']
  unfold flux signedKernel
  abel

theorem onFlow (f : Slab.Solution) (hp : PressurePair f) (hl : EndLimits f) :
    Slab.OnFlow f signedKernel :=
  representation f Heat.lipschitz (backward_of_projection f (projected f hp)) hl

#print axioms direct
#print axioms split
#print axioms projected
#print axioms onFlow
end
end Mild
