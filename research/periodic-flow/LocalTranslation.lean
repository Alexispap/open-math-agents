import LocalRegular

/-!
# Smooth spatial translations in the uniform norm

The uniform quadratic remainder comes from bounded second derivatives.
The iteration over derivatives allows codomains of continuous linear maps.
-/

namespace LocalSlab

open Breakdown NavierStokes MeasureTheory Set Topology Filter Metric
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
open scoped ContDiff

noncomputable section

abbrev BC (E : Type) [NormedAddCommGroup E] := BoundedContinuousFunction Space E

structure PeriodicData {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Space → E) : Prop where
  smooth : ContDiff ℝ ∞ a
  period : IsOnePeriodic a

namespace PeriodicData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Space → E}
    (ha : PeriodicData a)

include ha in
lemma bounds : ∃ K : ℝ, ∀ x, ‖a x‖ ≤ K := by
  obtain ⟨K,hK⟩ := compact_cell.exists_bound_of_continuousOn ha.smooth.continuous.continuousOn
  let e : Space := EuclideanSpace.single (0 : Fin 3) (1:ℝ)
  have he : ‖e‖ = 1 := by simp [e,EuclideanSpace.norm_single]
  have hp : IsOnePeriodic (fun z => ‖a z‖ • e) := by
    intro x i
    simp only [ha.period x i]
  refine ⟨K,fun x => ?_⟩
  obtain ⟨y,hy,heq⟩ := cell_rep hp x
  have hh := congrArg norm heq
  simp only [norm_smul,he,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),mul_one] at hh
  exact hh.symm.le.trans (hK y hy)

include ha in
lemma deriv : PeriodicData (fderiv ℝ a) := by
  refine ⟨ha.smooth.fderiv_right (by simp),?_⟩
  intro z i
  let e := EuclideanSpace.single i (1:ℝ)
  have he : (fun x => a (x+e)) = a := funext (fun x => ha.period x i)
  have hd := ha.smooth.differentiable (by simp)
  have hh := (hd (z+e)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const e)
  change HasFDerivAt (fun x => a (x+e)) _ z at hh
  rw [he] at hh
  exact hh.fderiv.symm

include ha in
lemma lip : ∃ K ≥ (0:ℝ), ∀ x y, ‖a y - a x‖ ≤ K*‖y-x‖ := by
  obtain ⟨K,hK⟩ := ha.deriv.bounds
  have hd := ha.smooth.differentiable (by simp)
  exact ⟨K,(norm_nonneg _).trans (hK 0),fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hd z) (fun z _ => hK z)
      (mem_univ x) (mem_univ y)⟩

include ha in
lemma remainder : ∃ K ≥ (0:ℝ), ∀ x h, ‖a (x+h) - a x - fderiv ℝ a x h‖ ≤ K*‖h‖^2 := by
  obtain ⟨K,hk,hK⟩ := ha.deriv.lip
  refine ⟨K,hk,fun x h => ?_⟩
  let r := fun y => a y - fderiv ℝ a x y
  let d := fun y => fderiv ℝ a y - fderiv ℝ a x
  have hd (y) : HasFDerivAt r (d y) y :=
    ((ha.smooth.differentiable (by simp)) y).hasFDerivAt.sub (fderiv ℝ a x).hasFDerivAt
  have hb (y) (hy : y ∈ closedBall x ‖h‖) : ‖d y‖ ≤ K * ‖h‖ := by
    rw [mem_closedBall,dist_eq_norm] at hy
    exact (hK x y).trans (mul_le_mul_of_nonneg_left hy hk)
  have he : x+h ∈ closedBall x ‖h‖ := by rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left]
  have hh := (convex_closedBall x ‖h‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ => (hd z).hasFDerivWithinAt) hb (mem_closedBall_self (norm_nonneg _)) he
  rw [add_sub_cancel_left,mul_assoc,← sq] at hh
  refine le_trans (le_of_eq ?_) hh
  unfold r
  rw [map_add]
  congr 1
  abel

def orbit (ha : PeriodicData a) (h : Space) : BC E := by
  let f : C(Space,E) := ⟨fun x => a (x+h),ha.smooth.continuous.comp (continuous_id.add continuous_const)⟩
  have hb : ∃ K : ℝ, ∀ x y, dist (f x) (f y) ≤ K := by
    obtain ⟨K,hK⟩ := ha.bounds
    refine ⟨2*K,fun x y => ?_⟩
    change dist (a (x+h)) (a (y+h)) ≤ _
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hK (x+h),hK (y+h)])
  exact BoundedContinuousFunction.mkOfBound f hb.choose hb.choose_spec

lemma orbit_eval (h x : Space) : ha.orbit h x = a (x+h) := rfl

def flip : BC (Space →L[ℝ] E) →L[ℝ] (Space →L[ℝ] BC E) := by
  let F := fun (f : BC (Space →L[ℝ] E)) (h : Space) =>
    (ContinuousLinearMap.apply ℝ E h).compLeftContinuousBounded Space f
  let L : BC (Space →L[ℝ] E) →ₗ[ℝ] Space →ₗ[ℝ] BC E :=
    LinearMap.mk₂ ℝ F
      (fun f g h => by apply BoundedContinuousFunction.ext; intro z; rfl)
      (fun c f h => by apply BoundedContinuousFunction.ext; intro z; rfl)
      (fun f h k => by apply BoundedContinuousFunction.ext; intro z; exact map_add (f z) h k)
      (fun c f h => by apply BoundedContinuousFunction.ext; intro z; exact map_smul (f z) c h)
  refine LinearMap.mkContinuous₂ L 1 fun f h => ?_
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x =>
    (f x).le_of_opNorm_le (f.norm_coe_le_norm x) h

lemma orbit_deriv (x : Space) :
    HasFDerivAt ha.orbit (flip (ha.deriv.orbit x)) x := by
  obtain ⟨K,hk,hK⟩ := ha.remainder
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO ?_ (Asymptotics.isLittleO_norm_pow_id (by decide : 1 < 2))
  refine Asymptotics.isBigO_of_le' (c := K) _ fun h => ?_
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun z => ?_
  change ‖a (z+(x+h)) - a (z+x) - fderiv ℝ a (z+x) h‖ ≤ K*‖h‖^2
  rw [← add_assoc]
  exact hK _ _

lemma orbit_smooth : ContDiff ℝ ∞ ha.orbit := by
  rw [contDiff_infty]
  intro n
  induction n generalizing E with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (ha.orbit_deriv x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_hasFDerivAt]
    exact ⟨fun x => flip (ha.deriv.orbit x),(flip (E := E)).contDiff.comp (ih ha.deriv),ha.orbit_deriv⟩

end PeriodicData
open Breakdown.FarField Real

variable {T : ℝ} {a : Space → Space}

lemma linear_int (a : BC Space) (p : Domain T) :
    Integrable (fun z => heatKernel 1 z • a (p.1 - √p.2.val • z)) := by
  have hc : Continuous (fun z => heatKernel 1 z • a (p.1 - √p.2.val • z)) := by
    have := a.continuous
    unfold heatKernel
    fun_prop
  refine (gaussian_int.mul_const ‖a‖).mono' hc.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (gaussian_pos z)]
  exact mul_le_mul_of_nonneg_left (a.norm_coe_le_norm _) (gaussian_pos z).le

lemma linear_continuous (a : BC Space) : Continuous (freePath (T := T) a) := by
  rw [continuous_iff_continuousAt]
  intro p
  let g := fun (q : Domain T) (z : Space) => heatKernel 1 z • a (q.1 - √q.2.val • z)
  refine tendsto_integral_filter_of_dominated_convergence (F := g) (f := g p)
    (fun z => heatKernel 1 z * ‖a‖)
    (Eventually.of_forall fun q => (linear_int a q).aestronglyMeasurable)
    ?_ (gaussian_int.mul_const ‖a‖) ?_
  · refine Eventually.of_forall fun q => Eventually.of_forall fun z => ?_
    unfold g
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (gaussian_pos _)]
    exact mul_le_mul_of_nonneg_left (a.norm_coe_le_norm _) (gaussian_pos z).le
  · refine Eventually.of_forall fun z => Continuous.tendsto ?_ _
    have := a.continuous
    unfold g
    fun_prop

def freeBC (a : BC Space) : Path T :=
  BoundedContinuousFunction.mkOfBound ⟨_,linear_continuous a⟩ (2*‖a‖) (by
    intro x y
    change dist (freePath a x) (freePath a y) ≤ _
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith [free_norm a.norm_coe_le_norm x,free_norm a.norm_coe_le_norm y]))

def freeCLM (T : ℝ) : BC Space →L[ℝ] Path T := by
  let F : BC Space →ₗ[ℝ] Path T :=
    { toFun := freeBC
      map_add' := by
        intro a b
        apply BoundedContinuousFunction.ext
        intro p
        change freePath (a+b) p = freePath a p + freePath b p
        simp only [freePath,Pi.add_apply,smul_add]
        exact integral_add (linear_int a p) (linear_int b p)
      map_smul' := by
        intro c a
        apply BoundedContinuousFunction.ext
        intro p
        change freePath (c • a) p = c • freePath a p
        simp only [freePath,Pi.smul_apply,smul_comm _ c,integral_smul] }
  refine F.mkContinuous 1 fun a => ?_
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun p => free_norm a.norm_coe_le_norm p

theorem smooth_free (ha : InitialVelocityConditionPeriodic a) (ht : 0 ≤ T) :
    ContDiff ℝ ∞ (shift (actual.P a T 0)) := by
  have hd : PeriodicData a := ⟨ha.smooth,ha.isOnePeriodic⟩
  have he : shift (actual.P a T 0) = (freeCLM T) ∘ hd.orbit := by
    funext h
    apply BoundedContinuousFunction.ext
    intro p
    change iterate a T 0 (p.1+h,p.2) = freePath (hd.orbit h) p
    rw [iterate_eq ht ha,nonlin_zero,add_zero]
    simp only [freePath,PeriodicData.orbit_eval,sub_add_eq_add_sub]
  rw [he]
  exact (freeCLM T).contDiff.comp hd.orbit_smooth

#print axioms PeriodicData.orbit_smooth
#print axioms smooth_free

end
end LocalSlab
