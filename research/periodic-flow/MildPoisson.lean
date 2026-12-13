import MildSlice
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The pressure Poisson identity on an interior time slice
We commute only derivatives taken at interior points. The resulting formula
keeps the third derivative on the quadratic velocity term.
-/
namespace Mild

open Breakdown MeasureTheory Set Real Topology Filter InnerProductSpace
open scoped Laplacian ContDiff RealInnerProductSpace
noncomputable section

def d (i : Fin 3) (q : Space → ℝ) (x : Space) := fderiv ℝ q x (unitVector i)
def π₃ (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i

variable {u : Space → Space} {p : Space → ℝ}

lemma two_le : minSmoothness ℝ 2 ≤ ∞ := by
  simp
  exact WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞)))

lemma commute {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Space → F} (hw : ContDiff ℝ ∞ w) (i j : Fin 3) (z : Space) :
    fderiv ℝ (fun x => fderiv ℝ w x (unitVector i)) z (unitVector j) =
    fderiv ℝ (fun x => fderiv ℝ w x (unitVector j)) z (unitVector i) := by
  have hd := ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have he (k : Fin 3) := hd.clm_apply (hasFDerivAt_const (unitVector k) z)
  rw [(he i).fderiv,(he j).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, map_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact hw.contDiffAt.isSymmSndFDerivAt two_le _ _

lemma D_comm (hu : SP u) (i j : Fin 3) (z : Space) :
    D i (D j u) z = D j (D i u) z := commute hu.smooth j i z

lemma D_coord (hu : SP u) (i j : Fin 3) (z : Space) :
    d i (fun x => u x j) z = (D i u z) j := by
  have he := (π₃ j).hasFDerivAt.comp z ((hu.diff z).hasFDerivAt)
  unfold d
  erw [he.fderiv]
  rfl

lemma scalar_sum (w : Fin 3 → Space → Space) (hw : ∀ j, SP (w j))
    (i : Fin 3) (z : Space) :
    d i (fun x => ∑ j, w j x j) z = ∑ j, (D i (w j) z) j := by
  have hd (j : Fin 3) (_ : j ∈ Finset.univ) : DifferentiableAt ℝ (fun x => w j x j) z :=
    (π₃ j).differentiableAt.comp z ((hw j).diff z)
  unfold d
  rw [fderiv_fun_sum hd, ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => D_coord (hw j) i j z

lemma D_sum (w : Fin 3 → Space → Space) (hw : ∀ j, SP (w j))
    (i : Fin 3) (z : Space) :
    D i (fun x => ∑ j, w j x) z = ∑ j, D i (w j) z := by
  unfold D
  rw [fderiv_fun_sum (fun j _ => (hw j).diff z), ContinuousLinearMap.sum_apply]

lemma solenoidal_D (hu : SP u) (hd : ∀ z, divergenceAt u z = 0) (i : Fin 3) (z : Space) :
    divergenceAt (D i u) z = 0 := by
  change (∑ j, (D j (D i u) z) j) = 0
  simp_rw [fun j => D_comm hu j i]
  rw [← scalar_sum (fun j => D j u) hu.partial i z]
  have he : (fun x => ∑ j, (D j u x) j) = (fun _ => 0) := funext hd
  rw [he,d,fderiv_fun_const]
  rfl

lemma SP.sum {w : Fin 3 → Space → Space} (h : ∀ j, SP (w j)) :
    SP (fun x => ∑ j, w j x) := by
  refine ⟨ContDiff.sum fun j _ => (h j).smooth,fun z i => ?_⟩
  exact Finset.sum_congr rfl fun j _ => (h j).per z i

lemma SP.sub {v : Space → Space} (hu : SP u) (hv : SP v) :
    SP (fun x => u x - v x) :=
  ⟨hu.smooth.sub hv.smooth, fun z i => by rw [hu.per z i,hv.per z i]⟩

lemma div_sum (w : Fin 3 → Space → Space) (hw : ∀ j, SP (w j)) (z : Space) :
    divergenceAt (fun x => ∑ j, w j x) z = ∑ j, divergenceAt (w j) z := by
  change (∑ i, π₃ i (D i (fun x => ∑ j, w j x) z)) = ∑ j, ∑ i, π₃ i (D i (w j) z)
  simp_rw [D_sum w hw, map_sum]
  exact Finset.sum_comm

lemma div_sub {v : Space → Space} (hu : SP u) (hv : SP v) (z : Space) :
    divergenceAt (fun x => u x - v x) z = divergenceAt u z - divergenceAt v z := by
  unfold divergenceAt
  rw [fderiv_fun_sub (hu.diff z) (hv.diff z),← Finset.sum_sub_distrib]
  rfl

lemma space_eq (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T)
    (i : Fin 3) (z : Space) :
    D i (f.v · s) z = fderiv ℝ (↿f.v) (z,s) (unitVector i,0) := by
  have hd := ((interior f z hs).differentiableAt (by simp)).hasFDerivAt.comp (f := fun x => (x,s)) z
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const s z))
  unfold D
  erw [hd.fderiv]
  rfl

lemma space_time (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T)
    (i : Fin 3) (z : Space) :
    HasDerivAt (fun t => D i (f.v · t) z) (D i (dt f · s) z) s := by
  have hd := ((interior f z hs).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have ht := hd.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s z).prodMk (hasDerivAt_id' s))
  have hz := hd.hasFDerivAt.comp (f := fun x => (x,s)) z ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const s z))
  have hs' := hz.clm_apply (hasFDerivAt_const ((0,1) : Space × ℝ) z)
  refine ((ht.clm_apply (hasDerivAt_const s (unitVector i,0))).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hs] with t h
    exact space_eq f h i z
  · unfold D dt
    erw [hs'.fderiv]
    simp only [map_zero,add_zero,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply,zero_add,ContinuousLinearMap.flip_apply]
    exact (interior f z hs).isSymmSndFDerivAt two_le (0,1) (unitVector i,0)

lemma div_dt (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T) (z : Space) :
    divergenceAt (dt f · s) z = 0 := by
  have h (i : Fin 3) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t => π₃ i (D i (f.v · t) z)) (π₃ i (D i (dt f · s) z)) s :=
    (π₃ i).hasFDerivAt.comp_hasDerivAt s (space_time f hs i z)
  refine ((HasDerivAt.fun_sum h).congr_of_eventuallyEq ?_).unique (hasDerivAt_const s (0 : ℝ))
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact ((FirstRecordBridge.divergence_eq (f.v · t) z).trans (f.eqn.2.1 z t ⟨ht.1.le,ht.2⟩)).symm

lemma grad_coord (hp : ContDiff ℝ ∞ p) (i : Fin 3) :
    (fun z => gradient p z i) = d i p := by
  funext z
  have hh := inner_gradient_right (x := unitVector i) (hp.differentiable (by simp) z)
  simpa only [unitVector,EuclideanSpace.inner_single_left, starRingEnd_apply,
    star_trivial,one_mul,d] using hh

lemma grad_comm (hp : ContDiff ℝ ∞ p) (hg : SP (gradient p)) (i j : Fin 3) :
    (fun z => (D i (gradient p) z) j) = (fun z => (D j (gradient p) z) i) := by
  funext z
  rw [← D_coord hg, ← D_coord hg, grad_coord hp, grad_coord hp]
  exact commute hp j i z

lemma grad_div (hp : ContDiff ℝ ∞ p) (hg : SP (gradient p)) (i : Fin 3) (z : Space) :
    d i (divergenceAt (gradient p)) z =
      π₃ i (∑ j, D j (D j (gradient p)) z) := by
  change d i (fun x => ∑ j, (D j (gradient p) x) j) z = _
  rw [scalar_sum (fun j => D j (gradient p)) hg.partial, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D_comm hg,← D_coord (hg.partial i),grad_comm hp hg i j]
  exact D_coord (hg.partial j) j i z

def transport (u : Space → Space) (x : Space) := ∑ k, D k (U k u) x

lemma SP.transport (hu : SP u) : SP (Mild.transport u) :=
  SP.sum (fun k => (hu.tensor k).partial k)

lemma poisson_scalar (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T) :
    divergenceAt (gradient (f.p · s)) =
      (fun z => -divergenceAt (transport (f.v · s)) z) := by
  let v := (f.v · s)
  let p := (f.p · s)
  let L (x : Space) := ∑ j, D j (D j v) x
  have hs' : s ∈ Ico 0 f.T := ⟨hs.1.le,hs.2⟩
  have hv : SP v := sp_v f hs'
  have hg : SP (gradient p) := sp_p f hs'
  have hd (x) : divergenceAt v x = 0 :=
    (FirstRecordBridge.divergence_eq v x).trans (f.eqn.2.1 x s hs')
  have hl (j) := (hv.partial j).partial j
  have hL : SP L := SP.sum hl
  have hdiv (x) : divergenceAt L x = 0 := by
    unfold L
    rw [div_sum _ hl]
    exact Finset.sum_eq_zero fun j _ =>
      solenoidal_D (hv.partial j) (solenoidal_D hv hd j) j x
  have he : (dt f · s) = fun z => L z - gradient p z - transport v z := by
    funext z
    rw [dt_eq f z hs]
    change Δ v z - gradient p z - fderiv ℝ v z (v z) = _
    rw [sum₂ z hv, sumU z hv (hd z)]
    rfl
  funext z
  have h := div_dt f hs z
  rw [he, div_sub (hL.sub hg) hv.transport, div_sub hL hg, hdiv] at h
  change divergenceAt (gradient p) z = -divergenceAt (transport v) z
  linarith

lemma transport_div (hu : SP u) (i : Fin 3) (z : Space) :
    d i (divergenceAt (transport u)) z =
      ∑ j, ∑ k, (D i (D j (D k (U k u))) z) j := by
  change d i (fun x => ∑ j, (D j (transport u) x) j) z = _
  rw [scalar_sum (fun j => D j (transport u)) hu.transport.partial]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h (k) := (hu.tensor k).partial k
  have he : D j (transport u) = fun x => ∑ k, D j (D k (U k u)) x :=
    funext (D_sum _ h j)
  rw [he,D_sum _ (fun k => (h k).partial j)]
  change π₃ j (∑ k, D i (D j (D k (U k u))) z) = _
  rw [map_sum]
  rfl

theorem poisson (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T) (z : Space) :
    (∑ l, D l (D l (gradient (f.p · s))) z) =
      -∑ i, ∑ j, ∑ k, (D i (D j (D k (U k (f.v · s)))) z) j • unitVector i := by
  have h : s ∈ Ico 0 f.T := ⟨hs.1.le,hs.2⟩
  have hp : ContDiff ℝ ∞ (f.p · s) := contDiffOn_univ.mp
    (f.eqn.2.2.2.2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hz => ⟨hz,h⟩))
  refine (vec_eq _).symm.trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := grad_div hp (sp_p f h) i z
  rw [poisson_scalar f hs] at he
  have he' : d i (fun x => -divergenceAt (transport (f.v · s)) x) z =
      -d i (divergenceAt (transport (f.v · s))) z := by
    unfold d
    rw [fderiv_fun_neg]
    rfl
  rw [he',transport_div (sp_v f h)] at he
  change π₃ i (∑ l, D l (D l (gradient (f.p · s))) z) • unitVector i = _
  rw [← he, neg_smul]
  simp only [Finset.sum_smul]

#print axioms poisson
end
end Mild
