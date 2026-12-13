import Mild
import Heat
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiating the backward heat path
Use only positive times strictly before the terminal time for differentiation.
All scales stay in a compact subinterval of positive scales on a neighborhood.
-/

namespace Mild
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
open scoped Laplacian ContDiff

noncomputable section

def H (a : ℝ) (x : Space) :=
  (3/(2*a) - ‖x‖^2/(4*a^2))*heatKernel a x

def dt (f : Slab.Solution) (z : Space) (s : ℝ) :=
  fderiv ℝ (↿f.v) (z,s) (0,1)

def rhs (f : Slab.Solution) (z : Space) (s : ℝ) :=
  Δ (f.v · s) z - gradient (f.p · s) z - fderiv ℝ (f.v · s) z (f.v z s)

theorem kernel_deriv {t s : ℝ} (ht : s < t) (x : Space) :
    HasDerivAt (fun a => heatKernel (t-a) x) (H (t-s) x) s := by
  have hp : 0 < t-s := sub_pos.mpr ht
  have hd := (hasDerivAt_id' s).const_sub t
  have hi : 0 < 4 * π * (t-s) := by positivity
  have h₁ := (hd.const_mul (4 * π)).rpow_const (p := -(3/2 : ℝ)) (Or.inl hi.ne')
  have h₂ := ((hasDerivAt_const s (-(‖x‖ ^ 2))).div (hd.const_mul 4)
      (by dsimp; positivity)).exp
  refine (h₁.mul h₂).congr_deriv ?_
  unfold H heatKernel
  dsimp
  rw [Real.rpow_sub_one hi.ne']
  field_simp
  ring

theorem kernel_weight {r : ℝ} (hr : 0 < r) (x : Space) :
    heatKernel (r^2) x * (‖x‖+r)^2 ≤ Heat.maj r x * r^3 := by
  have hh := pow_mul_gaussian_le ‖x‖ r (norm_nonneg _) hr 6 (by norm_num)
  rw [heatKernel_eq _ (sq_pos_of_pos hr), Real.sqrt_sq hr.le]
  have ha : 0 < ‖x‖ + r := by positivity
  unfold Heat.maj Heat.C
  field_simp
  rw [neg_div] at hh
  linarith only [hh]

theorem H_bound {r : ℝ} (hr : 0 < r) (x : Space) :
    ‖H (r^2) x‖ ≤ 2 * Heat.maj r x / r := by
  have hp := Heat.heat_pos hr x
  have hm := Heat.maj_nonneg hr x
  have hs : heatKernel (r^2) x * ‖x‖^2 ≤ Heat.maj r x * r^3 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_right hr.le) 2) hp.le).trans
      (kernel_weight hr x)
  rw [H, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hp.le).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 3/(2*r^2)),
      abs_of_nonneg (by positivity : 0 ≤ ‖x‖^2/(4*(r^2)^2))]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (Heat.heat_bound hr x) (sq_nonneg r),
    mul_nonneg hm (pow_pos hr 3).le]

theorem interior (f : Slab.Solution) (z : Space) {s : ℝ} (hs : s ∈ Ioo 0 f.T) :
    ContDiffAt ℝ ∞ (↿f.v) (z,s) := by
  apply f.eqn.2.2.2.1.contDiffAt
  exact mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    (show (z,s) ∈ univ ×ˢ Ioo 0 f.T from ⟨mem_univ _,hs⟩))
      (prod_mono (Subset.refl _) Ioo_subset_Ico_self)

theorem dt_deriv (f : Slab.Solution) (z : Space) {s : ℝ} (hs : s ∈ Ioo 0 f.T) :
    HasDerivAt (f.v z) (dt f z s) s :=
  ((interior f z hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s z).prodMk (hasDerivAt_id' s))

theorem dt_eq (f : Slab.Solution) (z : Space) {s : ℝ} (hs : s ∈ Ioo 0 f.T) :
    dt f z s = rhs f z s := by
  have hd := f.eqn.1 z s ⟨hs.1.le,hs.2⟩
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs.1), (dt_deriv f z hs).deriv] at hd
  exact eq_sub_of_add_eq hd

theorem dt_cont (f : Slab.Solution) {x : Space × ℝ} (hx : x.2 ∈ Ioo 0 f.T) :
    ContinuousAt (↿(dt f)) x :=
  ((interior f x.1 hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const

theorem dt_periodic (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T) :
    NavierStokes.IsOnePeriodic (dt f · s) := by
  intro z i
  have he : f.v (z + EuclideanSpace.single i 1) =ᶠ[𝓝 s] f.v z := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact f.eqn.2.2.2.2.2.1 t ⟨ht.1.le,ht.2⟩ z i
  exact ((dt_deriv f _ hs).congr_of_eventuallyEq he.symm).unique (dt_deriv f z hs)

theorem slab_bound (f : Slab.Solution) {a b : ℝ} (ha : 0 < a) (hb : b < f.T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc a b, ∀ z, ‖f.v z s‖ ≤ B ∧ ‖dt f z s‖ ≤ B := by
  have hs {s} (h : s ∈ Icc a b) : s ∈ Ioo 0 f.T := ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  have hc := compact_cell.prod (isCompact_Icc (a := a) (b := b))
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f := ↿f.v)
    (fun z hz => (interior f z.1 (hs hz.2)).continuousAt.continuousWithinAt)
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn (f := ↿(dt f))
    (fun _ hz => (dt_cont f (hs hz.2)).continuousWithinAt)
  refine ⟨max 0 (max A D), le_max_left _ _, ?_⟩
  intro s h z
  obtain ⟨x,hx,he⟩ := cell_rep (f.eqn.2.2.2.2.2.1 s ⟨(hs h).1.le,(hs h).2⟩) z
  obtain ⟨y,hy,hy'⟩ := cell_rep (dt_periodic f (hs h)) z
  rw [← he, ← hy']
  exact ⟨(hA (x,s) ⟨hx,h⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hD (y,s) ⟨hy,h⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem majorant {a b s t B : ℝ} (hs : s ∈ Icc a b) (hb : b < t) (hB : 0 ≤ B)
    {u v : Space} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) (x : Space) :
    ‖heatKernel (t-s) x • v + H (t-s) x • u‖ ≤
      Heat.maj (√(t-b)) x * ((√(t-a) + 2 / √(t-b)) * B) := by
  let r := √(t-s)
  have hlo : 0 < √(t-b) := sqrt_pos.2 (sub_pos.mpr hb)
  have lo : √(t-b) ≤ r := sqrt_le_sqrt (sub_le_sub_left hs.2 _)
  have hi : r ≤ √(t-a) := sqrt_le_sqrt (sub_le_sub_left hs.1 _)
  have hr := hlo.trans_le lo
  have cmp : Heat.maj r x ≤ Heat.maj (√(t-b)) x := by
    unfold Heat.maj Heat.C
    gcongr
  rw [← Real.sq_sqrt (sub_nonneg.mpr (hs.2.trans hb.le))]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Heat.heat_pos hr x)]
  calc
    _ ≤ (Heat.maj r x * r) * B + (2 * Heat.maj r x / r) * B :=
      add_le_add (mul_le_mul (Heat.heat_bound hr x) hv (norm_nonneg _)
        (mul_nonneg (Heat.maj_nonneg hr x) hr.le))
        (mul_le_mul (H_bound hr x) hu (norm_nonneg _)
          (div_nonneg (mul_nonneg (by norm_num) (Heat.maj_nonneg hr x)) hr.le))
    _ = Heat.maj r x * ((r + 2/r) * B) := by ring
    _ ≤ _ := by
      have hm := Heat.maj_nonneg hr x
      have hn := Heat.maj_nonneg hlo x
      gcongr

theorem path_deriv (f : Slab.Solution) {t : ℝ} (ht : t ∈ Ico 0 f.T)
    (y : Space) {s : ℝ} (hs : s ∈ Ioo 0 t) :
    HasDerivAt (path f t y)
        (∫ z, heatKernel (t-s) (y-z) • rhs f z s + H (t-s) (y-z) • f.v z s) s := by
  let a := s/2
  let b := (s+t)/2
  have ha : 0 < a := half_pos hs.1
  have hb : b < t := by unfold b; linarith [hs.2]
  have hi : s ∈ Icc a b := ⟨(half_lt_self hs.1).le,by unfold b; linarith [hs.2]⟩
  have hI : Icc a b ∈ 𝓝 s := Icc_mem_nhds (half_lt_self hs.1) (by unfold b; linarith [hs.2])
  have in_time {q : ℝ} (h : q ∈ Icc a b) : q ∈ Ioo 0 f.T :=
    ⟨ha.trans_le h.1, h.2.trans_lt (hb.trans ht.2)⟩
  obtain ⟨B,hB,hbounds⟩ := slab_bound f ha (hb.trans ht.2)
  let F (q : ℝ) (z : Space) := heatKernel (t-q) (y-z) • f.v z q
  let F' (q : ℝ) (z : Space) :=
    heatKernel (t-q) (y-z) • dt f z q + H (t-q) (y-z) • f.v z q
  have hc (q) (hq : q ∈ Icc a b) : Continuous (f.v · q) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact ((interior f z (in_time hq)).continuousAt.comp
      (f := fun z => (z,q)) (continuousAt_id.prodMk_nhds continuousAt_const))
  have hd : Continuous (dt f · s) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact ((dt_cont f (x := (z,s)) (in_time hi)).comp
      (f := fun z => (z,s)) (continuousAt_id.prodMk_nhds continuousAt_const))
  have hiF (q) (hq : q ∈ Icc a b) : Integrable (F q) := by
    have hu := sub_pos.mpr (hq.2.trans_lt hb)
    have h := Heat.integrable_free (sqrt_pos.2 hu) (hc q hq)
      (fun z => (hbounds q hq z).1) y
    rw [sq_sqrt hu.le] at h
    exact h
  have hiF' : Continuous (F' s) := by
    have hv := hc s hi
    change Continuous (fun z => heatKernel (t-s) (y-z) • (dt f · s) z +
      H (t-s) (y-z) • (f.v · s) z)
    refine Continuous.add (Continuous.smul ?_ hd) (Continuous.smul ?_ hv)
    · unfold heatKernel; fun_prop
    · unfold H heatKernel; fun_prop
  have hbound := ((Breakdown.FarField.Internal.KernelL1.integrable_bound Heat.C
    (sqrt_pos.2 (sub_pos.mpr hb))).comp_sub_left y).mul_const
      ((√(t-a) + 2 / √(t-b)) * B)
  have der : HasDerivAt (path f t y) (∫ z, F' s z) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hI
      (Filter.eventually_of_mem hI fun q hq => (hiF q hq).aestronglyMeasurable)
      (hiF s hi) hiF'.aestronglyMeasurable
      (Eventually.of_forall fun z q hq => majorant hq hb hB (hbounds q hq z).1
        (hbounds q hq z).2 (y-z)) hbound
      (Eventually.of_forall fun z q hq =>
        (kernel_deriv (hq.2.trans_lt hb) (y-z)).smul (dt_deriv f z (in_time hq)))).2
  refine der.congr_deriv ?_
  exact integral_congr_ae (Eventually.of_forall fun z => by
    unfold F'
    rw [dt_eq f z (in_time hi)])

def ProjectedSlice (f : Slab.Solution) : Prop :=
  ∀ t ∈ Ico 0 f.T, ∀ y, ∀ s ∈ Ioo 0 t,
    (∫ z, heatKernel (t-s) (y-z) • rhs f z s + H (t-s) (y-z) • f.v z s) = flux f t y s

theorem backward_of_projection (f : Slab.Solution) (h : ProjectedSlice f) :
    BackwardDerivative f :=
  fun t ht y s hs => (path_deriv f ht y hs).congr_deriv (h t ht y s hs)

#print axioms path_deriv
#print axioms backward_of_projection
end
end Mild
