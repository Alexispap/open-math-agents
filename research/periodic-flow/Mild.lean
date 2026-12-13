import Slab

/-!
# Duhamel formula from the backward heat path
The singular endpoint is treated by a one-sided limit. The integrability of
the nonlinear term follows from the spatial kernel bound and the derivative
identity on the open interval. No condition on the kernel at zero is used.
-/

namespace Mild
open Breakdown Breakdown.FarField FirstRecordConclusion
open Set MeasureTheory Filter Topology
open scoped Laplacian

noncomputable section

def heat (a : ℝ) (u : Space → Space) (y : Space) :=
  ∫ z, heatKernel a (y-z) • u z

def HeatLipschitz : Prop :=
  ∃ L : ℝ, ∀ M : ℝ, 1 ≤ M → ∀ r : ℝ, 0 < r →
    ∀ v : Space → Space, Continuous v → (∀ x, ‖v x‖ ≤ M) →
      ∀ x y, ‖heat (r^2) v y - heat (r^2) v x‖ ≤ (L*M/r) * ‖y-x‖

def path (f : Slab.Solution) (t : ℝ) (y : Space) (s : ℝ) :=
  heat (t-s) (f.v · s) y

def flux (f : Slab.Solution) (t : ℝ) (y : Space) (s : ℝ) :=
  signedKernel (t-s) (Slab.stress f s) y

def BackwardDerivative (f : Slab.Solution) : Prop :=
  ∀ t ∈ Ico 0 f.T, ∀ y, ∀ s ∈ Ioo 0 t, HasDerivAt (path f t y) (flux f t y s) s

def EndLimits (f : Slab.Solution) : Prop :=
  ∀ t ∈ Ico 0 f.T, ∀ y, ∀ a ∈ Ico 0 t,
    Tendsto (path f t y) (𝓝[>] a) (𝓝 (path f t y a)) ∧
    Tendsto (path f t y) (𝓝[<] t) (𝓝 (f.v y t))

theorem integrable_flux {f : Slab.Solution} (hd : BackwardDerivative f)
    {t r M : ℝ} (ht : t ∈ Ico 0 f.T) (hrt : r^2 ≤ t)
    (hv : ∀ y, ∀ s ∈ Icc 0 t, ‖f.v y s‖ ≤ M) (y : Space) :
    IntervalIntegrable (flux f t y) volume (t-r^2) t := by
  obtain ⟨C,hC⟩ := spatial
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := r^2) (b := 0)
    (by norm_num : -(1:ℝ) < -(1/2 : ℝ))
  have hg : IntervalIntegrable (fun s => C * M^2 * (t-s)^(-(1/2 : ℝ))) volume (t-r^2) t := by
    simpa only [sub_zero] using (hi.comp_sub_left t).const_mul (C*M^2)
  have ha := sub_le_self t (sq_nonneg r)
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mpr
  have hg' := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mp hg
  refine Integrable.mono' hg' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo ?_)
  · refine (aestronglyMeasurable_deriv (path f t y) _).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo ?_)
    exact fun s hs => (hd t ht y s ⟨(sub_nonneg.mpr hrt).trans_lt hs.1, hs.2⟩).deriv
  · intro s hs
    have hs0 : 0 ≤ s := (sub_nonneg.mpr hrt).trans hs.1.le
    have hst : s ∈ Ico 0 f.T := ⟨hs0,hs.2.trans ht.2⟩
    have h := hC (t-s) (sub_pos.mpr hs.2) (Slab.stress f s)
      (Slab.stress_measurable f hst) (M^2)
      (fun z => Slab.stress_bound f z (hv z s ⟨hs0,hs.2.le⟩)) y
    exact h.trans_eq (by ring)

theorem representation (f : Slab.Solution) (hl : HeatLipschitz)
    (hd : BackwardDerivative f) (hlim : EndLimits f) :
    Slab.OnFlow f signedKernel := by
  obtain ⟨L,hL⟩ := hl
  refine ⟨L, ?_⟩
  intro M hm t ht hv r hr hrt
  have ha : t-r^2 ∈ Ico 0 t := ⟨sub_nonneg.mpr hrt, sub_lt_self _ (pow_pos hr.1 2)⟩
  have hc : ContinuousOn (fun x : Space => f.v x (t-r^2)) univ :=
    f.eqn.2.2.2.1.continuousOn.comp (f := fun x => (x,t-r^2))
       (continuous_id.prodMk continuous_const).continuousOn
       (fun _ _ => ⟨mem_univ _,ha.1,ha.2.trans ht.2⟩)
  refine ⟨heat (r^2) (f.v · (t-r^2)), hL M hm r hr.1 _ (continuousOn_univ.mp hc)
    (fun x => hv x _ ⟨ha.1,ha.2.le⟩), ?_⟩
  intro y
  have hI := integrable_flux hd ht hrt hv y
  obtain ⟨hx,hy⟩ := hlim t ht y _ ha
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha.2
    (fun s hs => hd t ht y s ⟨ha.1.trans_lt hs.1,hs.2⟩) hI hx hy
  have he : path f t y (t-r^2) = heat (r^2) (f.v · (t-r^2)) y := by
    unfold path
    rw [sub_sub_cancel]
  rw [he] at eq
  exact ⟨hI, (sub_eq_iff_eq_add'.mp eq.symm)⟩

#print axioms integrable_flux
#print axioms representation
end
end Mild
