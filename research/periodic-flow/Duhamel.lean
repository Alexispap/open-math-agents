import Peak
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# From a time integral on one trajectory to failure of H2

The spatial kernel estimate has the shape of the Alpöge–Buckmaster theorem
Breakdown.FarField.kernelConvSup_holds. Here the kernel is a parameter.
The time integral, the quadratic bound for the velocity tensor and the
passage to the first-record statement are proved below. An unbounded
classical trajectory, the kernel estimate and the representation with a
Lipschitz free part remain explicit inputs.

Credit: @Alexispap (AI-assisted).
-/

namespace Duhamel

open MeasureTheory Set
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

local notation "E" => EuclideanSpace ℝ (Fin 3)
abbrev Kernel := ℝ → (E → Fin 3 → Fin 3 → ℝ) → E → E

/-- Only the spatial operator bound is required, at positive time lags. -/
def KernelConvSup (k : Kernel) : Prop :=
  ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → ∀ F : E → Fin 3 → Fin 3 → ℝ, Measurable F → ∀ A : ℝ,
    (∀ z, ‖F z‖ ≤ A) → ∀ y, ‖k τ F y‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * A

noncomputable def stress (f : Peak.Flow) (s : ℝ) (z : E) (i j : Fin 3) : ℝ :=
  f.v z s i * f.v z s j

/-- The kernel sign is included in k. The natural w is the heat evolution
of the solution from time t - r² to time t. -/
def OnFlow (f : Peak.Flow) (k : Kernel) : Prop :=
  ∃ L : ℝ, ∀ M : ℝ, 1 ≤ M → ∀ t ∈ Ico 0 f.T,
    (∀ y, ∀ s ∈ Icc 0 t, ‖f.v y s‖ ≤ M) →
    ∀ r ∈ Ioc (0 : ℝ) 1, r^2 ≤ t →
      ∃ w : E → E, (∀ x y, ‖w y - w x‖ ≤ (L*M/r) * ‖y-x‖) ∧
        ∀ y, IntervalIntegrable (fun s => k (t-s) (stress f s) y) volume (t-r^2) t ∧
          f.v y t = w y + ∫ s in (t-r^2)..t, k (t-s) (stress f s) y

theorem stress_measurable (f : Peak.Flow) {s : ℝ} (hs : s ∈ Ico 0 f.T) :
    Measurable (stress f s) := by
  have hc : ContinuousOn (fun x : E => f.v x s) univ :=
    f.eqn.2.2.2.1.continuousOn.comp (f := fun x => (x,s))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ _ => ⟨mem_univ _, hs⟩)
  have hc' := continuousOn_univ.mp hc
  have hi (i : Fin 3) : Continuous (fun x => f.v x s i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hc'
  exact (continuous_pi fun i => continuous_pi fun j => (hi i).mul (hi j)).measurable

theorem stress_bound (f : Peak.Flow) {s M : ℝ} (z : E) (hv : ‖f.v z s‖ ≤ M) :
    ‖stress f s z‖ ≤ M^2 := by
  have h (i : Fin 3) : ‖f.v z s i‖ ≤ M := (PiLp.norm_apply_le (f.v z s) i).trans hv
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg M)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (sq_nonneg M)).mpr fun j => ?_
  rw [stress, norm_mul, sq]
  exact mul_le_mul (h i) (h j) (norm_nonneg _) ((norm_nonneg _).trans hv)

/-- The singularity at the upper endpoint is integrable. -/
theorem time_mass (t r : ℝ) (hr : 0 < r) :
    (∫ s in (t-r^2)..t, (t-s) ^ (-(1/2 : ℝ))) = 2*r := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1/2 : ℝ))) t,
    sub_self, sub_sub_cancel]
  rw [integral_rpow (Or.inl (by norm_num : -(1:ℝ) < -(1/2 : ℝ)))]
  rw [show -(1/2 : ℝ) + 1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, Real.sqrt_zero, Real.sqrt_sq hr.le]
  ring

/-- No estimate at s = t is needed. The bound is A / sqrt(t - s) on the
open interval. -/
theorem time_bound {t r A : ℝ} (hr : 0 < r) (F : ℝ → E)
    (hi : IntervalIntegrable F volume (t-r^2) t)
    (hb : ∀ s ∈ Ioo (t-r^2) t, ‖F s‖ ≤ A * (t-s)^(-(1/2 : ℝ))) :
    ‖∫ s in (t-r^2)..t, F s‖ ≤ 2*A*r := by
  have hi' := intervalIntegral.intervalIntegrable_rpow' (a := r^2) (b := 0)
    (by norm_num : -(1:ℝ) < -(1/2 : ℝ))
  have hg : IntervalIntegrable (fun s => A * (t-s)^(-(1/2 : ℝ))) volume (t-r^2) t := by
    simpa only [sub_zero] using (hi'.comp_sub_left t).const_mul A
  have hrt : t-r^2 ≤ t := sub_le_self _ (sq_nonneg r)
  calc
    _ ≤ ∫ s in (t-r^2)..t, ‖F s‖ := intervalIntegral.norm_integral_le_integral_norm hrt
    _ ≤ ∫ s in (t-r^2)..t, A * (t-s)^(-(1/2 : ℝ)) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hrt hi.norm hg hb
    _ = _ := by rw [intervalIntegral.integral_const_mul, time_mass t r hr]; ring

/-- An unbounded trajectory with this kernel bound and representation
contradicts the precise H2 of the first-record reduction. -/
theorem not_h2 (f : Peak.Flow) (k : Kernel) (hK : KernelConvSup k) (hD : OnFlow f k) :
    ¬ H2 := by
  obtain ⟨C,hC⟩ := hK
  obtain ⟨L,hL⟩ := hD
  let B := max 1 (max L (2*C))
  have hBL : L ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBC : 2*C ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  apply Peak.not_h2_of_short_comparison f B (le_max_left _ _)
  intro M hm t ht hv r hr hrt
  have hm0 : 0 < M := by linarith
  have hr0 := hr.1
  obtain ⟨w, hw, hd⟩ := hL M hm t ht hv r hr hrt
  refine ⟨w, ?_, ?_⟩
  · intro y
    obtain ⟨hi,he⟩ := hd y
    rw [he, add_sub_cancel_left]
    have hb (s : ℝ) (hs : s ∈ Ioo (t-r^2) t) :
        ‖k (t-s) (stress f s) y‖ ≤ C*M^2 * (t-s)^(-(1/2 : ℝ)) := by
      have hs0 : 0 ≤ s := (sub_nonneg.mpr hrt).trans hs.1.le
      have hst : s ∈ Ico 0 f.T := ⟨hs0,hs.2.trans ht.2⟩
      have h := hC (t-s) (sub_pos.mpr hs.2) (stress f s) (stress_measurable f hst) (M^2)
        (fun z => stress_bound f z (hv z s ⟨hs0,hs.2.le⟩)) y
      exact h.trans_eq (by ring)
    refine (time_bound hr0 _ hi hb).trans ?_
    rw [← mul_assoc (2 : ℝ) C]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC (sq_nonneg M)) hr0.le
  · intro x y
    refine (hw x y).trans ?_
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBL hm0.le) hr0.le) (norm_nonneg _)

#print axioms Duhamel.stress_measurable
#print axioms Duhamel.stress_bound
#print axioms Duhamel.time_mass
#print axioms Duhamel.time_bound
#print axioms Duhamel.not_h2

end Duhamel
