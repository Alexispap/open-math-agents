import FirstDifference

/-!
# A direct test for refuting the first-record H2

Only a smooth solution up to an open endpoint is used. There is no
reconstruction of classical solutions from fixed points and no assumption
about any global or maximal continuation. The growth estimate is an input.
-/

namespace Direct
open Breakdown MeasureTheory Set Metric Real
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

def cell : Set Space := {z | ∀ i : Fin 3, z i ∈ Icc (0:ℝ) 1}

/-- Squared inhomogeneous spatial H¹ norm on the unit cell. -/
noncomputable def energy (f : Slab.Solution) (t : ℝ) :=
  ∫ z in cell, ‖f.v z t‖^2 + ∑ i : Fin 3, ‖fderiv ℝ (f.v · t) z (unitVector i)‖^2

/-- A speed bound gives a uniform spatial derivative bound after the
initial half-interval. The time constants may depend on the solution. -/
theorem derivative_bound (f : Slab.Solution) {B : ℝ}
    (hb : ∀ x, ∀ t ∈ Ico 0 f.T, ‖f.v x t‖ ≤ B) :
    ∃ L ≥ (0 : ℝ), ∀ t ∈ Ico (f.T / 2) f.T, ∀ x, ‖fderiv ℝ (f.v · t) x‖ ≤ L := by
  obtain ⟨C,hC,step⟩ := FirstDifference.onSlab f
  let M := max 1 (max B (2/f.T))
  have hm : 1 ≤ M := le_max_left _ _
  have hm' : 0 < M := by linarith
  have b : B ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have ht : 1/M^2 ≤ f.T/2 := by
    have hu : 2/f.T ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have h := (div_le_iff₀ f.pos).mp hu
    apply (one_div_le_one_div_of_le hm' (show M ≤ M^2 by nlinarith)).trans
    rw [div_le_iff₀ hm']
    nlinarith
  refine ⟨8*C^2*M^2, by positivity, ?_⟩
  intro t h x
  have hh (z) (u) (hu : u ∈ Icc 0 t) : ‖f.v z u‖ ≤ M :=
    (hb z u ⟨hu.1,hu.2.trans_lt h.2⟩).trans b
  apply norm_fderiv_le_of_lip' ℝ (by positivity)
  exact Filter.Eventually.of_forall (fun y =>
    increment_bound OMA.solution hC hm (ht.trans h.1) hh (fun s hs =>
      step M hm s (Icc_subset_Ico_right h.2 hs)
        (fun z u hu => hh z u (Icc_subset_Icc_right hs.2 hu))) x y)

theorem bounded_energy (f : Slab.Solution) {B : ℝ}
    (hb : ∀ x, ∀ t ∈ Ico 0 f.T, ‖f.v x t‖ ≤ B) :
    ∃ A : ℝ, ∀ t ∈ Ico (f.T/2) f.T, energy f t ≤ A := by
  obtain ⟨L,hL,hg⟩ := derivative_bound f hb
  let A := B^2 + ∑ _ : Fin 3, L^2
  have hc : IsCompact cell := compact_cell
  refine ⟨volume.real cell * A, fun t ht => ?_⟩
  have ht' : t ∈ Ico 0 f.T := ⟨(half_pos f.pos).le.trans ht.1,ht.2⟩
  unfold energy
  rw [← smul_eq_mul, ← setIntegral_const]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
    (integrableOn_const hc.measure_lt_top.ne) (Filter.Eventually.of_forall fun x => ?_)
  · dsimp
    positivity
  · refine add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hb x t ht') 2)
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    simpa [unitVector] using ContinuousLinearMap.le_of_opNorm_le _ (hg t ht x) (unitVector i)

/-- The witness is the very same trajectory. No local existence argument. -/
theorem unbounded_speed (f : Slab.Solution)
    (hu : ∀ A : ℝ, ∃ t ∈ Ico (f.T/2) f.T, A < energy f t) :
    ∀ B : ℝ, ∃ x, ∃ t ∈ Ico 0 f.T, B < ‖f.v x t‖ := by
  intro B
  by_contra! h
  obtain ⟨A,hA⟩ := bounded_energy f h
  obtain ⟨t,ht,he⟩ := hu A
  exact he.not_ge (hA t ht)

theorem refute_of_energy (f : Slab.Solution)
    (hu : ∀ A : ℝ, ∃ t ∈ Ico (f.T/2) f.T, A < energy f t) : ¬ H2 := by
  intro hh
  obtain ⟨B,hB⟩ := main FirstDifference.first_record_H1 hh OMA.solution
    f.u₀ f.init f.T f.pos f.v f.p f.eqn
  obtain ⟨x,t,ht,hx⟩ := unbounded_speed f hu B
  exact hx.not_ge (hB x t ht)

end Direct
#print axioms Direct.derivative_bound
#print axioms Direct.bounded_energy
#print axioms Direct.refute_of_energy
#print axioms Direct.unbounded_speed
