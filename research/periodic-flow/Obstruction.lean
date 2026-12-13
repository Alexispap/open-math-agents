import Consequences
import LocalRegular

/-!
# A necessary counterexample and the remaining local input

It is enough to reconstruct one classical solution for the periodic,
spatially Lipschitz fixed point supplied here. No representation of arbitrary
fixed points on arbitrary time intervals is required.
-/
namespace FirstRecord

open Breakdown NavierStokes Restart FirstRecordConclusion FirstRecordBridge LocalSlab
open Set MeasureTheory
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

/-- An unbounded trajectory already prohibits a global solution with the
same datum, no matter what its pressure gauge might be. -/
theorem incompatible_global (f : Peak.Flow) :
    ¬ ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 f.u₀ 0 v p := by
  rintro ⟨v,p,h⟩
  have g : Solves f.u₀ (Ico 0 f.T) f.v f.p :=
    ⟨f.eqn.1,f.eqn.2.1,f.eqn.2.2.1,f.eqn.2.2.2.1,f.eqn.2.2.2.2.1,f.eqn.2.2.2.2.2.1,
     f.eqn.2.2.2.2.2.2⟩
  let S := f.T+1
  have hs : f.T < S := by unfold S; linarith
  have j : Solves f.u₀ (Ico 0 S) v p :=
    ⟨fun x t ht => by simpa using h.navier_stokes x t ht.1,
      fun x t ht => h.div_free x t ht.1,h.initial_condition,
      h.velocity_smooth.mono (fun _ hx => ⟨hx.1,hx.2.1⟩),
      h.pressure_smooth.mono (fun _ hx => ⟨hx.1,hx.2.1⟩),
      fun t ht => h.isOnePeriodic_velocity t ht.1,fun t ht => h.isOnePeriodic_pressure t ht.1⟩
  let w := Slab.ofSolution f.init (f.pos.trans hs) j
  obtain ⟨B,hB⟩ := Heat.bounded_slab w (t := f.T) ⟨f.pos.le,hs⟩
  obtain ⟨x,t,ht,hx⟩ := f.unbounded B
  have hc : ‖v x t‖ ≤ B := hB x t ⟨ht.1,ht.2.le⟩
  have he : f.v x t = v x t := congrFun (unique_classical g j t ht (ht.2.trans hs)) x
  rw [he] at hx
  exact hx.not_ge hc

theorem unit_failure_of_not_h2 (h : ¬ H2) : UnitFailure := by
  obtain ⟨f⟩ := not_h2_iff_unbounded.mp h
  exact ⟨f.u₀,f.init,incompatible_global f⟩

/-- The outstanding regularity statement concerns only periodic fixed points
with a uniform spatial Lipschitz bound, on a positive time interval. -/
def Reconstruction : Prop :=
  ∀ (a : Space → Space), InitialVelocityConditionPeriodic a →
    ∀ T > (0:ℝ), ∀ u : Path T, actual.P a T u = u →
      (∀ t : Icc (0:ℝ) T, IsOnePeriodic (fun x => u (x,t))) →
      (∃ L ≥ (0:ℝ), ∀ t : Icc (0:ℝ) T, ∀ x y, ‖u (y,t) - u (x,t)‖ ≤ L*‖y-x‖) →
      ∃ v p, Rep u v ∧ Solves a (Ico 0 T) v p

theorem restart_of_reconstruction (reg : Reconstruction) : LocalTheory := by
  refine localTheory ?_ unique_classical
  obtain ⟨δ,hδ,hex⟩ := mild_periodic_exists
  refine ⟨δ,hδ,?_⟩
  intro a ha M hm hM
  have hm' : 0 < M := by linarith
  have ht : 0 < δ/M^2 := by positivity
  obtain ⟨L,hL,_,h⟩ := hex a ha
  obtain ⟨u,_,hfix,hper,hlip⟩ := h M hm hM _ ⟨ht,le_rfl⟩
  obtain ⟨v,p,_,g⟩ := reg a ha _ ht u hfix hper ⟨2*L,by positivity,hlip⟩
  exact ⟨v,p,g⟩

theorem failure_iff (reg : Reconstruction) : ¬ H2 ↔ UnitFailure := by
  refine ⟨unit_failure_of_not_h2,fun h => ?_⟩
  obtain ⟨f,_⟩ := flow_of_failure h (restart_of_reconstruction reg)
  exact not_h2_iff_unbounded.mpr ⟨f⟩

end FirstRecord

#check FirstRecord.unit_failure_of_not_h2
#check FirstRecord.failure_iff
#print axioms FirstRecord.incompatible_global
#print axioms FirstRecord.unit_failure_of_not_h2
#print axioms FirstRecord.restart_of_reconstruction
#print axioms FirstRecord.failure_iff
