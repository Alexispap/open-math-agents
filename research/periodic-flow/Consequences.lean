import Identity
import LocalMap

/-!
# Unconditional equivalences for the exact first-record H2

Neither equivalence assumes local existence, global smoothness, a similarity
profile or a pressure estimate. The final breakdown implication still needs
a witness of failure and classical regularity for the local mild solution.
-/

namespace FirstRecord

open Breakdown NavierStokes Restart FirstRecordConclusion FirstRecordBridge LocalSlab
open Set MeasureTheory
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

theorem on_every_flow (f : Peak.Flow) : Duhamel.OnFlow f signedKernel :=
  Pressure.formula (Slab.ofFlow f)

theorem mild_at_finite_end : MildAtFiniteEnd := fun f _ => on_every_flow f

/-- The first-record and bounded-speed conditions are equivalent. -/
theorem h2_iff_bounded : H2 ↔ BoundedSpeed := exact_criterion on_every_flow

/-- A refutation is precisely an unbounded smooth trajectory. -/
theorem not_h2_iff_unbounded : ¬ H2 ↔ Nonempty Peak.Flow :=
  refutation_iff_flow on_every_flow

/-- Every classical solution on an open-ended slab is a fixed point on
each shorter closed slab. The pressure can have arbitrary spatial mean. -/
theorem represents : Represents actual := by
  intro a S v p g T ht u hu
  have hs := ht.1.trans ht.2
  have ha := initial g hs
  let f := Slab.ofSolution ha hs g
  apply BoundedContinuousFunction.ext
  rintro ⟨x,t⟩
  rw [hu x t]
  rcases t.2.1.eq_or_lt with hz | hp
  · rw [on_zero ha u x t hz.symm, ← hz, g.init]
  rw [on_pos ha u x t hp]
  have he := Pressure.from_zero f (t := t.val) ⟨hp,t.2.2.trans_lt ht.2⟩ x
  change v x t.val = Mild.heat t.val a x + _ at he
  rw [he]
  apply congrArg (Mild.heat t.val a x + ·)
  apply intervalIntegral.integral_congr
  intro s h
  rw [uIcc_of_le hp.le] at h
  have hst : s ∈ Icc (0:ℝ) T := ⟨h.1,h.2.trans t.2.2⟩
  have hv (z : Space) : val u s z = v z s := by
    rw [val, dif_pos hst]
    exact hu z ⟨s,hst⟩
  simp_rw [hv]
  rfl

theorem unique_classical : Unique := LocalSlab.unique actual represents

theorem restart (regularity : Regularizes actual) : LocalTheory :=
  of_actual regularity represents

theorem conditional_refutation (breakdown : BreakdownOnTorus)
    (regularity : Regularizes actual) : ¬ H2 :=
  not_first_record_H2 breakdown (restart regularity) mild_at_finite_end

end FirstRecord

#check FirstRecord.h2_iff_bounded
#check FirstRecord.not_h2_iff_unbounded
#check FirstRecord.conditional_refutation
#print axioms FirstRecord.mild_at_finite_end
#print axioms FirstRecord.h2_iff_bounded
#print axioms FirstRecord.not_h2_iff_unbounded
#print axioms FirstRecord.represents
#print axioms FirstRecord.unique_classical
#print axioms FirstRecord.restart
#print axioms FirstRecord.conditional_refutation
