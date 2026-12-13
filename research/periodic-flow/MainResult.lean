import Obstruction
import FirstDifference
import LocalSpatial

/-!
# What remains of the proposed refutation

The first-record H1, the equivalence of the two H2 criteria, the obstruction
to global existence and the spatially smooth mild fixed point are all
unconditional. Bootstrap and a torus counterexample are inputs below.
-/
namespace FirstRecord

open Breakdown NavierStokes Restart FirstRecordConclusion FirstRecordBridge LocalSlab
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

theorem restart_from_spatial (lift : Bootstrap) : LocalTheory :=
  of_bootstrap lift represents

theorem iff_failure (lift : Bootstrap) : ¬ H2 ↔ UnitFailure := by
  refine ⟨unit_failure_of_not_h2,fun h => ?_⟩
  obtain ⟨f,_⟩ := flow_of_failure h (restart_from_spatial lift)
  exact not_h2_iff_unbounded.mpr ⟨f⟩

theorem from_breakdown (lift : Bootstrap) (failure : BreakdownOnTorus) : ¬ H2 :=
  (iff_failure lift).mpr (unitFailure failure)

end FirstRecord

#check FirstDifference.first_record_H1
#check FirstRecord.h2_iff_bounded
#check FirstRecord.not_h2_iff_unbounded
#check LocalSlab.mild_smooth_exists
#print LocalSlab.Bootstrap
#check FirstRecord.from_breakdown
#print axioms FirstRecord.restart_from_spatial
#print axioms FirstRecord.iff_failure
#print axioms FirstRecord.from_breakdown
