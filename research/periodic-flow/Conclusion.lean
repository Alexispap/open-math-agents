import Spatial
import Duhamel
import Restart

/-!
# What the unforced torus breakdown statement implies about H2

The spatial kernel estimate uses the actual CertTorus proofs assembled by
inputs.py. No certificate, blow-up or classical local theory is postulated
as an axiom. Inspect the types at the end for the precise remaining premises.
-/

namespace FirstRecordConclusion

open Breakdown Breakdown.FarField FirstRecordBridge Restart
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

/-- The nonlinearity enters the mild equation with a minus sign. -/
noncomputable def signedKernel : Duhamel.Kernel :=
  fun τ F y => -kernelConv τ F y

theorem spatial : Duhamel.KernelConvSup signedKernel := by
  have hm := Breakdown.FarField.Internal.lerayKernel_measurable_all
  have h := kernelConvSup_of_l1
    (kernelL1Bound_of_bound (lerayKernelBound_of_heatKernelBounds heatKernelBounds_holds) hm) hm
  obtain ⟨C,hC⟩ := h
  refine ⟨C, fun τ ht F hf A ha y => ?_⟩
  rw [signedKernel, norm_neg]
  exact hC τ ht F hf A ha y

/-- No assumption about all other initial fields or any restart theorem. -/
theorem one_trajectory (f : Peak.Flow) (formula : Duhamel.OnFlow f signedKernel) : ¬ H2 :=
  Duhamel.not_h2 f signedKernel spatial formula

/-- The representation is needed only on the witness at a finite endpoint. -/
def MildAtFiniteEnd : Prop :=
  ∀ f : Peak.Flow, (∃ δ > (0 : ℝ), ∀ t ∈ Set.Ico 0 f.T, ∀ M : ℝ,
      1 ≤ M → (∀ x, ‖f.v x t‖ ≤ M) → δ ≤ M^2 * (f.T - t)) →
    Duhamel.OnFlow f signedKernel

/-- Conditional only. In particular BreakdownOnTorus is an input. -/
theorem not_first_record_H2 (breakdown : BreakdownOnTorus)
    (localData : LocalTheory) (mild : MildAtFiniteEnd) : ¬ H2 := by
  obtain ⟨f,δ,hδ,rate⟩ := flow_of_failure (unitFailure breakdown) localData
  exact one_trajectory f (mild f ⟨δ,hδ,rate⟩)

/-- The converse direction of the bounded-speed criterion does not need
a profile, a breakdown event, or local existence. -/
theorem exact_criterion (mild : ∀ f : Peak.Flow, Duhamel.OnFlow f signedKernel) :
    H2 ↔ BoundedSpeed := by
  refine ⟨?_, records_of_bounded⟩
  intro hr a ha T hT v p eqn
  by_contra! unbounded
  let f : Peak.Flow := ⟨a,ha,T,hT,v,p,eqn,unbounded⟩
  exact one_trajectory f (mild f) hr

/-- A refutation can never be obtained merely from large but bounded smooth
solutions. It yields a single unbounded admissible solution, unconditionally. -/
theorem witness_of_refutation (h : ¬ H2) : Nonempty Peak.Flow := by
  by_contra none
  apply h
  apply records_of_bounded
  intro a ha T hT v p eqn
  by_contra! unbounded
  exact none ⟨⟨a,ha,T,hT,v,p,eqn,unbounded⟩⟩

theorem refutation_iff_flow (mild : ∀ f : Peak.Flow, Duhamel.OnFlow f signedKernel) :
    ¬ H2 ↔ Nonempty Peak.Flow :=
  ⟨witness_of_refutation, fun ⟨f⟩ => one_trajectory f (mild f)⟩

end FirstRecordConclusion

#check FirstRecordConclusion.one_trajectory
#check FirstRecordConclusion.not_first_record_H2
#check FirstRecordConclusion.exact_criterion
#print axioms FirstRecordConclusion.spatial
#print axioms FirstRecordConclusion.one_trajectory
#print axioms FirstRecordConclusion.not_first_record_H2
#print axioms FirstRecordConclusion.exact_criterion
#print axioms FirstRecordConclusion.witness_of_refutation
#print axioms FirstRecordConclusion.refutation_iff_flow
