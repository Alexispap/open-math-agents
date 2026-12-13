import H2Inputs

/-!
# Periodic unforced breakdown and the first-record condition in PR 278281

This file proves implications. No numerical data or similarity profile is assumed
by the environment. The two analytical inputs H1 are separate arguments.
See inputs.py for exact source revisions and the Lean 4.27 port of the declarations.

For related comparisons see BlowupZoo, NavierStokes/Unforced/Clay.lean,
and OpenAI, NavierStokes/ComparatorBridge.lean. Here we compare the coordinate
definitions directly, without passing through a third solution concept.

Credit: @Alexispap (AI-assisted).
-/

namespace FirstRecordBridge

open Breakdown NavierStokes InnerProductSpace Set ContDiff
open scoped Laplacian RealInnerProductSpace

theorem divergence_eq (w : Space → Space) (x : Space) :
    divergenceAt w x = divergence w x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  symm
  refine (LinearMap.trace_eq_matrix_trace ℝ e.toBasis (fderiv ℝ w x).toLinearMap).trans ?_
  unfold Matrix.trace divergenceAt
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rw [e.coe_toBasis_repr_apply, e.coe_toBasis]
  simp only [e, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVector,
    ContinuousLinearMap.coe_coe]

theorem laplace_eq (w : Space → Space) (x : Space) :
    sumSecondPartialsAt w x = Δ w x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [sumSecondPartialsAt, EuclideanSpace.basisFun_apply, unitVector]

theorem gradient_eq (q : Space → ℝ) (x : Space) (hq : DifferentiableAt ℝ q x) :
    gradientAt q x = gradient q x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  refine Eq.trans ?_ (e.sum_repr (gradient q x))
  unfold gradientAt
  apply Finset.sum_congr rfl
  intro i _
  rw [OrthonormalBasis.repr_apply_apply, inner_gradient_right hq]
  simp only [e, EuclideanSpace.basisFun_apply, unitVector, starRingEnd_apply, star_trivial]

/-- Space-time swap and restriction from t ≥ 0 to t > 0. No inverse conversion
is asserted. In particular the target does not ask for periodic pressure. -/
theorem toSmooth {ν : ℝ} {a : Space → Space} {v : Space → ℝ → Space} {p : Space → ℝ → ℝ}
    (h : NavierStokesExistenceAndSmoothnessPeriodic ν a 0 v p) :
    IsSmoothSolution ν a (fun t x => v x t) (fun t x => p x t) where
  smooth_velocity := h.velocity_smooth.comp
    (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hz => ⟨hz.2, hz.1⟩)
  smooth_pressure := h.pressure_smooth.comp
    (contDiff_snd.prodMk contDiff_fst).contDiffOn (fun _ hz => ⟨hz.2, hz.1⟩)
  initial := h.initial_condition
  incompressible t ht x := (divergence_eq _ _).trans (h.div_free x t ht.le)
  momentum t ht x := by
    have hc : ContDiffOn ℝ ∞ (fun y => p y t) univ :=
      h.pressure_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ _ => ⟨mem_univ _, ht.le⟩)
    have hd := ((contDiffOn_univ.mp hc).differentiable (by simp)) x
    have hm := h.navier_stokes x t ht.le
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)] at hm
    rw [laplace_eq, gradient_eq _ _ hd]
    simpa only [advectionAt, Pi.zero_apply, add_zero] using hm

/-- Only the unit-viscosity instance is needed. -/
def UnitFailure : Prop :=
  ∃ a : Space → Space, InitialVelocityConditionPeriodic a ∧
    ¬ ∃ v p, NavierStokesExistenceAndSmoothnessPeriodic 1 a 0 v p

theorem unitFailure (hb : BreakdownOnTorus) : UnitFailure := by
  obtain ⟨a,hs,hper,hd,hbad⟩ := hb 1 zero_lt_one
  refine ⟨a, ⟨⟨fun x => (divergence_eq a x).symm.trans (hd x), hs⟩,
    fun x i => hper i x⟩, ?_⟩
  rintro ⟨v,p,h⟩
  exact hbad ⟨_, _, toSmooth h, fun t ht i x => h.isOnePeriodic_velocity t ht x i⟩

abbrev Alternative := OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H1
abbrev BoundedSpeed := OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H2
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

/-- Unconditional reverse implication. A level above the bound has no first hit. -/
theorem records_of_bounded (hb : BoundedSpeed) : H2 := by
  intro a ha T hT v p h ε _ B
  obtain ⟨K,hK⟩ := hb a ha T hT v p h
  refine ⟨max B K + 1, by linarith [le_max_left B K], ?_⟩
  rintro t ht _ ⟨x,hx⟩
  have := hK x t ht
  linarith [le_max_right B K]

theorem records_iff_bounded (step : H1) : H2 ↔ BoundedSpeed :=
  ⟨fun hr => main step hr OMA.solution, records_of_bounded⟩

theorem not_bounded (failure : UnitFailure) (alt : Alternative) : ¬ BoundedSpeed := by
  obtain ⟨a,ha,fail⟩ := failure
  rcases alt a ha with h | ⟨T,hT,v,p,slab,unbounded⟩
  · exact (fail h).elim
  intro hb
  obtain ⟨K,hK⟩ := hb a ha T hT v p slab
  obtain ⟨x,t,ht,hx⟩ := unbounded K
  exact hx.not_ge (hK x t ht)

/-- This is a conditional implication, not a proof of any of its premises. -/
theorem not_records (hb : BreakdownOnTorus) (alt : Alternative) (step : H1) : ¬ H2 :=
  fun hr => not_bounded (unitFailure hb) alt ((records_iff_bounded step).mp hr)

end FirstRecordBridge

#print axioms FirstRecordBridge.toSmooth
#print axioms FirstRecordBridge.unitFailure
#print axioms FirstRecordBridge.records_of_bounded
#print axioms FirstRecordBridge.records_iff_bounded
#print axioms FirstRecordBridge.not_bounded
#print axioms FirstRecordBridge.not_records
