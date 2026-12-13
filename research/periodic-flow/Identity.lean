import Transfer
import MildHeat

/-!
# Unconditional short-time integral formula for a smooth periodic flow
-/
namespace Pressure
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open InnerProductSpace Mild
noncomputable section

theorem test (f : Slab.Solution) : PoissonTest f := by
  intro s hs y i a ha
  have hd := (π₃ i).hasFDerivAt.comp_hasDerivAt a
    (heat_deriv (sp_p f ⟨hs.1.le,hs.2⟩) ha y)
  exact hd.congr_deriv (transfer f hs ha y i)

theorem identity (f : Slab.Solution) : PressurePair f := pair f (test f)

theorem derivative (f : Slab.Solution) : BackwardDerivative f :=
  backward_of_projection f (projected f (identity f))

theorem formula (f : Slab.Solution) : Slab.OnFlow f FirstRecordConclusion.signedKernel :=
  onFlow f (identity f) (Heat.endLimits f)

/-- From time zero, with no restriction on the length of the regular slab. -/
theorem from_zero (f : Slab.Solution) {t : ℝ} (ht : t ∈ Ioo 0 f.T) (y : Space) :
    f.v y t = heat t f.u₀ y + ∫ s in (0:ℝ)..t, flux f t y s := by
  have ht' : t ∈ Ico 0 f.T := ⟨ht.1.le, ht.2⟩
  obtain ⟨B,hB⟩ := Heat.bounded_slab f ht'
  have hI := integrable_flux (derivative f) ht' (r := √t) (sq_sqrt ht.1.le).le hB y
  rw [sq_sqrt ht.1.le, sub_self] at hI
  obtain ⟨h₁,h₂⟩ := Heat.endLimits f t ht' y 0 ⟨le_rfl,ht.1⟩
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht.1
    (fun s hs => derivative f t ht' y s hs) hI h₁ h₂
  have he : path f t y 0 = heat t f.u₀ y := by
    unfold path
    rw [sub_zero, show (f.v · 0) = f.u₀ from funext f.eqn.2.2.1]
  rw [he] at hh
  exact sub_eq_iff_eq_add'.mp hh.symm

end
end Pressure

#print axioms Pressure.identity
#print axioms Pressure.formula
#print axioms Pressure.from_zero
