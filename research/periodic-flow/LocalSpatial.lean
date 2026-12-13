import LocalTranslation
import LocalSmooth

/-!
# Unconditional short-time periodic mild existence with all spatial derivatives

The C∞ assertion is in the norm of bounded continuous space-time fields.
It includes spatial smoothness all the way to both time endpoints.
Time regularity, pressure recovery, and the classical PDE are separate.
-/

namespace LocalSlab

open Breakdown NavierStokes Restart Set
open scoped ContDiff

noncomputable section

variable {T C M : ℝ} {a : Space → Space} {u : Path T}

/-- Smooth spatial translation orbit, in the uniform norm on space-time. -/
structure SpatiallySmooth (u : Path T) : Prop where
  per : ∀ t : Icc (0:ℝ) T, IsOnePeriodic (fun x => u (x,t))
  orbit : ContDiff ℝ ∞ (shift u)

theorem SpatiallySmooth.slice (hu : SpatiallySmooth u) (t : Icc (0:ℝ) T) :
    ContDiff ℝ ∞ (fun x => u (x,t)) := by
  let eval : Path T →L[ℝ] Space := BoundedContinuousFunction.evalCLM ℝ (0,t)
  have he : (fun x => u (x,t)) = eval ∘ shift u := by
    funext x
    change u (x,t) = u (0+x,t)
    rw [zero_add]
  rw [he]
  exact eval.contDiff.comp hu.orbit

theorem smooth_slab (ha : InitialVelocityConditionPeriodic a) (hc : 0 < C) (hC : SpatialBound C)
    (hm : 1 ≤ M) (hM : ∀ x, ‖a x‖ ≤ M) (ht : 0 < T) (hs : T ≤ lifespan C (2*M)) :
    ∃ u : Path T, ‖u‖ ≤ 2*M ∧ actual.P a T u = u ∧ SpatiallySmooth u := by
  have hm' : 0 < M := by linarith
  have hs' : T ≤ lifespan C M := hs.trans (by
    unfold lifespan
    gcongr
    linarith)
  obtain ⟨u,hu,hf⟩ := fixed actual ha hc hC hm hM ht hs'
  refine ⟨u,hu,hf,periodic ha hc hC hm' ht hs' hu hf,?_⟩
  exact smooth_shift ha hc hC (by positivity) ht hs (by linarith) hf (smooth_free ha ht.le)

/-- No PDE existence, uniqueness, continuation, or regularity hypotheses. -/
theorem mild_smooth_exists :
    ∃ δ > (0:ℝ), ∀ (a : Space → Space), InitialVelocityConditionPeriodic a →
      ∀ M : ℝ, 1 ≤ M → (∀ x, ‖a x‖ ≤ M) → ∀ T ∈ Ioc (0:ℝ) (δ/M^2),
        ∃ u : Path T, ‖u‖ ≤ 2*M ∧ actual.P a T u = u ∧ SpatiallySmooth u := by
  obtain ⟨C,hc,hC⟩ := positive_spatial
  refine ⟨(1/(32*C))^2, by positivity, ?_⟩
  intro a ha M hm hM T ht
  apply smooth_slab ha hc hC hm hM ht.1
  apply ht.2.trans_eq
  unfold lifespan
  rw [← div_pow,div_div]
  congr 2
  ring

/-- Remaining classical lift. Spatial regularity and periodicity are given. -/
def Bootstrap : Prop :=
  ∀ (a : Space → Space), InitialVelocityConditionPeriodic a →
    ∀ T > (0:ℝ), ∀ u : Path T, actual.P a T u = u → SpatiallySmooth u →
      ∃ v p, Rep u v ∧ Solves a (Ico 0 T) v p

theorem short_of_bootstrap (h : Bootstrap) : Short := by
  obtain ⟨δ,hδ,make⟩ := mild_smooth_exists
  refine ⟨δ,hδ,?_⟩
  intro a ha M hm hM
  have hp : 0 < M := by linarith
  have ht : 0 < δ/M^2 := by positivity
  obtain ⟨u,_,hf,hs⟩ := make a ha M hm hM _ ⟨ht,le_rfl⟩
  obtain ⟨v,p,_,g⟩ := h a ha _ ht u hf hs
  exact ⟨v,p,g⟩

theorem of_bootstrap (h : Bootstrap) (hr : Represents actual) : LocalTheory :=
  localTheory (short_of_bootstrap h) (unique actual hr)

#print axioms SpatiallySmooth.slice
#print axioms mild_smooth_exists
#print axioms short_of_bootstrap
#print axioms of_bootstrap

end
end LocalSlab
