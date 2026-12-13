import LocalSpatial

/-!
# All iterated spatial derivatives remain continuous up to the endpoints

Differentiate the spatial translation orbit, then evaluate at any point.
This argument gives joint continuity and uniform bounds for each derivative.
-/

namespace LocalSlab

open Breakdown NavierStokes Set
open scoped ContDiff

noncomputable section

variable {T : ℝ} {u : Path T}

/-- Directional spatial derivative as a single bounded continuous path. -/
def direction (u : Path T) (e : Space) : Path T := fderiv ℝ (shift u) 0 e

lemma orbit_deriv_eval (hu : SpatiallySmooth u) (x e : Space) (p : Domain T) :
    fderiv ℝ (shift u) x e p = fderiv ℝ (fun y => u (y,p.2)) (p.1+x) e := by
  let eval : Path T →L[ℝ] Space := BoundedContinuousFunction.evalCLM ℝ p
  have hd := eval.hasFDerivAt.comp x ((hu.orbit.differentiable (by simp)) x).hasFDerivAt
  have hs := (((hu.slice p.2).differentiable (by simp)) (p.1+x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_add p.1)
  change HasFDerivAt (fun z => u (p.1+z,p.2)) _ x at hd hs
  exact congrArg (fun l : Space →L[ℝ] Space => l e) (hd.unique hs)

lemma direction_eval (hu : SpatiallySmooth u) (e x : Space) (t : Icc (0:ℝ) T) :
    direction u e (x,t) = fderiv ℝ (fun y => u (y,t)) x e := by
  simpa only [direction, add_zero] using orbit_deriv_eval hu 0 e (x,t)

theorem SpatiallySmooth.direction (hu : SpatiallySmooth u) (e : Space) :
    SpatiallySmooth (LocalSlab.direction u e) := by
  constructor
  · intro t x i
    have hd : PeriodicData (fun y => u (y,t)) := ⟨hu.slice t,hu.per t⟩
    simp only [direction_eval hu,hd.deriv.period x i]
  · have he : shift (LocalSlab.direction u e) = fun h => fderiv ℝ (shift u) h e := by
      funext h
      apply BoundedContinuousFunction.ext
      intro p
      rw [shift_apply,direction_eval hu,orbit_deriv_eval hu]
    rw [he]
    exact (hu.orbit.fderiv_right (by simp)).clm_apply contDiff_const

def iterateDir (u : Path T) : List Space → Path T
  | [] => u
  | e :: es => direction (iterateDir u es) e

def spatialDerivative (a : Space → Space) : List Space → Space → Space
  | [] => a
  | e :: es => fun x => fderiv ℝ (spatialDerivative a es) x e

theorem SpatiallySmooth.iterate (hu : SpatiallySmooth u) (es : List Space) :
    SpatiallySmooth (iterateDir u es) := by
  induction es with
  | nil => exact hu
  | cons e _ ih => exact ih.direction e

lemma iterateDir_eval (hu : SpatiallySmooth u) (es : List Space) (x : Space)
    (t : Icc (0:ℝ) T) :
    iterateDir u es (x,t) = spatialDerivative (fun y => u (y,t)) es x := by
  induction es generalizing x with
  | nil => rfl
  | cons e es ih =>
    rw [iterateDir, direction_eval (hu.iterate es),spatialDerivative]
    simp_rw [ih]

theorem SpatiallySmooth.derivatives (hu : SpatiallySmooth u) (es : List Space) :
    Continuous (fun p : Domain T => spatialDerivative (fun y => u (y,p.2)) es p.1) ∧
      ∃ K : ℝ, ∀ t : Icc (0:ℝ) T, ∀ x : Space, ‖spatialDerivative (fun y => u (y,t)) es x‖ ≤ K := by
  simp_rw [← iterateDir_eval hu]
  exact ⟨(iterateDir u es).continuous, ‖iterateDir u es‖, fun t x =>
    (iterateDir u es).norm_coe_le_norm (x,t)⟩

#print axioms direction_eval
#print axioms SpatiallySmooth.direction
#print axioms SpatiallySmooth.derivatives

end
end LocalSlab
