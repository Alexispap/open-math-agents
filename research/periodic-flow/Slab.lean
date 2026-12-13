import Conclusion

/-!
# An arbitrary smooth solution, with no speed assumption

These are the slice and stress definitions used in Peak and Duhamel,
without the last field of Peak.Flow. This permits the classical-to-mild
argument to be reused in the proof of uniqueness on short intervals.
-/
namespace Slab
open MeasureTheory Set NavierStokes InnerProductSpace ContDiff
open scoped Laplacian
local notation "E" => EuclideanSpace ℝ (Fin 3)

structure Solution where
  u₀ : E → E
  init : InitialVelocityConditionPeriodic u₀
  T : ℝ
  pos : 0 < T
  v : E → ℝ → E
  p : E → ℝ → ℝ
  eqn : (∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))

def ofFlow (f : Peak.Flow) : Solution := ⟨f.u₀, f.init, f.T, f.pos, f.v, f.p, f.eqn⟩

def ofSolution {a : E → E} {S : ℝ} {v : E → ℝ → E} {p : E → ℝ → ℝ}
    (ha : InitialVelocityConditionPeriodic a) (hS : 0 < S)
    (g : Restart.Solves a (Ico 0 S) v p) : Solution :=
  ⟨a,ha,S,hS,v,p,g.mom,g.div,g.init,g.vel,g.pres,g.per,g.pper⟩

noncomputable def stress (f : Solution) (s : ℝ) (z : E) (i j : Fin 3) : ℝ :=
  f.v z s i * f.v z s j

/-- The kernel sign is included in k. The natural w is the heat evolution
of the solution from time t - r² to time t. -/
def OnFlow (f : Solution) (k : Duhamel.Kernel) : Prop :=
  ∃ L : ℝ, ∀ M : ℝ, 1 ≤ M → ∀ t ∈ Ico 0 f.T,
    (∀ y, ∀ s ∈ Icc 0 t, ‖f.v y s‖ ≤ M) →
    ∀ r ∈ Ioc (0 : ℝ) 1, r^2 ≤ t →
      ∃ w : E → E, (∀ x y, ‖w y - w x‖ ≤ (L*M/r) * ‖y-x‖) ∧
        ∀ y, IntervalIntegrable (fun s => k (t-s) (stress f s) y) volume (t-r^2) t ∧
          f.v y t = w y + ∫ s in (t-r^2)..t, k (t-s) (stress f s) y

theorem stress_measurable (f : Solution) {s : ℝ} (hs : s ∈ Ico 0 f.T) :
    Measurable (stress f s) := by
  have hc : ContinuousOn (fun x : E => f.v x s) univ :=
    f.eqn.2.2.2.1.continuousOn.comp (f := fun x => (x,s))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ _ => ⟨mem_univ _, hs⟩)
  have hc' := continuousOn_univ.mp hc
  have hi (i : Fin 3) : Continuous (fun x => f.v x s i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hc'
  exact (continuous_pi fun i => continuous_pi fun j => (hi i).mul (hi j)).measurable

theorem stress_bound (f : Solution) {s M : ℝ} (z : E) (hv : ‖f.v z s‖ ≤ M) :
    ‖stress f s z‖ ≤ M^2 := by
  have h (i : Fin 3) : ‖f.v z s i‖ ≤ M := (PiLp.norm_apply_le (f.v z s) i).trans hv
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg M)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (sq_nonneg M)).mpr fun j => ?_
  rw [stress, norm_mul, sq]
  exact mul_le_mul (h i) (h j) (norm_nonneg _) ((norm_nonneg _).trans hv)

end Slab
