import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
The reverse-order finite composition argument from Pulses.md, Section 2.
The state space X may itself be a space of continuous parameter families.
Flow and Packet are abstract. The PDE, continuity, one-oscillation lemma
and norm estimates are inputs or separate paper arguments.
-/

open Set

namespace InitialPulses

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X]

/-- Endpoints reachable after a fixed time in an open target. -/
def pre (Flow : ℝ → X → X → Prop) (t : ℝ) (U : Set X) : Set X :=
  {x | ∃ y ∈ U, Flow t x y}

/-- An impulse d can be approximated about any fixed background in arbitrarily
short positive time, with the input packet beyond an arbitrary cutoff K. -/
def One (Flow : ℝ → X → X → Prop) (Packet : ℕ → ℕ → X → Prop) (d : X) : Prop :=
  ∀ (f : X) (U : Set X), IsOpen U → f + d ∈ U →
  ∀ (K : ℕ) (τ : ℝ), 0 < τ →
  ∃ (L : ℕ) (h : X) (t : ℝ), K < L ∧ Packet K L h ∧
    0 < t ∧ t < τ ∧ f + h ∈ pre Flow t U

/-- A sum of exactly n packets in successively higher bands above K. -/
inductive Bands (Packet : ℕ → ℕ → X → Prop) (K : ℕ) : ℕ → ℕ → X → Prop
  | empty : Bands Packet K 0 K 0
  | next {n L M : ℕ} {h p : X} : Bands Packet K n L h → L < M → Packet L M p →
      Bands Packet K (n+1) M (h+p)

theorem compose (Flow : ℝ → X → X → Prop)
    (Packet : ℕ → ℕ → X → Prop)
    (start : ∀ x, Flow 0 x x)
    (chain : ∀ {s t : ℝ} {x y z : X}, 0 ≤ s → 0 ≤ t →
        Flow s x y → Flow t y z → Flow (s+t) x z)
    (stable : ∀ {s : ℝ} {U : Set X}, 0 ≤ s → IsOpen U → IsOpen (pre Flow s U))
    (ds : List X) (all : ∀ d ∈ ds, One Flow Packet d)
    (f : X) (U : Set X) (op : IsOpen U) (target : f + ds.sum ∈ U)
    (K : ℕ) (τ : ℝ) (time : 0 < τ) :
    ∃ (L : ℕ) (h : X) (t : ℝ), Bands Packet K ds.length L h ∧
      0 ≤ t ∧ t < τ ∧ (ds ≠ [] → 0 < t) ∧ f + h ∈ pre Flow t U := by
  induction ds generalizing f τ with
  | nil =>
      refine ⟨K, 0, 0, .empty, le_rfl, time, by simp, ?_⟩
      exact ⟨f+0, by simpa using target, start _⟩
  | cons d ds ih =>
      have tail : ∀ a ∈ ds, One Flow Packet a :=
        fun a ha => all a (List.mem_cons_of_mem _ ha)
      have ht : f + d + ds.sum ∈ U := by
        simpa [List.sum_cons, add_assoc] using target
      obtain ⟨L,h,t,hband,ht0,ht1,_,hre⟩ :=
        ih tail (f+d) ht (τ/2) (by linarith)
      have back : f + h + d ∈ pre Flow t U := by
        rw [add_right_comm f h d]
        exact hre
      obtain ⟨M,p,s,hLM,hp,hs0,hs1,x,hx,hsx⟩ :=
        all d (by simp) (f+h) (pre Flow t U) (stable ht0 op) back L (τ/2) (by linarith)
      obtain ⟨z,hz,hxz⟩ := hx
      refine ⟨M,h+p,s+t, .next hband hLM hp, by linarith, by linarith, ?_, ?_⟩
      · intro _
        linarith
      · exact ⟨z,hz,chain hs0.le ht0 (by rw [← add_assoc]; exact hsx) hxz⟩

/-- The modulation identity used to prescribe signed coefficients. -/
theorem squares (c x y : ℝ) (h : x^2+y^2=1) :
    ((c+x)^2+y^2)/2 = c*x + (1+c^2)/2 := by
  linarith

#print axioms compose
#print axioms squares
end InitialPulses
