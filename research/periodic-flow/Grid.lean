import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.ProdSigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A finite rational one-point experiment

The sparse array is scaled by N at input and by N^3 during iteration.
Integer tdiv is truncation towards zero. The observation keeps the sign.
The arithmetic proposition Fails uses the existence of individual choices
instead of the maximum over the finite grid. No continuum limit is asserted.
-/
namespace Grid

abbrev Vec := ℤ × ℤ × ℤ
abbrev Coeff := Vec × Vec
abbrev Data := List (Vec × Coeff)

def width (N : ℕ) := Nat.findGreatest (fun k => (2*k+1)^3 ≤ N) N

def axis (N : ℕ) := (List.range (2*width N+1)).map fun i : ℕ => (i : ℤ) - width N

def box (N : ℕ) : List Vec :=
  let r := axis N
  r ×ˢ (r ×ˢ r)

theorem width_ok {N : ℕ} (hn : 1 ≤ N) : (2*width N+1)^3 ≤ N := by
  exact Nat.findGreatest_spec (P := fun k => (2*k+1)^3 ≤ N) (Nat.zero_le N) (by simpa)

theorem width_max {N k : ℕ} (hk : (2*k+1)^3 ≤ N) : k ≤ width N := by
  have h : k ≤ N := by nlinarith [Nat.zero_le (k^3), Nat.zero_le (k^2)]
  exact Nat.le_findGreatest (P := fun j => (2*j+1)^3 ≤ N) h hk

theorem box_length (N : ℕ) : (box N).length = (2*width N+1)^3 := by
  simp only [box, axis, List.length_product, List.length_map, List.length_range]
  ring

def dot (p v : Vec) : ℤ := p.1*v.1 + p.2.1*v.2.1 + p.2.2*v.2.2
def mass (v : Vec) : ℕ := v.1.natAbs + v.2.1.natAbs + v.2.2.natAbs
def mul (k : ℤ) (v : Vec) : Vec := (k*v.1,k*v.2.1,k*v.2.2)
def conjugate (w : Coeff) : Coeff := (w.1,-w.2)
def get (a : Data) (k : Vec) : Coeff := (a.lookup k).getD 0

/-- All input tests, including no duplicate frequencies and total component budget. -/
def Good (A L N : ℕ) (a : Data) : Prop :=
  1 ≤ N ∧ 1 ≤ L ∧ L ≤ A ∧ (a.map Prod.fst).Nodup ∧
  (a.map (fun x => mass x.2.1 + mass x.2.2)).sum ≤ A*N ∧
  ∀ x ∈ a, x.1 ∈ box N ∧ dot x.1 x.2.1 = 0 ∧ dot x.1 x.2.2 = 0 ∧
    get a (-x.1) = conjugate x.2

instance (A L N : ℕ) (a : Data) : Decidable (Good A L N a) := by
  unfold Good
  infer_instance

/-- The factor -i times (k dot v) w, before Leray projection. -/
def interaction (k : Vec) (v w : Coeff) : Coeff :=
  let x := dot k v.1
  let y := dot k v.2
  (mul x w.2 + mul y w.1, mul y w.2 - mul x w.1)

def stress (a : Data) (k : Vec) : Coeff :=
  (a.map fun x => interaction k x.2 (get a (k-x.1))).sum

def store (N : ℕ) (x d : ℤ) :=
  max (-((N : ℤ)^15)) (min ((N : ℤ)^15) (x.tdiv d))

def rounded (N : ℕ) (v : Vec) (d : ℤ) : Vec :=
  (store N v.1 d,store N v.2.1 d,store N v.2.2 d)

/-- Integer update for the real or imaginary part at one nonzero frequency.
Here r = |k|², s = L N and q = N³. Multiply by r to clear the projection. -/
def projected (N : ℕ) (k : Vec) (s q r : ℤ) (old b : Vec) : Vec :=
  rounded N (mul r (mul (s*q) old + b) - mul (dot k b) k) (r*(s+r)*q)

def forward (L N : ℕ) (a : Data) (k : Vec) : Coeff :=
  let old := get a k
  if k = 0 then (rounded N old.1 1, rounded N old.2 1)
  else
    let b := stress a k
    let f := projected N k ((L : ℤ)*N) ((N : ℤ)^3) (dot k k)
    (f old.1 b.1,f old.2 b.2)

def negative (k : Vec) : Prop :=
  k.1 < 0 ∨ (k.1 = 0 ∧ (k.2.1 < 0 ∨ (k.2.1 = 0 ∧ k.2.2 < 0)))

instance (k : Vec) : Decidable (negative k) := by unfold negative; infer_instance

def update (L N : ℕ) (a : Data) (k : Vec) : Coeff :=
  if negative k then conjugate (forward L N a (-k)) else forward L N a k

def step (L N : ℕ) (a : Data) : Data :=
  ((box N).map fun k => (k,update L N a k)).filter fun x => x.2 != 0

def start (N : ℕ) (a : Data) : Data :=
  a.map fun x => (x.1,mul ((N : ℤ)^2) x.2.1,mul ((N : ℤ)^2) x.2.2)

def run (L N : ℕ) (a : Data) : ℕ → Data
  | 0 => start N a
  | j+1 => step L N (run L N a j)

def readout (a : Data) : ℤ := (a.map fun x => x.2.1.1).sum

noncomputable def sample (L N j : ℕ) (a : Data) : ℝ :=
  (readout (run L N a j) : ℝ) / (N : ℝ)^3

noncomputable def observation (L N : ℕ) (a : Data) : ℝ := sample L N N a

theorem sample_final (L N : ℕ) (a : Data) : sample L N N a = observation L N a := rfl

/-- Unbounded numerical observations at fixed budget and fixed horizon. -/
def Fails : Prop :=
  ∃ A L : ℕ, ∀ R : ℝ, ∃ N : ℕ, ∃ a : Data, Good A L N a ∧ R < |observation L N a|

theorem store_bound (N : ℕ) (x d : ℤ) : |store N x d| ≤ (N : ℤ)^15 := by
  have hp : (0 : ℤ) ≤ (N : ℤ)^15 := by positivity
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem update_bound (L N : ℕ) (a : Data) (k : Vec) :
    |(update L N a k).1.1| ≤ (N : ℤ)^15 := by
  have aux (p : Vec) : |(forward L N a p).1.1| ≤ (N : ℤ)^15 := by
    simp only [forward]
    split <;> exact store_bound _ _ _
  unfold update
  split
  · exact aux (-k)
  · exact aux k

theorem step_bound (L N : ℕ) (hn : 1 ≤ N) (a : Data) :
    |readout (step L N a)| ≤ (N : ℤ)^16 := by
  have hlen : (step L N a).length ≤ N := by
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_map, box_length]
    exact width_ok hn
  have hsum (d : Data) (h : ∀ x ∈ d, |x.2.1.1| ≤ (N : ℤ)^15) :
      |readout d| ≤ (d.length : ℤ)*(N : ℤ)^15 := by
    induction d with
    | nil => simp [readout]
    | cons x xs ih =>
      rw [show readout (x :: xs) = x.2.1.1 + readout xs by simp [readout]]
      refine (abs_add_le _ _).trans ?_
      apply (add_le_add (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))).trans
      rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
  apply (hsum (step L N a) ?_).trans
  · rw [show (N : ℤ)^16 = (N : ℤ)*(N : ℤ)^15 by ring]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by positivity)
  · intro x hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
    exact update_bound _ _ _ _

theorem observation_bound (L N : ℕ) (hn : 1 ≤ N) (a : Data) :
    |observation L N a| ≤ (N : ℝ)^13 := by
  cases N with
  | zero => omega
  | succ n =>
    rw [observation, sample, run, abs_div, abs_of_nonneg (by positivity : 0 ≤ (↑(n+1) : ℝ)^3),
      div_le_iff₀ (by positivity), ← Int.cast_abs, ← pow_add]
    exact_mod_cast step_bound L (n+1) hn (run L (n+1) a n)

theorem tail (h : Fails) :
    ∃ A L : ℕ, ∀ R : ℝ, ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧
      ∃ a : Data, Good A L N a ∧ R < |observation L N a| := by
  obtain ⟨A,L,g⟩ := h
  refine ⟨A,L,fun R M => ?_⟩
  obtain ⟨N,a,ha,ht⟩ := g (max R ((M : ℝ)^13))
  refine ⟨N,?_,a,ha,(le_max_left _ _).trans_lt ht⟩
  by_contra! hlt
  exact ht.not_ge ((observation_bound _ _ ha.1 _).trans
    ((pow_le_pow_left₀ (by positivity) (show (N : ℝ) ≤ M by exact_mod_cast hlt.le) 13).trans
      (le_max_right _ _)))

/-- For verification of any supplied schedule, it suffices to compare integers. -/
theorem threshold {L N : ℕ} (hn : 1 ≤ N) (a : Data) (m : ℕ) :
    (m : ℝ) < |observation L N a| ↔
      (m : ℤ) * (N : ℤ)^3 < |readout (run L N a N)| := by
  have h : 0 < (N : ℝ)^3 := by positivity
  rw [observation, sample, abs_div, abs_of_pos h, lt_div_iff₀ h, ← Int.cast_abs]
  exact_mod_cast Iff.rfl

theorem fails_iff_integer : Fails ↔
    ∃ A L : ℕ, ∀ m : ℕ, ∃ N : ℕ, ∃ a : Data, Good A L N a ∧
      (m : ℤ) * (N : ℤ)^3 < |readout (run L N a N)| := by
  constructor
  · rintro ⟨A,L,f⟩
    refine ⟨A,L,fun m => ?_⟩
    obtain ⟨N,a,ha,g⟩ := f m
    exact ⟨N,a,ha,(threshold ha.1 a m).mp g⟩
  · rintro ⟨A,L,f⟩
    refine ⟨A,L,fun R => ?_⟩
    obtain ⟨m,hm⟩ := exists_nat_gt R
    obtain ⟨N,a,ha,g⟩ := f m
    exact ⟨N,a,ha,hm.trans ((threshold ha.1 a m).mpr g)⟩

end Grid
#print axioms Grid.fails_iff_integer
#print axioms Grid.width_ok
#print axioms Grid.width_max
#print axioms Grid.observation_bound
#print axioms Grid.tail

namespace Grid
/-- The nonzero interactions among three transverse waves in Point.md. -/
def cyclic27 : Data :=
  [((0,1,0),(324,0,0),0), ((0,-1,0),(324,0,0),0),
   ((0,0,1),(0,432,0),0), ((0,0,-1),(0,432,0),0),
   ((1,0,0),(0,0,540),0), ((-1,0,0),(0,0,540),0)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cyclic27_check : Good 96 16 27 cyclic27 ∧
    update 16 27 (start 27 cyclic27) (1,0,1) = (0,(0,-14512,0)) ∧
    update 16 27 (start 27 cyclic27) (0,-1,-1) = (0,(8707,0,0)) ∧
    update 16 27 (start 27 cyclic27) (1,-1,0) = (0,(0,0,-10884)) := by
  decide +kernel

/- Executable integer arithmetic smoke test. Not part of the proof. -/
#eval readout (run 16 27 cyclic27 27) -- 266922 = 27 × 9886

end Grid
#print axioms Grid.cyclic27_check
