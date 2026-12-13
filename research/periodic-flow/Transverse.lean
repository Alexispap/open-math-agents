import Grid

/-!
# Two transverse perturbation tests for the one-point experiment

The statements refer to Grid's exact integer iteration. They include both
budget tests and the zero initial mean. The real output gaps can be replaced
by comparisons of integers. Their relation to the continuum equations in
Transverse.md is separate. Neither infinite test is assumed or proved here.
-/
namespace Transverse
open Grid

/-- Only the frequency zero is changed. The entries in a are scaled by N. -/
def shift (a : Data) (d : ℕ) : Data :=
  (0,(0,(d : ℤ),0),0) :: (a.filter fun x => x.1 != 0)

def Admissible (A L N d : ℕ) (a : Data) : Prop :=
  1 ≤ d ∧ Good A L N a ∧ get a 0 = 0 ∧ Good A L N (shift a d)

instance (A L N d : ℕ) (a : Data) : Decidable (Admissible A L N d a) := by
  unfold Admissible
  infer_instance

def numerator (L N d : ℕ) (a : Data) : ℤ :=
  |readout (run L N (shift a d) N) - readout (run L N a N)|

noncomputable def gap (L N d : ℕ) (a : Data) : ℝ :=
  |observation L N (shift a d) - observation L N a|

def Fixed : Prop :=
  ∃ A L : ℕ, ∀ M : ℕ, 1 ≤ M → ∃ N d : ℕ, ∃ a : Data,
    Admissible A L N d a ∧ M*d ≤ N ∧ 1 ≤ gap L N d a

def Unit : Prop :=
  ∃ A L : ℕ, ∀ R : ℝ, 0 < R → ∃ B : ℕ, ∀ N : ℕ, B ≤ N → ∃ a : Data,
    Admissible A L N 1 a ∧ R < (N : ℝ) * gap L N 1 a

def UnitOften : Prop :=
  ∃ A L : ℕ, ∀ R : ℝ, 0 < R → ∀ B : ℕ, ∃ N : ℕ, B ≤ N ∧ ∃ a : Data,
    Admissible A L N 1 a ∧ R < (N : ℝ) * gap L N 1 a

def Uniform : Prop :=
  ∀ A L : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N d : ℕ, ∀ a : Data, Admissible A L N d a →
    gap L N d a ≤ C * ((d : ℝ)+1) / N

theorem gap_eq (L N d : ℕ) (a : Data) :
    gap L N d a = (numerator L N d a : ℝ) / (N : ℝ)^3 := by
  rw [gap,observation,observation,sample,sample,← sub_div,abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)^3),numerator,Int.cast_abs,Int.cast_sub]

theorem fixed_threshold {N : ℕ} (hn : 1 ≤ N) (L d : ℕ) (a : Data) :
    1 ≤ gap L N d a ↔ (N : ℤ)^3 ≤ numerator L N d a := by
  rw [gap_eq, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast Iff.rfl

theorem unit_threshold {N : ℕ} (hn : 1 ≤ N) (L m : ℕ) (a : Data) :
    (m : ℝ) < (N : ℝ) * gap L N 1 a ↔
      (m : ℤ) * (N : ℤ)^2 < numerator L N 1 a := by
  have hp : 0 < (N : ℝ) := by positivity
  rw [gap_eq,← mul_div_assoc,lt_div_iff₀ (by positivity),
    show (m : ℝ) * (N : ℝ)^3 = (N : ℝ) * ((m : ℝ)*(N : ℝ)^2) by ring,
    mul_lt_mul_iff_right₀ hp]
  exact_mod_cast Iff.rfl

theorem fixed_iff_integer : Fixed ↔
    ∃ A L : ℕ, ∀ M : ℕ, 1 ≤ M → ∃ N d : ℕ, ∃ a : Data,
      Admissible A L N d a ∧ M*d ≤ N ∧ (N : ℤ)^3 ≤ numerator L N d a := by
  constructor
  · rintro ⟨A,L,f⟩
    refine ⟨A,L,fun M hm => ?_⟩
    obtain ⟨N,d,a,ha,hd,h⟩ := f M hm
    exact ⟨N,d,a,ha,hd,(fixed_threshold ha.2.1.1 L d a).mp h⟩
  · rintro ⟨A,L,f⟩
    refine ⟨A,L,fun M hm => ?_⟩
    obtain ⟨N,d,a,ha,hd,h⟩ := f M hm
    exact ⟨N,d,a,ha,hd,(fixed_threshold ha.2.1.1 L d a).mpr h⟩

theorem unit_iff_integer : Unit ↔
    ∃ A L : ℕ, ∀ m : ℕ, ∃ B : ℕ, ∀ N : ℕ, B ≤ N → ∃ a : Data,
      Admissible A L N 1 a ∧ (m : ℤ) * (N : ℤ)^2 < numerator L N 1 a := by
  constructor
  · rintro ⟨A,L,f⟩
    refine ⟨A,L,fun m => ?_⟩
    obtain ⟨B,hB⟩ := f ((m : ℝ)+1) (by positivity)
    refine ⟨B,fun N hn => ?_⟩
    obtain ⟨a,ha,h⟩ := hB N hn
    exact ⟨a,ha,(unit_threshold ha.2.1.1 L m a).mp (by linarith)⟩
  · rintro ⟨A,L,f⟩
    refine ⟨A,L,fun R _ => ?_⟩
    obtain ⟨m,hm⟩ := exists_nat_gt R
    obtain ⟨B,hB⟩ := f m
    refine ⟨B,fun N hn => ?_⟩
    obtain ⟨a,ha,h⟩ := hB N hn
    exact ⟨a,ha,hm.trans ((unit_threshold ha.2.1.1 L m a).mpr h)⟩

theorem unitOften_iff_integer : UnitOften ↔
    ∃ A L : ℕ, ∀ m B : ℕ, ∃ N : ℕ, B ≤ N ∧ ∃ a : Data,
      Admissible A L N 1 a ∧ (m : ℤ) * (N : ℤ)^2 < numerator L N 1 a := by
  constructor
  · rintro ⟨A,L,f⟩
    refine ⟨A,L,fun m B => ?_⟩
    obtain ⟨N,hn,a,ha,h⟩ := f ((m : ℝ)+1) (by positivity) B
    exact ⟨N,hn,a,ha,(unit_threshold ha.2.1.1 L m a).mp (by linarith)⟩
  · rintro ⟨A,L,f⟩
    refine ⟨A,L,fun R _ B => ?_⟩
    obtain ⟨m,hm⟩ := exists_nat_gt R
    obtain ⟨N,hn,a,ha,h⟩ := f m B
    exact ⟨N,hn,a,ha,hm.trans ((unit_threshold ha.2.1.1 L m a).mpr h)⟩

theorem fixed_tail (h : Fixed) :
    ∃ A L : ℕ, ∀ M B : ℕ, ∃ N d : ℕ, B ≤ N ∧ ∃ a : Data,
      Admissible A L N d a ∧ M*d ≤ N ∧ 1 ≤ gap L N d a := by
  obtain ⟨A,L,f⟩ := h
  refine ⟨A,L,fun M B => ?_⟩
  obtain ⟨N,d,a,ha,hd,hg⟩ := f (M+B+1) (by omega)
  have he : M+B+1 ≤ (M+B+1)*d := Nat.le_mul_of_pos_right _ ha.1
  exact ⟨N,d,by omega,a,ha,(Nat.mul_le_mul_right d (by omega : M ≤ M+B+1)).trans hd,hg⟩

lemma scaled {A L N d : ℕ} {a : Data} {C : ℝ} (ha : Admissible A L N d a)
    (hu : gap L N d a ≤ C*((d : ℝ)+1)/N) :
    (N : ℝ)*gap L N d a ≤ C*((d : ℝ)+1) := by
  rw [mul_comm]
  exact (le_div_iff₀ (by have := ha.2.1.1; positivity : (0 : ℝ) < N)).mp hu

theorem fixed_not_uniform (h : Fixed) : ¬ Uniform := by
  obtain ⟨A,L,f⟩ := h
  intro u
  obtain ⟨C,hC,hu⟩ := u A L
  obtain ⟨M,hm⟩ := exists_nat_gt (2*C)
  have hm' : 1 ≤ M := by
    have hpos : (0:ℝ) < M := by linarith
    exact_mod_cast (show 0 < M by exact_mod_cast hpos)
  obtain ⟨N,d,a,ha,hd,hg⟩ := f M hm'
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast ha.1
  have hn : (M : ℝ)*d ≤ N := by exact_mod_cast hd
  have hlt : 2*C*d < (M : ℝ)*d := mul_lt_mul_of_pos_right hm (by linarith)
  have he := scaled ha (hu N d a ha)
  nlinarith [mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ N),
    mul_le_mul_of_nonneg_left hd' hC]

theorem unit_often (h : Unit) : UnitOften := by
  obtain ⟨A,L,f⟩ := h
  refine ⟨A,L,fun R hr B => ?_⟩
  obtain ⟨K,hK⟩ := f R hr
  exact ⟨max B K,le_max_left _ _,hK _ (le_max_right _ _)⟩

theorem unitOften_not_uniform (h : UnitOften) : ¬ Uniform := by
  obtain ⟨A,L,f⟩ := h
  intro u
  obtain ⟨C,hC,hu⟩ := u A L
  obtain ⟨N,_,a,ha,hg⟩ := f (2*C+1) (by positivity) 0
  have he := scaled ha (hu N 1 a ha)
  rw [Nat.cast_one] at he
  linarith

theorem unit_not_uniform (h : Unit) : ¬ Uniform :=
  unitOften_not_uniform (unit_often h)

/-- Initial velocity (-80 sin y, 0, 0) on the 2π-periodic box.
The +1 edit adds the constant second component 1/27. -/
def shear : Data := [((0,1,0),0,(1080,0,0)), ((0,-1,0),0,(-1080,0,0))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem calibration : Admissible 96 1 27 1 shear ∧
    readout (run 1 27 shear 27) = 0 ∧ readout (run 1 27 (shift shear 1) 27) = 21824 := by
  decide +kernel

/-- Only one finite level: M = 27 in the first test, and R = 29 in the second. -/
theorem calibration_gap : gap 1 27 1 shear = 21824 / 19683 ∧
    1 ≤ gap 1 27 1 shear ∧ 29 < 27 * gap 1 27 1 shear := by
  rw [gap_eq,numerator,calibration.2.1,calibration.2.2]
  norm_num

end Transverse

#print axioms Transverse.fixed_iff_integer
#print axioms Transverse.unit_iff_integer
#print axioms Transverse.unitOften_iff_integer
#print axioms Transverse.fixed_tail
#print axioms Transverse.fixed_not_uniform
#print axioms Transverse.unit_not_uniform
#print axioms Transverse.unitOften_not_uniform
#print axioms Transverse.calibration
#print axioms Transverse.calibration_gap
