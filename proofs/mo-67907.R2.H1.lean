import OMAReductions.R_mo_67907_R2

open OMA.R_mo_67907_R2 OMA.S_mo_67907

-- Decompose every feasible point, including the signed correction on
-- nonsaturated rows. Dropping the correction gives the odd projection.
namespace OddSieveProjection

lemma project : OMA.R_mo_67907_R2.H1 := by
  intro m hm t h
  obtain ⟨f,hf,h₁,hrow⟩ := h
  let a := fun D => f D / 2
  let z := fun D => f (2 * D) + a D - 3 * t * (Nat.totient (m / D) : ℝ) / m
  refine ⟨a,z,fun D => ⟨div_nonneg (hf D) (by norm_num), ?_⟩, ?_, ?_⟩
  · dsimp [z]
    linarith [hf (2 * D)]
  · simp [a,h₁]
  · intro d hd
    have hu := hrow d (odd_member hd)
    have hv := hrow (2 * d) (even_member hd)
    rw [sum_both hm hd, mul_div_assoc] at hu
    rw [sum_even hm, Nat.cast_mul, Nat.cast_ofNat,
        show 4 * t / (2 * (d : ℝ)) = 2 * (t / d) by ring] at hv
    have hz : (∑ D ∈ m.divisors.filter (d ∣ ·), z D) =
        (∑ D ∈ m.divisors.filter (d ∣ ·), f (2 * D)) +
        (∑ D ∈ m.divisors.filter (d ∣ ·), a D) - 3 * (t / d) := by
      dsimp [z]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, weight_sum hd, mul_div_assoc]
    have ha : (∑ D ∈ m.divisors.filter (d ∣ ·), a D) =
        (∑ D ∈ m.divisors.filter (d ∣ ·), f D) / 2 := by
      simp only [a, div_eq_mul_inv, ← Finset.sum_mul]
    rw [hz, ha, paired_errors]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma jlin_upper (m : ℕ) (hm : Odd m) : jlin (2 * m) ≤ 4 * jlin m := by
  have hm0 : 0 < m := by have := Nat.odd_iff.mp hm; omega
  have hzero : Feasible (2 * m) 0 :=
    ⟨fun _ => 0, fun _ => le_rfl, rfl, by intros; simp⟩
  refine csSup_le ⟨0,hzero⟩ ?_
  intro x hx
  have hx' : Feasible (2 * m) (4 * (x / 4)) := by
    rw [show 4 * (x / 4) = x by ring]
    exact hx
  obtain ⟨a,z,ha,h₁,hz⟩ := project m hm (x / 4) hx'
  have hu : Feasible m (x / 4) := by
    refine ⟨a,fun D => (ha D).1,h₁,fun d hd => abs_le.mp ?_⟩
    exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hz d hd)
  have hh : x / 4 ≤ jlin m := le_csSup (levels_bounded m hm0) hu
  linarith

-- Move one unit from index 1 to index 2 to maintain f(1) = 0.
-- This leaves every odd row error unchanged. All even row errors
-- vanish except the error at the row 2, which is exactly -1.
lemma feasible_lower {m : ℕ} (hm : Odd m) {t : ℝ} (ht : 0 ≤ t) (h : Feasible m t) :
    Feasible (2 * m) (2 * (t + (m : ℝ) / Nat.totient m)) := by
  obtain ⟨a,ha,h₁,hrow⟩ := h
  have hm0 : 0 < m := by have := Nat.odd_iff.mp hm; omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hφ : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm0
  let s := (m : ℝ) / Nat.totient m
  have hs : 0 ≤ s := (div_pos hm' hφ).le
  let b := fun D : ℕ => if D = 1 then (1 : ℝ) else 0
  let f : ℕ → ℝ := fun D => if 2 ∣ D then
    (t + s) * (Nat.totient (m / (D / 2)) : ℝ) / m + b (D / 2) else
    a D + s * (Nat.totient (m / D) : ℝ) / m - b D
  have hf1 : f 1 = 0 := by
    simp [f,b,h₁,s,hm'.ne',hφ.ne']
  refine ⟨f, fun D => ?_, hf1, ?_⟩
  · by_cases he : D = 1
    · rw [he, hf1]
    have hb (d : ℕ) : 0 ≤ b d := by dsimp [b]; split <;> norm_num
    dsimp [f]
    split
    · exact add_nonneg (by positivity) (hb _)
    · rw [show b D = 0 from if_neg he, sub_zero]
      exact add_nonneg (ha D) (by positivity)
  · have even_sum (d : ℕ) (hd : d ∈ m.divisors) :
        (∑ D ∈ m.divisors.filter (d ∣ ·), f (2 * D)) =
          (t + s) / d + ∑ D ∈ m.divisors.filter (d ∣ ·), b D := by
      simp only [f, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rw [Finset.sum_add_distrib, weight_sum hd]
    intro d hd
    rcases odd_or_twice hd with ho | ⟨e,he,rfl⟩
    · have hodd : (∑ D ∈ m.divisors.filter (d ∣ ·), f D) =
          (∑ D ∈ m.divisors.filter (d ∣ ·), a D) + s / d -
          ∑ D ∈ m.divisors.filter (d ∣ ·), b D := by
        rw [← weight_sum ho s, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun D hD => if_neg (parity hm (Finset.mem_filter.mp hD).1)
      rw [sum_both hm ho, hodd, even_sum d ho, mul_div_assoc, add_div]
      constructor <;> linarith [hrow d ho]
    · rw [sum_even hm, even_sum e he, Nat.cast_mul, Nat.cast_ofNat]
      rw [show 2 * (t + s) / (2 * (e : ℝ)) = (t + s) / e by ring]
      simp only [b, Finset.sum_ite_eq']
      split <;> constructor <;> linarith

lemma jlin_lower (m : ℕ) (hm : Odd m) :
    2 * jlin m + 2 * (m : ℝ) / Nat.totient m ≤ jlin (2 * m) := by
  have hm0 : 0 < m := by have := Nat.odd_iff.mp hm; omega
  have hzero : Feasible m 0 := ⟨fun _ => 0, fun _ => le_rfl, rfl, by intros; simp⟩
  have hup (t : ℝ) (ht : 0 ≤ t) (h : Feasible m t) :
      2 * (t + (m : ℝ) / Nat.totient m) ≤ jlin (2 * m) :=
    le_csSup (levels_bounded (2 * m) (by omega)) (feasible_lower hm ht h)
  have hu : jlin m ≤ jlin (2 * m) / 2 - (m : ℝ) / Nat.totient m := by
    refine csSup_le ⟨0,hzero⟩ ?_
    intro x hx
    rcases le_total 0 x with ht | ht
    · linarith [hup x ht hx]
    · linarith [hup 0 le_rfl hzero]
  rw [mul_div_assoc]
  linarith

end OddSieveProjection

theorem OMA.solution : OMA.R_mo_67907_R2.H1 := OddSieveProjection.project
