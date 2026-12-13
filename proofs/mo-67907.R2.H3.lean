import OMAReductions.R_mo_67907_R2

/-!
Count the odd integers 3, 5, ..., p - 2 for the first omitted prime p.
Every such integer has a nontrivial gcd with the odd tail m, so assigning
two units to its exact gcd puts zero mass at 1. For odd d greater than 1
the hits are exactly the middle indices of d-blocks, giving the nearest
integer to k/d for k = (p - 1)/2. Doubling these counts and lowering the
target from 2k to 2k - 1 leaves every row error within one unit, including
the row d = 1. This gives level p - 2.
-/

open Finset OMA.S_mo_67907

namespace OddSieveCount

lemma count_hits (k d : ℕ) (hk : 1 ≤ k) (hd : Odd d) :
    let S := (Ico 1 k).filter (fun t => d ∣ 2*t+1)
    (-1 ≤ (2 * (k : ℝ) - 1) / d - 2 * S.card ∧
       (2 * (k : ℝ) - 1) / d - 2 * S.card ≤ 1) := by
  intro S
  by_cases he : d = 1
  · subst d
    have hc : S.card = k - 1 := by simp [S]
    rw [hc, Nat.cast_one, div_one, Nat.cast_sub hk, Nat.cast_one]
    constructor <;> linarith
  have hd' := Nat.odd_iff.mp hd
  have hd0 : 0 < d := by omega
  have hh : 2 * (d / 2) + 1 = d := by omega
  let q := (k + d / 2) / d
  have hj (j : ℕ) : j < q ↔ j * d + d / 2 < k := by
    change j < (k + d / 2) / d ↔ _
    rw [← Nat.succ_le_iff, Nat.le_div_iff_mul_le hd0, Nat.succ_mul]
    omega
  have hc : q = S.card := by
    rw [← card_range q]
    apply card_bij (fun j _ => j * d + d / 2)
    · intro j h
      refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, (hj j).mp (mem_range.mp h)⟩, ?_⟩
      refine ⟨2 * j + 1, ?_⟩
      nlinarith
    · intro i _ j _ eq
      exact Nat.eq_of_mul_eq_mul_right hd0 (Nat.add_right_cancel eq)
    · intro t h
      obtain ⟨ht, u, hu⟩ := mem_filter.mp h
      have hdu : u ∣ 2*t+1 := by rw [hu]; exact dvd_mul_left _ _
      obtain ⟨j,hj'⟩ := (show Odd (2*t+1) from ⟨t,rfl⟩).of_dvd_nat hdu
      have hEq : j * d + d / 2 = t := by rw [hj'] at hu; nlinarith
      exact ⟨j, mem_range.mpr ((hj j).mpr (hEq.symm ▸ (mem_Ico.mp ht).2)), hEq⟩
  have hq : q * d ≤ k + d / 2 := Nat.div_mul_le_self _ _
  have hq' : k + d / 2 < q * d + d := Nat.lt_div_mul_add hd0
  have lo : 2 * ((q : ℝ) * d) + 1 ≤ 2 * (k : ℝ) + d := by
    exact_mod_cast (show 2 * (q * d) + 1 ≤ 2 * k + d by omega)
  have hi : 2 * (k : ℝ) ≤ 2 * ((q : ℝ) * d) + d + 1 := by
    exact_mod_cast (show 2 * k ≤ 2 * (q * d) + d + 1 by omega)
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  rw [← hc]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hdR]
    nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hdR]
    nlinarith

lemma hit (n t : ℕ) (hn : 1 ≤ n) (ht : t ∈ Ico 1 ((Nat.nth Nat.Prime n - 1) / 2)) :
    Nat.gcd (2*t+1) (primorial' n / 2) ≠ 1 := by
  obtain ⟨ht1, ht2⟩ := mem_Ico.mp ht
  obtain ⟨p,hp,hpt⟩ := Nat.exists_prime_and_dvd (show 2*t+1 ≠ 1 by omega)
  have hpl := Nat.le_of_dvd (by omega : 0 < 2*t+1) hpt
  have hi : Nat.count Nat.Prime p < n := by
    apply (Nat.nth_strictMono Nat.infinite_setOf_prime).lt_iff_lt.mp
    rw [Nat.nth_count hp]
    change p < Nat.nth Nat.Prime n
    omega
  have hodd : Odd p := (show Odd (2*t+1) from ⟨t,rfl⟩).of_dvd_nat hpt
  have hdiv : p ∣ primorial' n := by
    have h := dvd_prod_of_mem (Nat.nth Nat.Prime) (mem_range.mpr hi)
    rwa [Nat.nth_count hp] at h
  have htwo : 2 ∣ primorial' n := by
    have h := dvd_prod_of_mem (Nat.nth Nat.Prime) (mem_range.mpr (show 0 < n by omega))
    rwa [Nat.nth_prime_zero_eq_two] at h
  have hd := (Nat.dvd_div_iff_mul_dvd htwo).mpr
    ((Nat.coprime_two_left.mpr hodd).mul_dvd_of_dvd_of_dvd htwo hdiv)
  intro h
  have hg := Nat.dvd_gcd hpt hd
  rw [h] at hg
  exact hp.ne_one (Nat.eq_one_of_dvd_one hg)

lemma feasible_count (n : ℕ) (hn : 1 ≤ n) :
    Feasible (primorial' n / 2) ((Nat.nth Nat.Prime n - 2 : ℕ) : ℝ) := by
  let k := (Nat.nth Nat.Prime n - 1) / 2
  let m := primorial' n / 2
  let g (t : ℕ) := Nat.gcd (2*t+1) m
  let a (D : ℕ) : ℝ := 2 * ∑ t ∈ Ico 1 k, if g t = D then 1 else 0
  have hp : Nat.Prime (Nat.nth Nat.Prime n) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
  have hpl : 2 < Nat.nth Nat.Prime n := by
    rw [← Nat.nth_prime_zero_eq_two]
    exact Nat.nth_strictMono Nat.infinite_setOf_prime hn
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two hpl.ne')
  have hk : 1 ≤ k := by unfold k; omega
  have hw : ((Nat.nth Nat.Prime n - 2 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show Nat.nth Nat.Prime n - 2 + 1 = 2 * k by unfold k; omega)
  rw [hw]
  refine ⟨a, fun D => mul_nonneg (by norm_num) (sum_nonneg (fun _ _ => by split <;> norm_num)), ?_, ?_⟩
  · unfold a
    rw [sum_eq_zero (fun t ht => if_neg (OddSieveCount.hit n t hn ht)), mul_zero]
  · intro d hd
    obtain ⟨hdm, hm⟩ := Nat.mem_divisors.mp hd
    have hsum : (∑ D ∈ m.divisors.filter (d ∣ ·), a D) =
        2 * (((Ico 1 k).filter (fun t => d ∣ 2*t+1)).card : ℝ) := by
      unfold a
      rw [← mul_sum, sum_comm, ← sum_boole]
      congr 1
      apply sum_congr rfl
      intro t _
      have hgt : g t ∈ m.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hm⟩
      have he : d ∣ g t ↔ d ∣ 2*t+1 :=
        ⟨fun h => dvd_trans h (Nat.gcd_dvd_left _ _), fun h => Nat.dvd_gcd h hdm⟩
      simp only [sum_ite_eq, mem_filter, hgt, true_and, he]
    change -1 ≤ (2 * (k : ℝ) - 1) / d - (∑ D ∈ m.divisors.filter (d ∣ ·), a D) ∧
      (2 * (k : ℝ) - 1) / d - (∑ D ∈ m.divisors.filter (d ∣ ·), a D) ≤ 1
    rw [hsum]
    exact OddSieveCount.count_hits k d hk
      ((OMA.R_mo_67907_R2.odd_primorial_tail n hn).1.of_dvd_nat hdm)

end OddSieveCount

theorem OddSieveCount.lower (n : ℕ) (hn : 1 ≤ n) :
    ((Nat.nth Nat.Prime n - 2 : ℕ) : ℝ) ≤ jlin (primorial' n / 2) := by
  have ho := (OMA.R_mo_67907_R2.odd_primorial_tail n hn).1
  have hm : 0 < primorial' n / 2 := by obtain ⟨i,hi⟩ := ho; omega
  exact le_csSup (OMA.R_mo_67907_R2.levels_bounded _ hm) (OddSieveCount.feasible_count n hn)

/-- In particular, even the largest prime used by the odd tail is at most
the linear sieve optimum. -/
theorem OddSieveCount.largest_prime_le (n : ℕ) (hn : 2 ≤ n) :
    (Nat.nth Nat.Prime (n-1) : ℝ) ≤ jlin (primorial' n / 2) := by
  have hm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
  have h₁ := hm (show n - 1 < n by omega)
  have h₂ := hm (show 0 < n - 1 by omega)
  rw [Nat.nth_prime_zero_eq_two] at h₂
  have oddp (i : ℕ) (hi : 2 < Nat.nth Nat.Prime i) : Nat.nth Nat.Prime i % 2 = 1 := by
    have hp : Nat.Prime (Nat.nth Nat.Prime i) :=
      Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
    exact Nat.odd_iff.mp (hp.odd_of_ne_two hi.ne')
  have hp := oddp (n-1) h₂
  have hp' := oddp n (lt_trans h₂ h₁)
  apply le_trans _ (OddSieveCount.lower n (by omega))
  exact_mod_cast (show Nat.nth Nat.Prime (n-1) ≤ Nat.nth Nat.Prime n - 2 by omega)

theorem OMA.solution : OMA.R_mo_67907_R2.H3 := OddSieveCount.feasible_count
