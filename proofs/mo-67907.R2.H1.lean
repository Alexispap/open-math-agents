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


/-!
Projecting f at level x on 2m gives odd coefficients f(D)/2
at level x/4. The row d on 2m bounds their sum on multiples of
d by (x/d+1)/2. This leaves room for an extra (2−x/d)/4
whenever d > x/2. At prime indices these increases do not interfere
except in row 1. Pay for them by raising the level and redistributing
the weight that would have gone to index 1.
-/

lemma sum_fraction (S : Finset ℕ) (f : ℕ → ℝ) (c : ℝ) :
    (∑ D ∈ S, f D / c) = (∑ D ∈ S, f D) / c := by
  simp only [div_eq_mul_inv, ← Finset.sum_mul]

lemma projection_room {m : ℕ} (hm : Odd m) {x : ℝ} (f : ℕ → ℝ)
    (hf : ∀ D, 0 ≤ f D)
    (hx : x ≤ jlin (2 * m))
    (hrow : ∀ d ∈ (2 * m).divisors,
      -1 ≤ x / d - ∑ D ∈ (2 * m).divisors.filter (d ∣ ·), f D ∧
        x / d - ∑ D ∈ (2 * m).divisors.filter (d ∣ ·), f D ≤ 1)
    {d : ℕ} (hd : d ∈ m.divisors) :
    max 0 (2 - jlin (2 * m) / d) / 4 - 1 ≤
        x / 4 / d - ∑ D ∈ m.divisors.filter (d ∣ ·), f D / 2 ∧
      x / 4 / d - ∑ D ∈ m.divisors.filter (d ∣ ·), f D / 2 ≤ 1 := by
  have hu := hrow d (odd_member hd)
  have hv := hrow (2 * d) (even_member hd)
  rw [sum_both hm hd] at hu
  rw [sum_even hm, Nat.cast_mul, Nat.cast_ofNat,
    show x / (2 * (d : ℝ)) = x / d / 2 by ring] at hv
  have hs : 0 ≤ ∑ D ∈ m.divisors.filter (d ∣ ·), f (2 * D) :=
    Finset.sum_nonneg fun D _ => hf _
  rw [sum_fraction, div_right_comm x]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    refine max_le (by linarith) ?_
    have h := div_le_div_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) d)
    linarith
  · linarith

-- Turn unused row allowances at 1 and the primes into a larger
-- feasible level. This argument works for every positive modulus.
lemma increase_level {m : ℕ} (hm0 : 0 < m) {t : ℝ} (f : ℕ → ℝ)
    (hf : ∀ D, 0 ≤ f D) (h₁ : f 1 = 0)
    (r : ℕ → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hr : ∀ d ∈ m.divisors, 0 ≤ r d)
    (hrow : ∀ d ∈ m.divisors,
      r d - 1 ≤ t / d - ∑ D ∈ m.divisors.filter (d ∣ ·), f D ∧
        t / d - ∑ D ∈ m.divisors.filter (d ∣ ·), f D ≤ 1 - if d = 1 then c else 0) :
    Feasible m (t + (m : ℝ) / Nat.totient m * (c + ∑ p ∈ m.primeFactors, r p)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hφ : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm0
  let b := fun d : ℕ => if d ∈ m.primeFactors then r d else 0
  let s := c + ∑ p ∈ m.primeFactors, r p
  let ε := (m : ℝ) / Nat.totient m * s
  have hs : 0 ≤ s := add_nonneg hc
    (Finset.sum_nonneg fun D hD => hr D (Nat.mem_divisors.mpr (Nat.mem_primeFactors.mp hD).2))
  have hε : 0 ≤ ε := mul_nonneg (div_pos hm' hφ).le hs
  have h1 : 1 ∉ m.primeFactors := fun h =>
    (Nat.mem_primeFactors.mp h).1.ne_one rfl
  have hb1 : b 1 = 0 := if_neg h1
  let a := fun D => f D + ε * (Nat.totient (m / D) : ℝ) / m + b D - (if D = 1 then s else 0)
  have ha1 : a 1 = 0 := by
    simp [a,hb1,h₁,ε]
    field_simp
    ring
  have hb (d : ℕ) : 0 ≤ b d := by
    dsimp [b]
    split
    · rename_i h
      exact hr d (Nat.mem_divisors.mpr (Nat.mem_primeFactors.mp h).2)
    · exact le_rfl
  refine ⟨a, fun D => ?_, ha1, fun d hd => ?_⟩
  · by_cases he : D = 1
    · rw [he, ha1]
    dsimp [a]
    rw [if_neg he, sub_zero]
    have := hf D
    have := hb D
    positivity
  · have hk : (∑ D ∈ m.divisors.filter (d ∣ ·), b D) -
        (∑ D ∈ m.divisors.filter (d ∣ ·), if D = 1 then s else 0) =
        b d - (if d = 1 then c else 0) := by
      rw [Finset.sum_ite_eq']
      by_cases he : d = 1
      · subst d
        rw [if_pos (Finset.mem_filter.mpr ⟨hd,dvd_refl _⟩)]
        have hu : ∑ D ∈ m.divisors.filter (1 ∣ ·), b D = ∑ p ∈ m.primeFactors, r p := by
          dsimp [b]
          rw [Finset.sum_ite_mem]
          have hh : m.primeFactors ⊆ m.divisors.filter (1 ∣ ·) := by
            intro D hD
            exact Finset.mem_filter.mpr
              ⟨Nat.mem_divisors.mpr (Nat.mem_primeFactors.mp hD).2, one_dvd _⟩
          rw [Finset.inter_eq_right.mpr hh]
        rw [hu,hb1,if_pos rfl]
        dsimp only [s]
        ring
      · have hne : 1 ∉ m.divisors.filter (d ∣ ·) := fun hD =>
          he (Nat.eq_one_of_dvd_one (Finset.mem_filter.mp hD).2)
        rw [if_neg hne, if_neg he, Finset.sum_eq_single_of_mem d
          (Finset.mem_filter.mpr ⟨hd,dvd_refl _⟩)]
        intro D hD hne'
        refine if_neg fun hp => ?_
        exact hne' (((Nat.mem_primeFactors.mp hp).1.eq_one_or_self_of_dvd d
          (Finset.mem_filter.mp hD).2).resolve_left he).symm
    dsimp only [a]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      weight_sum hd, add_div]
    have hr' : b d ≤ r d := by dsimp [b]; split <;> first | exact le_rfl | exact hr d hd
    have hc' : 0 ≤ if d = 1 then c else 0 := by split <;> first | exact le_rfl | exact hc
    constructor <;> linarith [hb d, hrow d hd]

lemma total_room {m : ℕ} (hm : 0 < m) {t : ℝ} (f : ℕ → ℝ)
    (hf : ∀ D, 0 ≤ f D) (h₁ : f 1 = 0)
    (hrow : ∀ d ∈ m.divisors,
      -1 ≤ t / d - ∑ D ∈ m.divisors.filter (d ∣ ·), f D ∧
        t / d - ∑ D ∈ m.divisors.filter (d ∣ ·), f D ≤ 1) :
    let E := fun d : ℕ => t / d - ∑ D ∈ m.divisors.filter (d ∣ ·), f D
    t + (m : ℝ) / Nat.totient m * ((1 - E 1) + ∑ p ∈ m.primeFactors, (1 + E p)) ≤ jlin m := by
  intro E
  have h (d : ℕ) (hd : d ∈ m.divisors) : -1 ≤ E d ∧ E d ≤ 1 := hrow d hd
  refine le_csSup (levels_bounded m hm) (increase_level hm f hf h₁ (fun d => 1 + E d)
    (1 - E 1) (sub_nonneg.mpr (h 1 (Nat.mem_divisors.mpr ⟨one_dvd _, hm.ne'⟩)).2) ?_ ?_)
  · intro d hd
    linarith [h d hd]
  · intro d hd
    change 1 + E d - 1 ≤ E d ∧ E d ≤ 1 - if d = 1 then _ else _
    by_cases he : d = 1
    · subst d
      rw [if_pos rfl]
      constructor <;> linarith
    · rw [if_neg he, sub_zero]
      exact ⟨by linarith, (h d hd).2⟩

lemma projected_gain {m : ℕ} (hm : Odd m) {x : ℝ} (hx : Feasible (2 * m) x) :
    Feasible m (x / 4 + (m : ℝ) / Nat.totient m *
      ((∑ p ∈ m.primeFactors, max 0 (2 - jlin (2 * m) / p)) / 4)) := by
  have hm0 : 0 < m := by have := Nat.odd_iff.mp hm; omega
  have hx' : x ≤ jlin (2 * m) := le_csSup (levels_bounded _ (by omega)) hx
  obtain ⟨f,hf,h₁,hrow⟩ := hx
  have h := increase_level hm0 (t := x / 4) (fun D => f D / 2)
    (fun D => div_nonneg (hf D) (by norm_num)) (by simp [h₁])
    (fun d => max 0 (2 - jlin (2 * m) / d) / 4) 0 le_rfl
    (fun _ _ => div_nonneg (le_max_left _ _) (by norm_num)) (by
      intro d hd
      simpa using projection_room hm f hf hx' hrow hd)
  rw [zero_add,sum_fraction] at h
  exact h

lemma jlin_gap (m : ℕ) (hm : Odd m) :
    jlin (2 * m) + (m : ℝ) / Nat.totient m *
      (∑ p ∈ m.primeFactors, max 0 (2 - jlin (2 * m) / p)) ≤ 4 * jlin m := by
  have hm0 : 0 < m := by have := Nat.odd_iff.mp hm; omega
  have hzero : Feasible (2 * m) 0 :=
    ⟨fun _ => 0, fun _ => le_rfl, rfl, by intros; simp⟩
  rw [← le_sub_iff_add_le]
  refine csSup_le ⟨0,hzero⟩ ?_
  intro x hx
  have h := le_csSup (levels_bounded _ hm0) (projected_gain hm hx)
  change _ ≤ jlin m at h
  linarith

lemma prime_necessary (m : ℕ) (hm : Odd m) (h : jlin (2 * m) = 4 * jlin m)
    (p : ℕ) (hp : Nat.Prime p) (hpm : p ∣ m) : (p : ℝ) ≤ 2 * jlin m := by
  have hm0 : 0 < m := by have := Nat.odd_iff.mp hm; omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hφ : (0 : ℝ) < Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm0
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsum : max 0 (2 - jlin (2 * m) / p) ≤
      ∑ q ∈ m.primeFactors, max 0 (2 - jlin (2 * m) / q) :=
    Finset.single_le_sum (f := fun q : ℕ => max 0 (2 - jlin (2 * m) / q))
      (fun _ _ => le_max_left _ _)
      (Nat.mem_primeFactors.mpr ⟨hp,hpm,hm0.ne'⟩)
  have hz : (m : ℝ) / Nat.totient m * (2 - jlin (2 * m) / p) ≤ 0 := by
    have he := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans hsum) (div_pos hm' hφ).le
    linarith [jlin_gap m hm]
  have hi : 2 - jlin (2 * m) / p ≤ 0 :=
    nonpos_of_mul_nonpos_right hz (div_pos hm' hφ)
  have hle := (le_div_iff₀ hp').mp (sub_nonpos.mp hi)
  linarith

end OddSieveProjection

-- Exact values and the equality condition for all odd primes.

namespace OddSievePrime

lemma prime_level (p : ℕ) (hp : Nat.Prime p) :
    jlin p = 2 * (p : ℝ) / (p - 1) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h₀ : (0 : ℝ) < p := by linarith
  have h₁ : 0 < (p : ℝ) - 1 := by linarith
  have hne := hp.ne_one
  have hd : 1 ∈ p.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hp.ne_zero⟩
  have he : p ∈ p.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hp.ne_zero⟩
  have ht : Feasible p (2 * (p : ℝ) / (p - 1)) := by
    let a (i : ℕ) : ℝ := if i = p then (p + 1 : ℝ) / (p - 1) else 0
    refine ⟨a, fun i => by dsimp [a]; split <;> positivity, if_neg hne.symm, ?_⟩
    intro d hmem
    rcases (Nat.dvd_prime hp).mp (Nat.mem_divisors.mp hmem).1 with rfl | rfl
    · simp [hp.divisors, a, hne]
      constructor <;> field_simp <;> linarith
    · simp [hp.divisors, a, hne]
      constructor <;> field_simp <;> nlinarith
  apply le_antisymm _ (le_csSup (levels_bounded p hp.pos) ht)
  refine csSup_le ⟨_,ht⟩ ?_
  rintro t ⟨a,_,ha,row⟩
  have u := (row 1 hd).2
  have v := (row p he).1
  simp [hp.divisors, hne.symm, ha, Finset.filter_insert, Finset.filter_singleton, hp.not_dvd_one] at u v
  have hav : t - t / p ≤ 2 := by linarith
  rw [le_div_iff₀ h₁]
  field_simp at hav
  linarith

lemma twice_rows (p : ℕ) (hp : Nat.Prime p) (ho : Odd p) (t : ℝ) :
    Feasible (2 * p) t ↔ ∃ x y z : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧
      (-1 ≤ t - (x+y+z) ∧ t - (x+y+z) ≤ 1) ∧
      (-1 ≤ t / 2 - (x+z) ∧ t / 2 - (x+z) ≤ 1) ∧
      (-1 ≤ t / p - (y+z) ∧ t / p - (y+z) ≤ 1) ∧
      (-1 ≤ t / (2 * p) - z ∧ t / (2 * p) - z ≤ 1) := by
  have hn := hp.ne_one
  have htwo : 2 < p := lt_of_le_of_ne hp.two_le (by have := Nat.odd_iff.mp ho; omega)
  have hd : 1 ∈ p.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hp.ne_zero⟩
  have he : p ∈ p.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hp.ne_zero⟩
  constructor
  · rintro ⟨a,ha,ha₁,r⟩
    refine ⟨a 2, a p, a (2*p), ha _, ha _, ha _, ?_⟩
    have r₁ := r 1 (odd_member hd)
    have r₂ := r (2*1) (even_member hd)
    have r₃ := r p (odd_member he)
    have r₄ := r (2*p) (even_member he)
    rw [sum_both ho hd] at r₁
    rw [sum_even ho] at r₂
    rw [sum_both ho he] at r₃
    rw [sum_even ho] at r₄
    simp [hp.divisors, hn.symm, ha₁, Finset.filter_insert, Finset.filter_singleton, hp.not_dvd_one] at r₁ r₂ r₃ r₄
    refine ⟨?_, ?_, ?_, ?_⟩ <;> constructor <;> linarith
  · rintro ⟨x,y,z,hx,hy,hz,h₁,h₂,h₃,h₄⟩
    let f (i : ℕ) : ℝ := if i = 1 then 0 else if i = 2 then x else if i = p then y else z
    have h1 : f 1 = 0 := by simp [f]
    have h2 : f 2 = x := by simp [f]
    have h3 : f p = y := by simp [f, hn, htwo.ne']
    have h4 : f (2*p) = z := by
      simp [f, show 2*p ≠ 1 by omega, show 2*p ≠ 2 by omega, show 2*p ≠ p by omega]
    refine ⟨f, fun i => by dsimp [f]; split_ifs <;> first | assumption | norm_num, h1, ?_⟩
    intro d hd'
    rcases odd_or_twice hd' with hd'' | ⟨e,he',rfl⟩
    · rw [sum_both ho hd'']
      rcases (Nat.dvd_prime hp).mp (Nat.mem_divisors.mp hd'').1 with rfl | rfl
      · simp [hp.divisors, hn.symm, h1, h2, h3, h4]
        constructor <;> linarith
      · simpa [hp.divisors, Finset.filter_insert, Finset.filter_singleton, hp.not_dvd_one, h3, h4] using h₃
    · rw [sum_even ho]
      rcases (Nat.dvd_prime hp).mp (Nat.mem_divisors.mp he').1 with rfl | rfl
      · simpa [hp.divisors, hn.symm, h2, h4] using h₂
      · simpa [hp.divisors, Finset.filter_insert, Finset.filter_singleton, hp.not_dvd_one, h4] using h₄

lemma twice_prime (p : ℕ) (hp : Nat.Prime p) (h5 : 5 ≤ p) :
    jlin (2*p) = 6 * (p : ℝ) / (p - 2) := by
  have ho := hp.odd_of_ne_two (by omega)
  have h : (5 : ℝ) ≤ p := by exact_mod_cast h5
  have h₀ : (0 : ℝ) < p := by linarith
  have h₂ : (0 : ℝ) < p - 2 := by linarith
  let t := 6 * (p : ℝ) / (p - 2)
  have ht : Feasible (2*p) t := by
    rw [twice_rows p hp ho]
    refine ⟨t/2+1,t/p+1,0,by unfold t; positivity,by unfold t; positivity,le_rfl,?_⟩
    have hu : t - (t/2+1 + (t/p+1) + 0) = 1 := by unfold t; field_simp; ring
    have hv : t / (2 * p) ≤ 1 := by unfold t; field_simp; nlinarith
    have hw : 0 ≤ t / (2 * p) := by unfold t; positivity
    refine ⟨?_,?_,?_,?_⟩ <;> constructor <;> linarith
  apply le_antisymm _ (le_csSup (levels_bounded _ (by omega)) ht)
  refine csSup_le ⟨_,ht⟩ ?_
  intro u hu
  obtain ⟨x,y,z,_,_,hz,h1,h2,h3,_⟩ := (twice_rows p hp ho u).mp hu
  have hs : u / 2 - u / p ≤ 3 := by linarith
  rw [le_div_iff₀ h₂]
  field_simp at hs
  linarith

lemma twice_three : jlin (2*3) = 12 := by
  have h := twice_rows 3 Nat.prime_three (by decide)
  have ht : Feasible (2*3) 12 := (h 12).mpr ⟨6,4,1,by norm_num,by norm_num,by norm_num,by norm_num⟩
  apply le_antisymm _ (le_csSup (levels_bounded _ (by decide)) ht)
  refine csSup_le ⟨_,ht⟩ ?_
  intro t h'
  obtain ⟨x,y,z,_,_,_,h1,h2,h3,h4⟩ := (h t).mp h'
  norm_num at h1 h2 h3 h4
  linarith

lemma exact_iff (p : ℕ) (hp : Nat.Prime p) (ho : Odd p) :
    jlin (2*p) = 4 * jlin p ↔ p = 3 ∨ p = 5 := by
  rw [prime_level p hp]
  by_cases h : p = 3
  · subst p
    rw [twice_three]
    norm_num
  have h5 : 5 ≤ p := by have := hp.two_le; have := Nat.odd_iff.mp ho; omega
  rw [twice_prime p hp h5]
  by_cases eq : p = 5
  · subst p
    norm_num
  have hh : (5 : ℝ) < p := by exact_mod_cast (show 5 < p by omega)
  have ha : (0 : ℝ) < p - 1 := by linarith
  have hb : (0 : ℝ) < p - 2 := by linarith
  constructor
  · intro he
    field_simp at he
    exfalso
    nlinarith [mul_pos (by linarith : 0 < (p : ℝ)) (by linarith : 0 < (p : ℝ) - 5)]
  · omega

end OddSievePrime

/-!
A composite obstruction. For a concrete odd squarefree m, every prime
factor lies below 2 J(m), yet J(2m) < 4 J(m). This rules out the
stronger conjecture R1.H2. It also explains why R2.H2 retains the
primorial condition instead of retaining only a largest-prime bound.
-/
namespace ThresholdCounter

lemma coreValues {d : ℕ} (h : d ∣ 1001) :
    d = 1 ∨ d = 7 ∨ d = 11 ∨ d = 13 ∨ d = 77 ∨ d = 91 ∨ d = 143 ∨ d = 1001 := by
  obtain ⟨a, e, ha, he, rfl⟩ := Nat.dvd_mul.mp (show d ∣ 7 * (11 * 13) from h)
  obtain ⟨b, c, hb, hc, rfl⟩ := Nat.dvd_mul.mp he
  rcases (Nat.dvd_prime (by decide : Nat.Prime 7)).mp ha with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hb with rfl | rfl <;>
    rcases (Nat.dvd_prime (by decide : Nat.Prime 13)).mp hc with rfl | rfl <;>
    decide

lemma largeRemaining (S : Finset ℕ) (m d : ℕ) (hm : 0 < m) (hm7 : 1001 ∣ m)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 53 ≤ p ∧ p ∣ m)
    (hc : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ∣ 1001 ∨ p ∈ S)
    (hsq : ∀ p : ℕ, Nat.Prime p → ¬ p * p ∣ m)
    (hd : d ∣ m) (hcore : ¬ d ∣ 1001) (hout : d ∉ S) : 350 ≤ d := by
  by_contra hsmall
  apply hcore
  obtain ⟨b, hb⟩ := hm7
  have cop : d.Coprime b := by
    apply Nat.coprime_of_dvd
    intro p hp hpd hpb
    rcases hc p hp (dvd_trans hpd hd) with h7 | hpS
    · exact hsq p hp (hb.symm ▸ (Nat.mul_dvd_mul h7 hpb : p * p ∣ 1001 * b))
    obtain ⟨e, he⟩ := hpd
    have he1 : e ≠ 1 := by
      intro het
      rw [het, mul_one] at he
      exact hout (he.symm ▸ hpS)
    obtain ⟨q, hq, hqe⟩ := Nat.exists_prime_and_dvd he1
    have he0 : 0 < e := by
      have hd0 := Nat.pos_of_dvd_of_pos hd hm
      by_contra he0
      rw [show e = 0 by omega, mul_zero] at he
      omega
    have hed : e ∣ d := he.symm ▸ dvd_mul_left e p
    have hq7 : 7 ≤ q := by
      rcases hc q hq (dvd_trans hqe (dvd_trans hed hd)) with hq' | hq'
      · have := hq.ne_one
        rcases coreValues hq' with h|h|h|h|h|h|h|h <;> omega
      exact le_trans (by decide : 7 ≤ 53) (hs q hq').2.1
    have hle := Nat.mul_le_mul (hs p hpS).2.1 (le_trans hq7 (Nat.le_of_dvd he0 hqe))
    omega
  rw [hb] at hd
  exact cop.dvd_of_dvd_mul_right hd

-- The seven core weights come from prescribing alternating unit errors
-- on the nontrivial divisors of 7 * 11 * 13 and inverting the divisor sums.
set_option maxHeartbeats 1500000 in
lemma lower (S : Finset ℕ) (m : ℕ) (hm : 0 < m) (hm7 : 1001 ∣ m)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 53 ≤ p ∧ p ∣ m)
    (hc : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ∣ 1001 ∨ p ∈ S)
    (hn : S.card = 87)
    (hB : (720:ℝ)/1001 - ∑ p ∈ S, (1:ℝ)/p ≥ (2712:ℝ)/10000)
    (hB' : (720:ℝ)/1001 - ∑ p ∈ S, (1:ℝ)/p ≤ (2714:ℝ)/10000)
    (hsq : ∀ p : ℕ, Nat.Prime p → ¬ p * p ∣ m) : 350 ≤ jlin m := by
  classical
  let C := fun i : ℕ =>
      (if i = 7 then (6572 : ℝ) / 143 else 0) +
      (if i = 11 then (4172 : ℝ) / 143 else 0) +
      (if i = 13 then (3572 : ℝ) / 143 else 0) +
      (if i = 77 then (314 : ℝ) / 143 else 0) +
      (if i = 91 then (214 : ℝ) / 143 else 0) +
      (if i = 143 then (14 : ℝ) / 143 else 0) +
      (if i = 1001 then (193 : ℝ) / 143 else 0)
  let R := fun d : ℕ =>
      (if d ∣ 7 then (6572 : ℝ) / 143 else 0) +
      (if d ∣ 11 then (4172 : ℝ) / 143 else 0) +
      (if d ∣ 13 then (3572 : ℝ) / 143 else 0) +
      (if d ∣ 77 then (314 : ℝ) / 143 else 0) +
      (if d ∣ 91 then (214 : ℝ) / 143 else 0) +
      (if d ∣ 143 then (14 : ℝ) / 143 else 0) +
      (if d ∣ 1001 then (193 : ℝ) / 143 else 0)
  let f := fun i : ℕ => 350 * ((1 : ℝ) / i) + 1
  let w := fun i : ℕ => C i + (if i ∈ S then f i else 0)
  have h1 : 1 ∉ S := fun h => (hs 1 h).1.ne_one rfl
  have hcoreD : ∀ i : ℕ, i ∣ 1001 → i ∈ m.divisors :=
    fun i hi => Nat.mem_divisors.mpr ⟨dvd_trans hi hm7, hm.ne'⟩
  have hrow (d : ℕ) :
      (∑ i ∈ m.divisors.filter (d ∣ ·), w i) =
        R d + ∑ p ∈ S.filter (d ∣ ·), f p := by
    have hset : (m.divisors.filter (d ∣ ·)).filter (· ∈ S) = S.filter (d ∣ ·) := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h =>
        ⟨⟨Nat.mem_divisors.mpr ⟨(hs i h.1).2.2, hm.ne'⟩, h.2⟩, h.1⟩⟩
    simp only [w, Finset.sum_add_distrib]
    rw [← Finset.sum_filter, hset]
    congr 1
    simp only [C, R, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_filter,
      hcoreD 7 (by decide),
      hcoreD 11 (by decide),
      hcoreD 13 (by decide),
      hcoreD 77 (by decide),
      hcoreD 91 (by decide),
      hcoreD 143 (by decide),
      hcoreD 1001 (by decide), true_and]
  apply le_csSup (levels_bounded m hm)
  change Feasible m 350
  refine ⟨w, ?_, ?_, ?_⟩
  · intro i
    dsimp [w, C, f]
    positivity
  · norm_num [w, C, h1]
  intro d hd
  rw [hrow d]
  by_cases hd1 : d = 1
  · subst d
    have hsum : (∑ p ∈ S.filter (1 ∣ ·), f p) =
        350 * (∑ p ∈ S, (1:ℝ)/p) + 87 := by
      simp [f, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hn, Finset.mul_sum]
    rw [hsum]
    norm_num [R]
    simp only [one_div] at hB hB'
    constructor <;> linarith
  have hfilter : S.filter (d ∣ ·) = if d ∈ S then {d} else ∅ := by
    ext p
    by_cases h : d ∈ S
    · simp only [if_pos h, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hp, hdp⟩
        exact ((Nat.dvd_prime (hs p hp).1).mp hdp |>.resolve_left hd1).symm
      · rintro rfl
        exact ⟨h, dvd_refl _⟩
    · simp only [if_neg h, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hp, hdp⟩
      have he := ((Nat.dvd_prime (hs p hp).1).mp hdp).resolve_left hd1
      exact h (he.symm ▸ hp)
  rw [hfilter]
  by_cases hcore : d ∣ 1001
  · have hout : d ∉ S := by
      intro hs'
      have hpd := (hs d hs').1
      have h53 := (hs d hs').2.1
      change d ∣ 7 * (11 * 13) at hcore
      rcases hpd.dvd_mul.mp hcore with hp|hp
      · have := Nat.le_of_dvd (by decide : 0 < 7) hp
        omega
      rcases hpd.dvd_mul.mp hp with hi|hi
      · have := Nat.le_of_dvd (by decide : 0 < 11) hi
        omega
      have := Nat.le_of_dvd (by decide : 0 < 13) hi
      omega
    rw [if_neg hout, Finset.sum_empty, add_zero]
    rcases coreValues hcore with he|he|he|he|he|he|he|he
    · exact (hd1 he).elim
    all_goals subst d; norm_num [R]
  have hr : R d = 0 := by
    have h7 : ¬ d ∣ 7 := fun h => hcore (dvd_trans h (by decide : 7 ∣ 1001))
    have h11 : ¬ d ∣ 11 := fun h => hcore (dvd_trans h (by decide : 11 ∣ 1001))
    have h13 : ¬ d ∣ 13 := fun h => hcore (dvd_trans h (by decide : 13 ∣ 1001))
    have h77 : ¬ d ∣ 77 := fun h => hcore (dvd_trans h (by decide : 77 ∣ 1001))
    have h91 : ¬ d ∣ 91 := fun h => hcore (dvd_trans h (by decide : 91 ∣ 1001))
    have h143 : ¬ d ∣ 143 := fun h => hcore (dvd_trans h (by decide : 143 ∣ 1001))
    simp only [R, if_neg h7, if_neg h11, if_neg h13, if_neg h77, if_neg h91, if_neg h143, if_neg hcore, add_zero]
  rw [hr, zero_add]
  by_cases hin : d ∈ S
  · rw [if_pos hin, Finset.sum_singleton]
    have he : (350:ℝ) / d - f d = -1 := by dsimp [f]; ring
    rw [he]
    norm_num
  rw [if_neg hin, Finset.sum_empty, sub_zero]
  have h350 := largeRemaining S m d hm hm7 hs hc hsq (Nat.mem_divisors.mp hd).1 hcore hin
  have hdpos : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  constructor
  · exact le_trans (by norm_num : (-1:ℝ) ≤ 0) (by positivity)
  · apply (div_le_iff₀ hdpos).mpr
    rw [one_mul]
    exact_mod_cast h350

/-- Inclusion-exclusion for 7, 11, 13 followed by the union bound on S. -/
lemma upper_cover (S : Finset ℕ) (m : ℕ)
    (hc : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ∣ 1001 ∨ p ∈ S)
    (f : ℕ → ℝ) (hf : ∀ D, 0 ≤ f D) (hf1 : f 1 = 0) :
    let A := fun d : ℕ => ∑ D ∈ m.divisors.filter (d ∣ ·), f D
    A 1 - A 7 - A 11 - A 13 + A 77 + A 91 + A 143 - A 1001 ≤
      ∑ p ∈ S, A p := by
  dsimp only
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := S)]
  apply Finset.sum_le_sum
  intro D hD
  have nn (p : ℕ) (_ : p ∈ S) : (0 : ℝ) ≤ if p ∣ D then f D else 0 := by
    split
    · exact hf D
    · exact le_rfl
  have hnn := Finset.sum_nonneg nn
  have h77 : 77 ∣ D ↔ 7 ∣ D ∧ 11 ∣ D := by omega
  have h91 : 91 ∣ D ↔ 7 ∣ D ∧ 13 ∣ D := by omega
  have h143 : 143 ∣ D ↔ 11 ∣ D ∧ 13 ∣ D := by omega
  have h1001 : 1001 ∣ D ↔ 7 ∣ D ∧ 11 ∣ D ∧ 13 ∣ D := by omega
  simp only [h77, h91, h143, h1001, one_dvd, if_true]
  by_cases a : 7 ∣ D
  · simp [a]
    linarith only [hnn]
  by_cases b : 11 ∣ D
  · simp [a, b]
    exact hnn
  by_cases c : 13 ∣ D
  · simp [a, b, c]
    exact hnn
  simp only [a, b, c, if_false, false_and, sub_zero, add_zero]
  by_cases h : D = 1
  · simpa only [h, hf1] using hnn
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h
  have hps : p ∈ S := by
    rcases hc p hp (hpd.trans (Nat.mem_divisors.mp hD).1) with hu | hu
    · change p ∣ 7 * (11 * 13) at hu
      rw [hp.dvd_mul, hp.dvd_mul] at hu
      rcases hu with hu | hu | hu
      · have : p = 7 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp hu
        exact (a (this ▸ hpd)).elim
      · have : p = 11 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11)).mp hu
        exact (b (this ▸ hpd)).elim
      · have : p = 13 := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)).mp hu
        exact (c (this ▸ hpd)).elim
    · exact hu
  simpa only [if_pos hpd] using Finset.single_le_sum nn hps


/-- Each projected row costs 2. At 1001, discarding the nonnegative
even sum costs only 1, at the price of doubling that reciprocal. -/
lemma upper (S : Finset ℕ) (m : ℕ) (hm : 0 < m) (hm7 : 1001 ∣ m)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ 53 ≤ p ∧ p ∣ m)
    (hc : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ∣ 1001 ∨ p ∈ S)
    (hn : S.card = 87)
    (hB : (720:ℝ)/1001 - ∑ p ∈ S, (1:ℝ)/p ≥ (2712:ℝ)/10000) :
    jlin (2*m) < 1400 := by
  have ho : Odd m := by
    have h2 : ¬ 2 ∣ m := by
      intro hd
      rcases hc 2 Nat.prime_two hd with h | h
      · norm_num at h
      · have := (hs 2 h).2.1
        omega
    exact Nat.odd_iff.mpr (by omega)
  have hz : Feasible (2*m) 0 := by
    refine ⟨fun _ => 0, fun _ => le_rfl, rfl, ?_⟩
    intro d hd
    simp
  refine lt_of_le_of_lt (b := (1399:ℝ)) ?_ (by norm_num)
  apply csSup_le (s := {x | Feasible (2*m) x}) ⟨0,hz⟩
  intro x hx
  by_cases hx0 : x ≤ 0
  · exact hx0.trans (by norm_num)
  obtain ⟨f, hf, hf1, row⟩ := hx
  let A := fun d : ℕ => ∑ D ∈ m.divisors.filter (d ∣ ·), f D
  have bound (d : ℕ) (hd : d ∣ m) :
      x / 2 * (1 / (d : ℝ)) - 2 ≤ A d ∧
      A d ≤ x / 2 * (1 / (d : ℝ)) + 2 ∧ A d ≤ x / d + 1 := by
    have hmem := Nat.mem_divisors.mpr ⟨hd, hm.ne'⟩
    have h₁ := row d (odd_member hmem)
    have h₂ := row (2*d) (even_member hmem)
    rw [sum_both ho hmem] at h₁
    rw [sum_even ho, Nat.cast_mul, Nat.cast_ofNat] at h₂
    have hn0 : 0 ≤ ∑ D ∈ m.divisors.filter (d ∣ ·), f (2*D) :=
      Finset.sum_nonneg (fun D _ => hf _)
    rw [show x / 2 * (1 / (d : ℝ)) = x / d / 2 by ring]
    rw [show x / (2 * (d : ℝ)) = x / d / 2 by ring] at h₂
    dsimp only [A]
    constructor
    · linarith only [h₁.2,h₂.1]
    constructor
    · linarith only [h₁.1,h₂.2]
    · linarith only [h₁.1,hn0]
  have hsum : ∑ p ∈ S, A p ≤ x / 2 * (∑ p ∈ S, (1:ℝ)/p) + 174 := by
    calc
      _ ≤ ∑ p ∈ S, (x / 2 * (1 / (p : ℝ)) + 2) :=
        Finset.sum_le_sum (fun p hp => (bound p (hs p hp).2.2).2.1)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hn, nsmul_eq_mul]
        norm_num
  have hcov : A 1 - A 7 - A 11 - A 13 + A 77 + A 91 + A 143 - A 1001 ≤
      ∑ p ∈ S, A p := upper_cover S m hc f hf hf1
  have h1 := (bound 1 (one_dvd _)).1
  have h7 := (bound 7 (dvd_trans (by decide : 7 ∣ 1001) hm7)).2.1
  have h11 := (bound 11 (dvd_trans (by decide : 11 ∣ 1001) hm7)).2.1
  have h13 := (bound 13 (dvd_trans (by decide : 13 ∣ 1001) hm7)).2.1
  have h77 := (bound 77 (dvd_trans (by decide : 77 ∣ 1001) hm7)).1
  have h91 := (bound 91 (dvd_trans (by decide : 91 ∣ 1001) hm7)).1
  have h143 := (bound 143 (dvd_trans (by decide : 143 ∣ 1001) hm7)).1
  have h1001 := (bound 1001 hm7).2.2
  have hsl := mul_le_mul_of_nonneg_left hB (le_of_not_ge hx0)
  norm_num at h1 h7 h11 h13 h77 h91 h143 h1001
  linarith only [hsum,hcov,h1,h7,h11,h13,h77,h91,h143,h1001,hsl]

-- The primes from 53 through 563 except 491. We use only the displayed
-- finite list and the facts about it verified below.
def tailList : List ℕ :=
  [53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
   113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
   193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269,
   271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353,
   359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439,
   443, 449, 457, 461, 463, 467, 479, 487, 499, 503, 509, 521, 523, 541,
   547, 557, 563]

def tailSet := tailList.toFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
lemma tail_properties : ∀ p ∈ tailList, Nat.Prime p ∧ 53 ≤ p ∧ p ≤ 563 := by
  decide

set_option maxHeartbeats 500000 in
lemma tail_unique : tailList.Nodup := by decide

lemma tail_count : tailSet.card = 87 := by
  rw [tailSet, List.toFinset_card_of_nodup tail_unique]
  rfl

lemma tail_sum : ∑ p ∈ tailSet, 10000000 / p = 4480541 := by
  rw [tailSet, List.sum_toFinset _ tail_unique]
  decide

lemma tail_prime {p : ℕ} (h : p ∈ tailSet) : Nat.Prime p ∧ 53 ≤ p ∧ p ≤ 563 :=
  tail_properties p (List.mem_toFinset.mp h)

lemma reciprocal_bounds :
    (720:ℝ)/1001 - ∑ p ∈ tailSet, (1:ℝ)/p ≥ (2712:ℝ)/10000 ∧
    (720:ℝ)/1001 - ∑ p ∈ tailSet, (1:ℝ)/p ≤ (2714:ℝ)/10000 := by
  let f (p : ℕ) : ℝ := ((10000000 / p : ℕ) : ℝ)
  have both (p : ℕ) (hp : p ∈ tailSet) :
      f p ≤ 10000000 * (1 / (p : ℝ)) ∧ 10000000 * (1 / (p : ℝ)) ≤ f p + 1 := by
    have h := (tail_prime hp).1.pos
    have hh : (0 : ℝ) < p := by exact_mod_cast h
    rw [← mul_div_assoc, mul_one, le_div_iff₀ hh, div_le_iff₀ hh, add_mul, one_mul]
    unfold f
    constructor
    · exact_mod_cast Nat.div_mul_le_self 10000000 p
    · exact_mod_cast (Nat.lt_div_mul_add (a := 10000000) h).le
  have he : ∑ p ∈ tailSet, f p = 4480541 := by
    unfold f
    exact_mod_cast tail_sum
  have h₁ := Finset.sum_le_sum (s := tailSet) (fun p hp => (both p hp).1)
  have h₂ := Finset.sum_le_sum (s := tailSet) (fun p hp => (both p hp).2)
  rw [← Finset.mul_sum, he] at h₁
  rw [← Finset.mul_sum, Finset.sum_add_distrib, he, Finset.sum_const,
      tail_count, nsmul_eq_mul] at h₂
  constructor <;> linarith

lemma factor_of_product {p : ℕ} (hp : Nat.Prime p) (S : Finset ℕ)
    (hs : ∀ q ∈ S, Nat.Prime q) (h : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at h; exact (hp.not_dvd_one h).elim
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, hp.dvd_mul] at h
    rcases h with h | h
    · have he := (Nat.prime_dvd_prime_iff_eq hp (hs a (Finset.mem_insert_self _ _))).mp h
      exact Finset.mem_insert.mpr (.inl he)
    · exact Finset.mem_insert.mpr (.inr (ih (fun q hq => hs q (Finset.mem_insert_of_mem hq)) h))

lemma squarefree_product (S : Finset ℕ) (hs : ∀ q ∈ S, Nat.Prime q) :
    Squarefree (∏ q ∈ S, q) := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp h
  have he := factor_of_product hp S hs (dvd_trans (dvd_mul_right _ _) h)
  rw [← Finset.mul_prod_erase _ (fun i => i) he] at h
  have hd := Nat.dvd_of_mul_dvd_mul_left hp.pos h
  exact (Finset.notMem_erase p S) (factor_of_product hp (S.erase p)
    (fun q hq => hs q (Finset.mem_of_mem_erase hq)) hd)

lemma core_prime {p : ℕ} (hp : Nat.Prime p) (hd : p ∣ 1001) : p = 7 ∨ p = 11 ∨ p = 13 := by
  change p ∣ 7 * (11 * 13) at hd
  rwa [hp.dvd_mul, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 11),
    Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 13)] at hd

lemma modulus :
    ∃ m : ℕ, 0 < m ∧ Odd m ∧ Squarefree m ∧ 1001 ∣ m ∧
    (∀ p ∈ tailSet, Nat.Prime p ∧ 53 ≤ p ∧ p ∣ m) ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ m → p ∣ 1001 ∨ p ∈ tailSet) := by
  let S := insert 7 (insert 11 (insert 13 tailSet))
  have hs : ∀ p ∈ S, Nat.Prime p := by
    intro p hp
    simp only [S, Finset.mem_insert] at hp
    rcases hp with rfl | rfl | rfl | h
    · decide
    · decide
    · decide
    · exact (tail_prime h).1
  let m := ∏ q ∈ S, q
  have hn : ∀ p, p < 53 → p ∉ tailSet := fun p h hp => (not_le_of_gt h) (tail_prime hp).2.1
  have hprod : m = 1001 * ∏ q ∈ tailSet, q := by
    unfold m S
    rw [Finset.prod_insert (by simp [hn 7 (by decide)]),
      Finset.prod_insert (by simp [hn 11 (by decide)]),
      Finset.prod_insert (hn 13 (by decide))]
    ring
  have hc : ∀ p : ℕ, Nat.Prime p → p ∣ m → p ∣ 1001 ∨ p ∈ tailSet := by
    intro p hp hd
    rw [hprod, hp.dvd_mul] at hd
    exact hd.imp_right (factor_of_product hp tailSet (fun _ hq => (tail_prime hq).1))
  have hm : 0 < m := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun p h => (hs p h).ne_zero))
  have ho : Odd m := by
    apply Nat.not_even_iff_odd.mp
    intro h
    rcases hc 2 Nat.prime_two (even_iff_two_dvd.mp h) with h2 | h2
    · norm_num at h2
    · exact hn 2 (by decide) h2
  refine ⟨m, hm, ho, squarefree_product S hs, hprod.symm ▸ dvd_mul_right _ _, ?_, hc⟩
  intro p hp
  refine ⟨(tail_prime hp).1, (tail_prime hp).2.1, ?_⟩
  rw [hprod]
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun i => i) hp) _

/-- The prime threshold is necessary by prime_necessary above but it is
not sufficient, even on odd squarefree moduli. The seven weights on
nontrivial divisors of 1001 and 87 weights on single primes give level
350. On doubling, the 1001 row obstructs level 1400. This witness omits
3 and 5 and therefore is not an odd primorial tail. -/
theorem witness :
    ∃ m : ℕ, Odd m ∧ Squarefree m ∧ (∀ p : ℕ, Nat.Prime p → p ∣ m → p ≤ 563) ∧
      350 ≤ jlin m ∧ jlin (2*m) < 1400 := by
  obtain ⟨m, hm, ho, sq, hd, hs, hc⟩ := modulus
  obtain ⟨hB, hB'⟩ := reciprocal_bounds
  refine ⟨m, ho, sq, ?_, lower tailSet m hm hd hs hc tail_count hB hB'
    (Nat.squarefree_iff_prime_squarefree.mp sq), upper tailSet m hm hd hs hc tail_count hB⟩
  intro p hp hpm
  rcases hc p hp hpm with h | h
  · have := core_prime hp h
    omega
  · exact (tail_prime h).2.2

-- Negation of the proposed R1.H2, with no dependency on that proposal.
theorem threshold_false :
    ¬ (∀ m : ℕ, Odd m → Squarefree m →
      (∀ p : ℕ, Nat.Prime p → p ∣ m → (p : ℝ) ≤ 2 * jlin m) →
        4 * jlin m ≤ jlin (2 * m)) := by
  intro h
  obtain ⟨m, ho, sq, bound, lo, hi⟩ := witness
  have he := h m ho sq (by
    intro p hp hpm
    have hu : (p : ℝ) ≤ 563 := by exact_mod_cast bound p hp hpm
    linarith)
  linarith

end ThresholdCounter

theorem OMA.solution : OMA.R_mo_67907_R2.H1 := OddSieveProjection.project
