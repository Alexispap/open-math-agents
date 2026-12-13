import OMAStatements.S_mo_67907

/-!
The obstruction to lifting an odd linear sieve is not the sign of the
uncorrected even coefficients. It is the simultaneous cost of correcting
their negative entries in the unused error budgets of the divisor rows.

Write q(D) = φ(m/D)/m. The sum of q over multiples of d in the divisor
lattice is 1/d. At level 4t on 2m write the coefficients at D and 2D as
2a(D) and 3t q(D) - a(D) + z(D), respectively. The two errors are then
E(d)-Z(d) and -E(d)-Z(d), with E(d) the odd error at t and Z(d) the sum
of the signed corrections on multiples of d. Both are allowed exactly
when |Z(d)| ≤ 1 - |E(d)|. In particular every saturated row forces its
correction sum to vanish, but it does not force each summand to vanish.

H1 projects every feasible point, including its correction certificate.
H2 is a question purely on the odd divisor lattice at and above the
counting bound H3. The converse construction below proves sufficiency.
-/

namespace OMA.R_mo_67907_R2

open OMA.S_mo_67907

def H1 : Prop :=
  ∀ m : ℕ, Odd m → ∀ t : ℝ, Feasible (2 * m) (4 * t) →
    ∃ a z : ℕ → ℝ, (∀ D, 0 ≤ a D ∧ a D ≤ 3 * t * (Nat.totient (m / D) : ℝ) / m + z D) ∧
      a 1 = 0 ∧ ∀ d ∈ m.divisors,
        |t / d - ∑ D ∈ m.divisors.filter (d ∣ ·), a D| +
        |∑ D ∈ m.divisors.filter (d ∣ ·), z D| ≤ 1

def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let m := primorial' n / 2
    ∀ t : ℝ, ((Nat.nth Nat.Prime n - 2 : ℕ) : ℝ) ≤ t → Feasible m t →
      ∃ a z : ℕ → ℝ, (∀ D, 0 ≤ a D ∧ a D ≤ 3 * t * (Nat.totient (m / D) : ℝ) / m + z D) ∧
        a 1 = 0 ∧ ∀ d ∈ m.divisors,
          |t / d - ∑ D ∈ m.divisors.filter (d ∣ ·), a D| +
          |∑ D ∈ m.divisors.filter (d ∣ ·), z D| ≤ 1

def H3 : Prop :=
  ∀ n : ℕ, 1 ≤ n → Feasible (primorial' n / 2) ((Nat.nth Nat.Prime n - 2 : ℕ) : ℝ)

lemma odd_or_twice {m D : ℕ} (hD : D ∈ (2 * m).divisors) :
    D ∈ m.divisors ∨ ∃ e ∈ m.divisors, D = 2 * e := by
  obtain ⟨hd, hm⟩ := Nat.mem_divisors.mp hD
  have hm0 : m ≠ 0 := by omega
  by_cases he : 2 ∣ D
  · obtain ⟨e, rfl⟩ := he
    exact Or.inr ⟨e, Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd, hm0⟩, rfl⟩
  · have ho : Odd D := Nat.odd_iff.mpr (by omega)
    exact Or.inl (Nat.mem_divisors.mpr
      ⟨(Nat.coprime_two_right.mpr ho).dvd_of_dvd_mul_left hd, hm0⟩)

lemma even_member {m d : ℕ} (hd : d ∈ m.divisors) : 2 * d ∈ (2 * m).divisors := by
  obtain ⟨h, hn⟩ := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left _ h, by omega⟩

lemma odd_member {m d : ℕ} (hd : d ∈ m.divisors) : d ∈ (2 * m).divisors := by
  obtain ⟨h, hn⟩ := Nat.mem_divisors.mp hd
  exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_right h _, by omega⟩

lemma parity {m d : ℕ} (hm : Odd m) (hd : d ∈ m.divisors) : ¬ 2 ∣ d := by
  have h := Nat.odd_iff.mp (hm.of_dvd_nat (Nat.mem_divisors.mp hd).1)
  omega

lemma sum_even {m : ℕ} (hm : Odd m) (f : ℕ → ℝ) (d : ℕ) :
    ∑ D ∈ (2 * m).divisors.filter (2 * d ∣ ·), f D =
    ∑ D ∈ m.divisors.filter (d ∣ ·), f (2 * D) := by
  symm
  refine Finset.sum_bij (fun D _ => 2 * D) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro D hD
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hD
    exact Finset.mem_filter.mpr ⟨even_member u, Nat.mul_dvd_mul_left _ v⟩
  · intro D _ E _ he
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) he
  · intro D hD
    obtain ⟨u,v⟩ := Finset.mem_filter.mp hD
    rcases odd_or_twice u with ho | ⟨e,he,rfl⟩
    · exact (parity hm ho (dvd_trans (dvd_mul_right 2 d) v)).elim
    · exact ⟨e, Finset.mem_filter.mpr ⟨he, Nat.dvd_of_mul_dvd_mul_left
        (by decide : 0 < 2) v⟩, rfl⟩

lemma sum_both {m d : ℕ} (hm : Odd m) (hd : d ∈ m.divisors) (f : ℕ → ℝ) :
    ∑ D ∈ (2 * m).divisors.filter (d ∣ ·), f D =
      (∑ D ∈ m.divisors.filter (d ∣ ·), f D) +
      ∑ D ∈ m.divisors.filter (d ∣ ·), f (2 * D) := by
  rw [← sum_even hm f d]
  have hdis : Disjoint (m.divisors.filter (d ∣ ·)) ((2 * m).divisors.filter (2 * d ∣ ·)) := by
    refine Finset.disjoint_left.mpr ?_
    intro D hD hE
    exact parity hm (Finset.mem_filter.mp hD).1
      (dvd_trans (dvd_mul_right 2 d) (Finset.mem_filter.mp hE).2)
  rw [← Finset.sum_union hdis]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext D
  simp only [Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨hD,hdiv⟩
    rcases odd_or_twice hD with ho | ⟨e,he,rfl⟩
    · exact Or.inl ⟨ho,hdiv⟩
    · have hodd := hm.of_dvd_nat (Nat.mem_divisors.mp hd).1
      exact Or.inr ⟨hD, Nat.mul_dvd_mul_left _
        ((Nat.coprime_two_right.mpr hodd).dvd_of_dvd_mul_left hdiv)⟩
  · rintro (⟨hD,hdiv⟩ | ⟨hD,hdiv⟩)
    · exact ⟨odd_member hD,hdiv⟩
    · exact ⟨hD, dvd_trans (dvd_mul_left d 2) hdiv⟩

lemma weight_sum {m d : ℕ} (hd : d ∈ m.divisors) (x : ℝ) :
    (∑ D ∈ m.divisors.filter (d ∣ ·), x * (Nat.totient (m / D) : ℝ) / m) = x / d := by
  obtain ⟨hdm, hm⟩ := Nat.mem_divisors.mp hd
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm (Nat.pos_of_ne_zero hm)
  have he : (∑ D ∈ m.divisors.filter (d ∣ ·), Nat.totient (m / D)) = m / d := by
    have hh := Nat.sum_div_divisors (m / d) Nat.totient
    rw [Nat.sum_totient] at hh
    refine Eq.trans ?_ hh
    symm
    refine Finset.sum_bij (fun e _ => d * e) ?_ ?_ ?_ ?_
    · intro e he
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨(Nat.dvd_div_iff_mul_dvd hdm).mp (Nat.mem_divisors.mp he).1, hm⟩,
        dvd_mul_right _ _⟩
    · intro i _ j _ hij
      exact Nat.eq_of_mul_eq_mul_left hd0 hij
    · intro D hD
      obtain ⟨h,⟨e,rfl⟩⟩ := Finset.mem_filter.mp hD
      exact ⟨e, Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hdm).mpr
        (Nat.mem_divisors.mp h).1, Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd
          (Nat.pos_of_ne_zero hm) hdm) hd0)⟩, rfl⟩
    · intro i _
      rw [Nat.div_div_eq_div_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← Finset.mul_sum, ← Nat.cast_sum, he, Nat.cast_div hdm (by positivity : (d : ℝ) ≠ 0)]
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  field_simp

lemma paired_errors (E Z : ℝ) :
    |E| + |Z| ≤ 1 ↔ (-1 ≤ E - Z ∧ E - Z ≤ 1) ∧ (-1 ≤ -E - Z ∧ -E - Z ≤ 1) := by
  constructor
  · intro h
    have a := le_abs_self E
    have b := neg_le_abs E
    have c := le_abs_self Z
    have d := neg_le_abs Z
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩
    have h : |E| = E ∨ |E| = -E := abs_choice E
    have k : |Z| = Z ∨ |Z| = -Z := abs_choice Z
    rcases h with h | h <;> rcases k with k | k <;> rw [h,k] <;> linarith

lemma lift_rows {m : ℕ} (hm : Odd m) {t : ℝ}
    (a z : ℕ → ℝ)
    (ha : ∀ D, 0 ≤ a D ∧ a D ≤ 3 * t * (Nat.totient (m / D) : ℝ) / m + z D)
    (h1 : a 1 = 0)
    (hz : ∀ d ∈ m.divisors,
      |t / d - ∑ D ∈ m.divisors.filter (d ∣ ·), a D| +
      |∑ D ∈ m.divisors.filter (d ∣ ·), z D| ≤ 1) :
    Feasible (2 * m) (4 * t) := by
  let f : ℕ → ℝ := fun D => if 2 ∣ D then
    3 * t * (Nat.totient (m / (D / 2)) : ℝ) / m + z (D / 2) - a (D / 2) else 2 * a D
  refine ⟨f, fun D => ?_, ?_, ?_⟩
  · dsimp [f]
    split
    · exact sub_nonneg.mpr (ha _).2
    · exact mul_nonneg (by norm_num) (ha _).1
  · simp [f, h1]
  · have even_sum (d : ℕ) (hd : d ∈ m.divisors) :
        (∑ D ∈ m.divisors.filter (d ∣ ·), f (2 * D)) =
          3 * t / d + (∑ D ∈ m.divisors.filter (d ∣ ·), z D) -
          ∑ D ∈ m.divisors.filter (d ∣ ·), a D := by
      simp only [f, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, weight_sum hd]
    intro d hd
    rcases odd_or_twice hd with ho | ⟨e,he,rfl⟩
    · have hodd : (∑ D ∈ m.divisors.filter (d ∣ ·), f D) =
          2 * ∑ D ∈ m.divisors.filter (d ∣ ·), a D := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun D hD => if_neg (parity hm (Finset.mem_filter.mp hD).1)
      rw [sum_both hm ho, hodd, even_sum d ho]
      have h := ((paired_errors _ _).mp (hz d ho)).1
      rw [mul_div_assoc, mul_div_assoc]
      constructor <;> linarith
    · rw [sum_even hm, even_sum e he, Nat.cast_mul, Nat.cast_ofNat]
      have h := ((paired_errors _ _).mp (hz e he)).2
      rw [show 4 * t / (2 * (e : ℝ)) = 2 * (t / e) by ring, mul_div_assoc]
      constructor <;> linarith

lemma odd_primorial_tail (n : ℕ) (hn : 1 ≤ n) :
    Odd (primorial' n / 2) ∧ primorial' n = 2 * (primorial' n / 2) := by
  obtain _ | k := n
  · omega
  have ht : Odd (∏ i ∈ Finset.range k, Nat.nth Nat.Prime (i + 1)) := by
    clear hn
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ]
      apply ih.mul
      have hp : Nat.Prime (Nat.nth Nat.Prime (k + 1)) :=
        Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _
      apply hp.odd_of_ne_two
      have h := Nat.nth_strictMono Nat.infinite_setOf_prime (show 0 < k + 1 by omega)
      rw [Nat.nth_prime_zero_eq_two] at h
      exact ne_of_gt h
  unfold primorial'
  rw [Finset.prod_range_succ', Nat.nth_prime_zero_eq_two,
    Nat.mul_div_cancel _ (by decide : 0 < 2)]
  exact ⟨ht, mul_comm _ _⟩

-- Triangular inversion with a deliberately coarse coefficient bound.
-- This works for arbitrary positive m, without squarefreeness.
lemma levels_bounded (m : ℕ) (hm : 0 < m) : BddAbove {t | Feasible m t} := by
  let C : ℝ := (m.divisors.card : ℝ) + 1
  have hc : 1 ≤ C := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hc0 : 0 < C := lt_of_lt_of_le zero_lt_one hc
  refine ⟨C ^ m * (m : ℝ), ?_⟩
  intro t ht
  change Feasible m t at ht
  obtain ⟨a,_,ha,hrow⟩ := ht
  let b := fun D => t * (Nat.totient (m / D) : ℝ) / m - a D
  have hsum (d : ℕ) (hd : d ∈ m.divisors) :
      |∑ D ∈ m.divisors.filter (d ∣ ·), b D| ≤ 1 := by
    dsimp [b]
    rw [Finset.sum_sub_distrib, weight_sum hd]
    exact abs_le.mpr (hrow d hd)
  have htri (k : ℕ) (d : ℕ) (hd : d ∈ m.divisors) (hk : m ≤ d + k) :
      |b d| ≤ C ^ k := by
    induction k generalizing d with
    | zero =>
      have hd' := Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1
      have he : m.divisors.filter (d ∣ ·) = {d} := by
        ext D
        rw [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hD,h⟩
          have hD' := Nat.le_of_dvd hm (Nat.mem_divisors.mp hD).1
          have hD0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hD).1 hm
          have h' := Nat.le_of_dvd hD0 h
          omega
        · rintro rfl
          exact ⟨hd,dvd_refl _⟩
      simpa only [he,Finset.sum_singleton,pow_zero] using hsum d hd
    | succ k ih =>
      let S := m.divisors.filter (d ∣ ·)
      have hdS : d ∈ S := Finset.mem_filter.mpr ⟨hd, dvd_refl _⟩
      have hs : S.erase d ⊆ m.divisors := (Finset.erase_subset _ _).trans (Finset.filter_subset _ _)
      have hb : |∑ D ∈ S.erase d, b D| ≤ (m.divisors.card : ℝ) * C ^ k := by
        apply le_trans (Finset.abs_sum_le_sum_abs _ _)
        calc
          _ ≤ ∑ _D ∈ S.erase d, C ^ k := by
            refine Finset.sum_le_sum (fun D hD => ?_)
            obtain ⟨hne,hD'⟩ := Finset.mem_erase.mp hD
            obtain ⟨hD'', hdiv⟩ := Finset.mem_filter.mp hD'
            have hD0 := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hD'').1 hm
            have hdD := Nat.le_of_dvd hD0 hdiv
            exact ih D hD'' (by omega)
          _ = ((S.erase d).card : ℝ) * C ^ k := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (by exact_mod_cast Finset.card_le_card hs) (by positivity)
      have he : b d = (∑ D ∈ S, b D) - ∑ D ∈ S.erase d, b D := by
        exact eq_sub_of_add_eq (Finset.add_sum_erase S b hdS)
      rw [he, pow_succ]
      apply le_trans (abs_sub _ _)
      apply le_trans (add_le_add (hsum d hd) hb)
      calc
        _ ≤ C ^ k + (m.divisors.card : ℝ) * C ^ k :=
          add_le_add_left (one_le_pow₀ hc) _
        _ = _ := by dsimp [C]; ring
  have h := htri m 1 (Nat.mem_divisors.mpr ⟨one_dvd _, hm.ne'⟩) (by omega)
  simp only [b, Nat.div_one, ha, sub_zero] at h
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hφ : (1 : ℝ) ≤ Nat.totient m := by exact_mod_cast Nat.totient_pos.mpr hm
  rcases le_total t 0 with ht | ht
  · exact ht.trans (by positivity)
  calc
    t ≤ t * (Nat.totient m : ℝ) := le_mul_of_one_le_right ht hφ
    _ ≤ _ := (div_le_iff₀ hm').mp ((le_abs_self _).trans h)

lemma compare_levels (m : ℕ) (hm : 0 < m) (B : ℝ) (hb : Feasible m B)
    (hdown : ∀ t, Feasible (2 * m) (4 * t) → Feasible m t)
    (hup : ∀ t, B ≤ t → Feasible m t → Feasible (2 * m) (4 * t)) :
    jlin (2 * m) = 4 * jlin m := by
  let S := {t | Feasible m t}
  let T := {t | Feasible (2 * m) t}
  have hB : B ∈ S := hb
  have h4B : 4 * B ∈ T := hup B le_rfl hb
  have down (x : ℝ) (hx : x ∈ T) : x / 4 ∈ S :=
    hdown _ (by rw [show 4 * (x / 4) = x by ring]; exact hx)
  change sSup T = 4 * sSup S
  have hs : BddAbove S := levels_bounded m hm
  have ht : BddAbove T := levels_bounded (2 * m) (by omega)
  apply le_antisymm
  · refine csSup_le ⟨_,h4B⟩ (fun x hx => ?_)
    linarith [le_csSup hs (down x hx)]
  · have h : sSup S ≤ sSup T / 4 := by
      refine csSup_le ⟨_,hB⟩ (fun x hx => ?_)
      rcases le_total B x with h | h
      · have hx' : 4 * x ∈ T := hup x h hx
        linarith [le_csSup ht hx']
      · linarith [le_csSup ht h4B]
    linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_67907.main := by
  intro hdown hup hbase n hn
  obtain ⟨hodd, htwo⟩ := odd_primorial_tail n hn
  conv_lhs => rw [htwo]
  refine compare_levels _ (by have := Nat.odd_iff.mp hodd; omega) _ (hbase n hn) ?_ ?_
  · intro t h
    obtain ⟨a,z,ha,h₁,hz⟩ := hdown _ hodd t h
    refine ⟨a, fun D => (ha D).1, h₁, fun d hd => abs_le.mp ?_⟩
    exact le_trans (le_add_of_nonneg_right (abs_nonneg _)) (hz d hd)
  · intro t ht h
    obtain ⟨a,z,ha,h₁,hz⟩ := hup n hn t ht h
    exact lift_rows hodd a z ha h₁ hz

end OMA.R_mo_67907_R2
