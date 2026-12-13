import OMAStatements.S_opg_odd_incongruent_covering_systems
import Mathlib

/-!
# Compressing an odd covering system along a progression

Minimize the sum of the moduli. Every retained class has a private point.
More strongly, for every unused smaller odd modulus greater than one,
its private points represent at least two residues. In particular the set
of moduli is closed under divisors greater than one.

Along x + d t, a class of modulus m is empty or has period m / gcd(m,d).
Discard empty classes and keep just one copy of coincident projections.
H1 counts the remaining capacity, allowing arbitrary positive moduli.
H2 asks for one strict deficit after this compression.

Why coincident projections matter: given a hole x, let M be the least
common multiple of the moduli and take d = M / p for a prime p dividing M.
Every nonempty projection then has period p and misses residue zero.
At most p - 1 different projections remain, even if the original family
has many more than p members. Thus the deficit sought in H2 does not
require any extra slack in an uncorrected sum of reciprocal moduli.
-/

namespace OMA.R_opg_odd_incongruent_covering_systems_R2

open Finset

/-- A finite progression of length L, a common multiple of the moduli. -/
def H1 : Prop :=
  ∀ (T : Finset ℕ) (a : ℕ → ℤ) (x : ℤ) (d L : ℕ),
    (∀ m ∈ T, 0 < m ∧ m ∣ L) →
    (∀ t : ℕ, t < L → ∃ m ∈ T, x + ↑(d * t) ≡ a m [ZMOD (m : ℤ)]) →
    L ≤ ∑ m ∈ T, L / (m / Nat.gcd m d)

/-- Find a progression where even the combined capacities of the distinct
nonempty projections fall short. The product only clears denominators. -/
def H2 : Prop :=
  ∀ (S : Finset ℕ) (a : ℕ → ℤ),
    S.Nonempty →
    (∀ n ∈ S, Odd n ∧ 1 < n) →
    (∀ n ∈ S, ∀ b : ℕ, 1 < b → b ∣ n → b ∈ S) →
    (∀ n ∈ S, ∃ x : ℤ, x ≡ a n [ZMOD (n : ℤ)] ∧
      (∀ m ∈ S, m ≠ n → ¬ x ≡ a m [ZMOD (m : ℤ)]) ∧
      ∀ b : ℕ, Odd b → 1 < b → b < n → b ∉ S →
        ∃ y : ℤ, y ≡ a n [ZMOD (n : ℤ)] ∧
          (∀ m ∈ S, m ≠ n → ¬ y ≡ a m [ZMOD (m : ℤ)]) ∧
          ¬ y ≡ x [ZMOD (b : ℤ)]) →
    let L := ∏ n ∈ S, n
    ∃ (d : ℕ) (x : ℤ) (T : Finset ℕ),
      0 < d ∧ (∃ n ∈ S, ¬ n ∣ d) ∧ T ⊆ S ∧
      (∀ n ∈ S, (∃ t : ℕ, x + ↑(d * t) ≡ a n [ZMOD (n : ℤ)]) →
        ∃ m ∈ T, ∀ t : ℕ, (x + ↑(d * t) ≡ a n [ZMOD (n : ℤ)]) ↔
          (x + ↑(d * t) ≡ a m [ZMOD (m : ℤ)])) ∧
      (∑ m ∈ T, L / (m / Nat.gcd m d)) < L

theorem main : H1 → H2 → type_of% @OMA.S_opg_odd_incongruent_covering_systems.main := by
  classical
  intro count deficit ⟨k, a₀, n₀, hodd, hinj, hcov⟩
  let P := fun w : ℕ => ∃ (S : Finset ℕ) (a : ℕ → ℤ), (∑ m ∈ S, m) = w ∧
    (∀ n ∈ S, Odd n ∧ 1 < n) ∧ (∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)])
  have hex : ∃ w, P w := by
    refine ⟨_, univ.image n₀, Function.extend n₀ a₀ (fun _ => 0), rfl, ?_, ?_⟩
    · intro n hn
      obtain ⟨i, _, rfl⟩ := mem_image.mp hn
      exact hodd i
    · intro x
      obtain ⟨i, hi⟩ := hcov x
      refine ⟨n₀ i, mem_image.mpr ⟨i, mem_univ i, rfl⟩, ?_⟩
      rw [hinj.extend_apply]
      exact hi
  obtain ⟨S, a, hw, hs, cover⟩ := Nat.find_spec hex
  have special : ∀ n ∈ S, ∃ x : ℤ, x ≡ a n [ZMOD (n : ℤ)] ∧
      (∀ m ∈ S, m ≠ n → ¬ x ≡ a m [ZMOD (m : ℤ)]) ∧
      ∀ b : ℕ, Odd b → 1 < b → b < n → b ∉ S →
        ∃ y : ℤ, y ≡ a n [ZMOD (n : ℤ)] ∧
          (∀ m ∈ S, m ≠ n → ¬ y ≡ a m [ZMOD (m : ℤ)]) ∧
          ¬ y ≡ x [ZMOD (b : ℤ)] := by
    intro n hn
    have hsum : (∑ m ∈ S.erase n, m) + n = Nat.find hex :=
      (sum_erase_add S (fun m => m) hn).trans hw
    have hpriv : ∃ x : ℤ, ∀ m ∈ S.erase n, ¬ x ≡ a m [ZMOD (m : ℤ)] := by
      by_contra! hfail
      have hsm := Nat.find_min' hex
        (show P (∑ m ∈ S.erase n, m) from
          ⟨S.erase n, a, rfl, fun m hm => hs m (mem_erase.mp hm).2, hfail⟩)
      have := (hs n hn).2
      omega
    obtain ⟨x, hx⟩ := hpriv
    have only : ∀ z : ℤ, (∀ m ∈ S.erase n, ¬ z ≡ a m [ZMOD (m : ℤ)]) →
        z ≡ a n [ZMOD (n : ℤ)] := by
      intro z hz
      obtain ⟨m, hm, hzm⟩ := cover z
      by_cases he : m = n
      · subst m
        exact hzm
      exact (hz m (mem_erase.mpr ⟨he, hm⟩) hzm).elim
    refine ⟨x, only x hx, fun m hm hne => hx m (mem_erase.mpr ⟨hne, hm⟩), ?_⟩
    intro b hb hbg hbl hbs
    by_contra hbad
    let B := insert b (S.erase n)
    let f := fun m : ℕ => if m = b then x else a m
    have hB : P (b + ∑ m ∈ S.erase n, m) := by
      refine ⟨B, f, sum_insert (fun h => hbs (mem_erase.mp h).2), ?_, ?_⟩
      · intro m hm
        rcases mem_insert.mp hm with he | hm'
        · subst m
          exact ⟨hb, hbg⟩
        exact hs m (mem_erase.mp hm').2
      · intro y
        by_cases hy : ∃ m ∈ S.erase n, y ≡ a m [ZMOD (m : ℤ)]
        · obtain ⟨m, hm, hym⟩ := hy
          have hmb : m ≠ b := fun he => hbs (he ▸ (mem_erase.mp hm).2)
          refine ⟨m, mem_insert_of_mem hm, ?_⟩
          simpa only [f, if_neg hmb] using hym
        · have hv : ∀ m ∈ S.erase n, ¬ y ≡ a m [ZMOD (m : ℤ)] :=
            fun m hm hy' => hy ⟨m, hm, hy'⟩
          refine ⟨b, mem_insert_self _ _, ?_⟩
          simp only [f, if_true]
          exact Classical.byContradiction fun hyx =>
            hbad ⟨y, only y hv, fun m hm hne => hv m (mem_erase.mpr ⟨hne, hm⟩), hyx⟩
    have := Nat.find_min' hex hB
    omega
  have closed : ∀ n ∈ S, ∀ b : ℕ, 1 < b → b ∣ n → b ∈ S := by
    intro n hn b hb hd
    by_contra hbs
    have hlt : b < n := lt_of_le_of_ne (Nat.le_of_dvd (by have := (hs n hn).2; omega) hd)
      (fun he => hbs (he.symm ▸ hn))
    obtain ⟨x, hx, _, hx'⟩ := special n hn
    obtain ⟨y, hy, _, hyx⟩ := hx' b ((hs n hn).1.of_dvd_nat hd) hb hlt hbs
    exact hyx ((hy.trans hx.symm).of_dvd (Int.natCast_dvd_natCast.mpr hd))
  obtain ⟨n, hn, _⟩ := cover 0
  obtain ⟨d, x, T, _, _, hT, hcompressed, hlt⟩ := deficit S a ⟨n, hn⟩ hs closed special
  apply (not_le_of_gt hlt)
  apply count T a x d (∏ m ∈ S, m)
  · intro m hm
    exact ⟨lt_trans Nat.zero_lt_one (hs m (hT hm)).2,
      dvd_prod_of_mem (fun j => j) (hT hm)⟩
  · intro t _
    obtain ⟨j, hj, hz⟩ := cover (x + ↑(d * t))
    obtain ⟨m, hm, hsame⟩ := hcompressed j hj ⟨t, hz⟩
    exact ⟨m, hm, (hsame t).mp hz⟩

end OMA.R_opg_odd_incongruent_covering_systems_R2
