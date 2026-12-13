import OMAReductions.R_opg_odd_incongruent_covering_systems_R2
import Mathlib

/-!
For a fixed modulus m, all hits along x + d t have the same remainder
modulo q = m / gcd(m,d). Thus t ↦ t / q injects the hits into the first
L / q natural numbers. Sum the resulting bounds over the classes.
-/

open Finset

theorem OMA.solution : OMA.R_opg_odd_incongruent_covering_systems_R2.H1 := by
  classical
  intro T a x d L hmod hcov
  let hits := fun m : ℕ => (range L).filter fun t =>
    x + ↑(d * t) ≡ a m [ZMOD (m : ℤ)]
  have hsub : range L ⊆ T.biUnion hits := by
    intro t ht
    obtain ⟨m, hm, hy⟩ := hcov t (mem_range.mp ht)
    exact mem_biUnion.mpr ⟨m, hm, mem_filter.mpr ⟨ht, hy⟩⟩
  calc
    L = (range L).card := (card_range _).symm
    _ ≤ (T.biUnion hits).card := card_le_card hsub
    _ ≤ ∑ m ∈ T, (hits m).card := card_biUnion_le
    _ ≤ ∑ m ∈ T, L / (m / Nat.gcd m d) := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hm0, hmd⟩ := hmod m hm
      let q := m / Nat.gcd m d
      have hq : 0 < q := Nat.div_pos
        (Nat.le_of_dvd hm0 (Nat.gcd_dvd_left m d)) (Nat.gcd_pos_of_pos_left d hm0)
      have hd : q ∣ L := dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m d)) hmd
      change (hits m).card ≤ L / q
      rw [← card_range (L / q)]
      apply card_le_card_of_injOn (fun t => t / q)
      · intro t ht
        apply mem_range.mpr
        rw [Nat.div_lt_iff_lt_mul hq, Nat.div_mul_cancel hd]
        exact mem_range.mp (mem_filter.mp ht).1
      · intro t ht u hu he
        change t / q = u / q at he
        have hhit : ∀ i ∈ hits m, x + ↑(d * i) ≡ a m [ZMOD (m : ℤ)] := by
          intro i hi
          exact (mem_filter.mp hi).2
        have hprod : d * t ≡ d * u [MOD m] := by
          apply Int.natCast_modEq_iff.mp
          exact (Int.ModEq.refl x).add_left_cancel
            ((hhit t ht).trans (hhit u hu).symm)
        have hrem : t % q = u % q := hprod.cancel_left_div_gcd hm0
        calc
          t = t % q + q * (t / q) := (Nat.mod_add_div t q).symm
          _ = u % q + q * (u / q) := by rw [he, hrem]
          _ = u := Nat.mod_add_div u q
