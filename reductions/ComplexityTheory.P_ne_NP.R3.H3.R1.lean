import OMAReductions.R_ComplexityTheory_P_ne_NP_R3
import Mathlib

/-!
# A one-sided counting criterion for Gap-MCSP magnification

The gates, indexing conventions and exponents are those of the parent
reduction by NotoriousPyro. H1 bounds the number of distinct truth tables
even for circuits with all sixteen Boolean gates and arbitrary fan-out.
With r wires, count one zero, r copies, and five genuine binary operations
per unordered pair, propagating each complementation to its consumers.
After removing repeated functions up to negation, all g! permutations
and all 2^g sign patterns give distinct encodings. Topological ranks
are used only in the proof of uniqueness and cost no description bits.
This gives a factorial saving for the full binary basis.
The finite density and existence corollaries in the proof file are
Shannon-type bounds for general functions. They do not place a hard
function in NP.

H2 concerns the cardinality of an acceptance set subject only to positive
tests. No explicit hard table, nor a test of the upper complexity cutoff,
is required. It is an open sufficient condition, not asserted equivalent
to the original lower bound. If it holds, the count forces an accepted
table beyond the upper cutoff.

Credit: @Alexispap
-/

namespace OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R1

/-- Uniform counting bound at every arity and every gate budget. -/
def H1 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let small := fun (n bound : ℕ) (table : List Bool) =>
    ∃ c : Circuit, valid n c ∧ c.1.length ≤ bound ∧
      ∀ x : List Bool, x.length = n →
        run c x = (table[x.foldl (fun a b => 2*a + cond b 1 0) 0]?).getD false
  ∀ (n k : ℕ) (F : Finset (List Bool)),
    (∀ t ∈ F, t.length = 2^n ∧ small n k t) →
    F.card ≤ (∑ g ∈ Finset.range (k+1), ((n+g) + (∑ j : Fin (n+g), j.val*5) + 1)^g * ((n+g)*2) / g.factorial)

/-- Every sufficiently small circuit accepting all easy tables accepts
more distinct tables than the upper-budget description count. -/
def H2 : Prop :=
  let Circuit := List ((Bool → Bool → Bool) × ℕ × ℕ) × ℕ
  let valid := fun (n : ℕ) (c : Circuit) =>
    c.2 < n + c.1.length ∧ ∀ i (hi : i < c.1.length),
      let g := c.1[i]
      g.2.1 < n+i ∧ g.2.2 < n+i
  let run := fun (c : Circuit) (x : List Bool) =>
    let wires := c.1.foldl (fun (w : List Bool) g =>
      w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]) x
    wires[c.2]?.getD false
  let small := fun (n bound : ℕ) (table : List Bool) =>
    ∃ c : Circuit, valid n c ∧ c.1.length ≤ bound ∧
      ∀ x : List Bool, x.length = n →
        run c x = (table[x.foldl (fun a b => 2*a + cond b 1 0) 0]?).getD false
  ∃ q₁ : ℕ, 2 ≤ q₁ ∧ ∀ q ≥ q₁,
    ∀ m₁ ≥ 1, ∃ m ≥ m₁,
    let n := q*m
    ∀ c : Circuit, valid (2^n) c → c.1.length^10 ≤ 2^(11*n) →
      (∀ table : List Bool, table.length = 2^n →
        small n (2^m / (10*n)) table → run c table = true) →
      ∃ F : Finset (List Bool), (∀ t ∈ F, t.length = 2^n ∧ run c t = true) ∧
        (∑ g ∈ Finset.range (2^m+1), ((n+g) + (∑ j : Fin (n+g), j.val*5) + 1)^g * ((n+g)*2) / g.factorial) < F.card

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R3.H3 := by
  intro count growth
  obtain ⟨q₀,hq₀,h⟩ := growth
  refine ⟨q₀,hq₀,?_⟩
  intro q hq m₀ hm₀
  obtain ⟨m,hm,hit⟩ := h q hq m₀ hm₀
  refine ⟨m,hm,?_⟩
  rintro ⟨c,hc,hs,hsol⟩
  obtain ⟨F,hF,hbig⟩ := hit c hc hs (fun t ht => (hsol t ht).1)
  apply (not_lt_of_ge (count (q*m) (2^m) F ?_)) hbig
  intro t ht
  obtain ⟨hlen,htrue⟩ := hF t ht
  refine ⟨hlen,?_⟩
  by_contra hlarge
  exact Bool.noConfusion (htrue.symm.trans ((hsol t hlen).2 hlarge))

end OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R1
