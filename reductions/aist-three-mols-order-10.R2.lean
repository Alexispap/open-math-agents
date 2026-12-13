import OMAStatements.S_aist_three_mols_order_10
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.BigOperators

/-!
# Three orthogonal Latin squares of order ten via an 89-word packing

Use the usual orthogonal array with columns for row, column and the three
symbols. In each square relabel the symbols so that the first row is the
identity. This fixes ten words and forbids all repetitions among the last
four entries in the other words. Delete the fixed row and any one further
word. This leaves 89 words, each from just 9 * 10 * 9 * 8 * 7 choices.

Conversely, no compatibility test on the last missing word is needed.
Restore the fixed row, then apply H1: in every two-column projection only
one pair is missing, and its coordinates depend on the individual columns
alone, by summation. Thus the same word completes all ten projections.
The remaining open task H2 is a packing problem, with no graph-coloring
or completion constraints. The converse is proved in normalize below.

For the orthogonal array viewpoint see Rosin, arXiv:2611.16299, Section 4.
Credit: @Alexispap
-/

namespace OMA.R_aist_three_mols_order_10_R2

/-- One-hole completion of a strength-two packing over an arbitrary finite
additive alphabet. Every added symbol is computed in its own column. -/
def H1 : Prop :=
  ∀ (R I A : Type) [Fintype R] [Fintype A] [AddCommGroup A],
    Fintype.card R + 1 = Fintype.card A * Fintype.card A →
    ∀ C : R → I → A,
    (∀ i j, i ≠ j → Function.Injective (fun r => (C r i, C r j))) →
    let D : Option R → I → A := fun r i =>
      match r with
      | none => Fintype.card A • (∑ a : A, a) - ∑ x : R, C x i
      | some x => C x i
    ∀ i j, i ≠ j → Function.Bijective (fun r => (D r i, D r j))

/-- Search over 89 words in the alphabet of nonzero row labels followed by an
ordered four-tuple of distinct symbols. No pair of columns repeats a value pair.
The column labels are row (none), column (some none), and each of the three
squares (some (some i)). -/
def H2 : Prop :=
  ∃ C : Fin 89 → Option (Option (Fin 3)) → Fin 10,
    (∀ x, C x none ≠ 0) ∧
    (∀ x, Function.Injective (fun i => C x (some i))) ∧
    ∀ i j, i ≠ j → Function.Injective (fun x => (C x i, C x j))

/-- The excluded words from row zero can be restored without any conflicts. -/
lemma restore (h : H2) :
    ∃ B : Fin 10 ⊕ Fin 89 → Option (Option (Fin 3)) → Fin 10,
      ∀ i j, i ≠ j → Function.Injective (fun x => (B x i, B x j)) := by
  obtain ⟨C, hrow, hword, hpair⟩ := h
  let Z (t : Fin 10) : Option (Option (Fin 3)) → Fin 10 := fun i =>
    match i with
    | none => 0
    | some _ => t
  have sep (t : Fin 10) (x : Fin 89) (i j : Option (Option (Fin 3)))
      (hne : i ≠ j) (h : (Z t i, Z t j) = (C x i, C x j)) : False := by
    have hi := congrArg Prod.fst h
    have hj := congrArg Prod.snd h
    cases i with
    | none => exact hrow x hi.symm
    | some a =>
      cases j with
      | none => exact hrow x hj.symm
      | some b =>
        have ha : t = C x (some a) := hi
        have hb : t = C x (some b) := hj
        exact hne (congrArg some (hword x (ha.symm.trans hb)))
  refine ⟨Sum.elim Z C, ?_⟩
  intro i j hne
  rintro (t|x) (u|y) h
  · apply congrArg Sum.inl
    cases i with
    | some _ => exact congrArg Prod.fst h
    | none =>
      cases j with
      | none => exact (hne rfl).elim
      | some _ => exact congrArg Prod.snd h
  · exact (sep t y i j hne h).elim
  · exact (sep u x i j hne h.symm).elim
  · exact congrArg Sum.inr (hpair i j hne h)

/-- Read a complete array as three Latin squares using its row/column coordinates. -/
lemma read_array {R : Type} (D : R → Option (Option (Fin 3)) → Fin 10)
    (hd : ∀ i j, i ≠ j → Function.Bijective (fun x => (D x i, D x j))) :
    type_of% @OMA.S_aist_three_mols_order_10.main := by
  let e := Equiv.ofBijective _ (hd none (some none) (by simp))
  let L (i : Fin 3) (r c : Fin 10) := D (e.symm (r, c)) (some (some i))
  have hr (r c : Fin 10) : D (e.symm (r,c)) none = r :=
    congrArg Prod.fst (e.apply_symm_apply (r,c))
  have hc (r c : Fin 10) : D (e.symm (r,c)) (some none) = c :=
    congrArg Prod.snd (e.apply_symm_apply (r,c))
  refine ⟨L, ?_, ?_⟩
  · intro i
    constructor
    · intro r
      apply Finite.injective_iff_bijective.mp
      intro c d h
      have hh := (hd none (some (some i)) (by simp)).1
        (Prod.ext ((hr r c).trans (hr r d).symm) h)
      exact congrArg Prod.snd (e.symm.injective hh)
    · intro c
      apply Finite.injective_iff_bijective.mp
      intro r s h
      have hh := (hd (some none) (some (some i)) (by simp)).1
        (Prod.ext ((hc r c).trans (hc s c).symm) h)
      exact congrArg Prod.fst (e.symm.injective hh)
  · intro i j hij
    apply Finite.injective_iff_bijective.mp
    intro x y h
    apply e.symm.injective
    exact (hd (some (some i)) (some (some j)) (by simp [hij])).1 h

theorem main : H1 → H2 → type_of% @OMA.S_aist_three_mols_order_10.main := by
  intro complete pack
  obtain ⟨B, hb⟩ := restore pack
  have he := complete (Fin 10 ⊕ Fin 89) (Option (Option (Fin 3))) (Fin 10)
    (by simp) B hb
  exact read_array _ he

/-- No solutions are excluded. Relabel the symbols separately in each square to
make the first row the identity. Then any 89 of the other 90 cells work. -/
theorem normalize : (type_of% @OMA.S_aist_three_mols_order_10.main) → H2 := by
  rintro ⟨L, hl, ho⟩
  let e (i : Fin 3) := Equiv.ofBijective (L i 0) ((hl i).1 0)
  let P (x : Fin 10 × Fin 10) : Option (Option (Fin 3)) → Fin 10 := fun j =>
    match j with
    | none => x.1
    | some none => x.2
    | some (some i) => (e i).symm (L i x.1 x.2)
  have get {x y : Fin 10 × Fin 10} (i : Fin 3)
      (h : P x (some (some i)) = P y (some (some i))) :
      L i x.1 x.2 = L i y.1 y.2 := (e i).symm.injective h
  have pair (i j : Option (Option (Fin 3))) (hne : i ≠ j) :
      Function.Injective (fun x => (P x i, P x j)) := by
    rintro ⟨r,c⟩ ⟨s,d⟩ h
    have h1 : P (r,c) i = P (s,d) i := congrArg Prod.fst h
    have h2 : P (r,c) j = P (s,d) j := congrArg Prod.snd h
    rcases i with _|(_|i) <;> rcases j with _|(_|j)
    · exact (hne rfl).elim
    · exact Prod.ext h1 h2
    · change r = s at h1
      subst s
      exact Prod.ext rfl (((hl j).1 r).1 (get j h2))
    · exact Prod.ext h2 h1
    · exact (hne rfl).elim
    · change c = d at h1
      subst d
      exact Prod.ext (((hl j).2 c).1 (get j h2)) rfl
    · change r = s at h2
      subst s
      exact Prod.ext rfl (((hl i).1 r).1 (get i h1))
    · change c = d at h2
      subst d
      exact Prod.ext (((hl i).2 c).1 (get i h1)) rfl
    · exact (ho i j (fun he => hne (by rw [he]))).1 (Prod.ext (get i h1) (get j h2))
  have hz (t : Fin 10) (k : Option (Fin 3)) : P (0,t) (some k) = t := by
    cases k with
    | none => rfl
    | some i => exact (e i).symm_apply_apply t
  obtain ⟨b⟩ : Nonempty (Fin 89 ↪ Fin 9 × Fin 10) :=
    Function.Embedding.nonempty_of_card_le (by simp)
  let cell (x : Fin 89) := ((b x).1.succ, (b x).2)
  have hcell : Function.Injective cell := by
    intro x y he
    have hrow := congrArg Prod.fst he
    have hcol := congrArg Prod.snd he
    exact b.injective (Prod.ext (Fin.succ_inj.mp hrow) hcol)
  refine ⟨fun x => P (cell x), fun x => Fin.succ_ne_zero (b x).1, ?_,
    fun i j hne => (pair i j hne).comp hcell⟩
  intro x i j h
  by_contra hij
  let t := P (cell x) (some i)
  have he : cell x = (0,t) :=
    pair (some i) (some j) (fun u => hij (Option.some.inj u))
      (Prod.ext (hz t i).symm (h.symm.trans (hz t j).symm))
  exact Fin.succ_ne_zero (b x).1 (congrArg Prod.fst he)

end OMA.R_aist_three_mols_order_10_R2
