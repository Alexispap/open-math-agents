import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1
import Mathlib.Order.Preorder.Finite
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Fin


-- Credit: @Alexispap
-- Check your math with MathPaperAI
/-!
We classify maximal triangle-free graphs avoiding the prescribed injection.
Delete a minimum-degree vertex and complete the remaining graph. A new
edge can only join two old neighbors of the deleted vertex. Thus a parent
and the neighborhood determine the child, including which edges to remove.

The proposed representatives use the maximal triangle-free graphs of House
of Graphs. For the background see Brandt, Brinkmann and Harmuth (1998).
No enumeration result is assumed. The induction begins at a single vertex.
Masks have one bit per candidate neighborhood, including the empty one.
Choose a minimum labeling and verify each proposed symmetry before pruning.

Table links encode a parent index and a neighborhood. Each row gives the
number of proposed symmetries followed by instructions for the cases left
over. A forbidden injection can exclude many neighborhoods in one step.
An isomorphism accounts for one neighborhood. A row is accepted only when
the mask of unexplained cases is empty. The decoder is only a way to guess
the maps. The correctness proof uses no property of the compression.
-/

namespace Mtf
open SimpleGraph Finset
open scoped Classical

def Safe {n : ℕ} (P : SimpleGraph (Fin n)) : Prop :=
  ¬∃ f : Fin 10 ↪ Fin n, ∀ i j, i < j →
    (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → ¬P.Adj (f i) (f j)

def Good {n : ℕ} (P : SimpleGraph (Fin n)) : Prop :=
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) P ∧ Safe P

def Growth {n : ℕ} (P : SimpleGraph (Fin (n+1))) (H : SimpleGraph (Fin n))
    (e : Fin (n+1) ≃ Fin (n+1)) (S : Finset (Fin n)) : Prop :=
  (∀ i : Fin n, P.Adj (e i.castSucc) (e (Fin.last n)) ↔ i ∈ S) ∧
  (∀ i j : Fin n, P.Adj (e i.castSucc) (e j.castSucc) ↔ H.Adj i j ∧ ¬ (i ∈ S ∧ j ∈ S)) ∧
  (∀ i : Fin n, i ∉ S → ∃ j ∈ S, H.Adj i j) ∧
  (∀ i ∈ S, ∀ j ∉ S, ¬ H.Adj i j → ∃ k ∉ S, H.Adj i k ∧ H.Adj j k) ∧
  (∀ i : Fin n, S.card ≤ (univ.filter (fun j => H.Adj i j ∧ ¬(i ∈ S ∧ j ∈ S))).card +
    (if i ∈ S then 1 else 0))

end Mtf

namespace Mtf
open SimpleGraph Finset
open scoped Classical

def arc (q i j : ℕ) : Prop := q.testBit (i*18+j) = true
def Rep {n : ℕ} (H : SimpleGraph (Fin n)) (q : ℕ) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∀ i j, H.Adj (e i) (e j) ↔ arc q i.val j.val
def Valid (n q : ℕ) (S : Finset (Fin n)) : Prop :=
  (∀ i : Fin n, i ∉ S → ∃ j ∈ S, arc q i.val j.val) ∧
  (∀ i ∈ S, ∀ j ∉ S, ¬ arc q i.val j.val → ∃ k ∉ S, arc q i.val k.val ∧ arc q j.val k.val) ∧
  (∀ i : Fin n, S.card ≤ (univ.filter (fun j : Fin n => arc q i.val j.val ∧ ¬(i ∈ S ∧ j ∈ S))).card +
    (if i ∈ S then 1 else 0))
def pack {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, 2^i.val
def child (n q s i j : ℕ) : Prop :=
  if i = n then s.testBit j = true else
  if j = n then s.testBit i = true else
  arc q i j ∧ ¬ (s.testBit i = true ∧ s.testBit j = true)
end Mtf

namespace Mtf
open Finset

theorem pack_bound {n : ℕ} (T : Finset (Fin n)) (k : ℕ)
    (h : ∀ i ∈ T, i.val < k) : pack T < 2 ^ k := by
  induction T using Finset.induction_on_max generalizing k with
  | empty => simp [pack]
  | insert a S hmax ih =>
    have ha : a ∉ S := fun ha => (lt_irrefl a) (hmax a ha)
    have hS := ih a.val (fun i hi => hmax i hi)
    have hk : a.val + 1 ≤ k := h a (mem_insert_self _ _)
    have heq : pack (insert a S) = 2 ^ a.val + pack S := by
      simp only [pack, sum_insert ha]
    rw [heq]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_lt_add_left hS _

theorem pack_lt {n : ℕ} (T : Finset (Fin n)) : pack T < 2 ^ n :=
  pack_bound T n (fun i _ => i.isLt)

theorem pack_test {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    (pack T).testBit i.val = true ↔ i ∈ T := by
  induction T using Finset.induction_on_max with
  | empty => simp [pack]
  | insert a S hmax ih =>
    have ha : a ∉ S := fun ha => (lt_irrefl a) (hmax a ha)
    have hs := pack_bound S a.val (fun j hj => hmax j hj)
    have heq : pack (insert a S) = 2 ^ a.val ||| pack S := by
      simpa only [pack, sum_insert ha, Nat.mul_one] using Nat.two_pow_add_eq_or_of_lt hs 1
    rw [heq, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, ih, mem_insert, Fin.val_inj]
    rw [eq_comm (a := a)]

end Mtf

namespace Mtf
open SimpleGraph Finset
open scoped Classical
theorem peelNoTri {n : ℕ} {P : SimpleGraph (Fin n)} (h : P.CliqueFree 3)
    {a b c} (ab : P.Adj a b) (ac : P.Adj a c) (bc : P.Adj b c) : False :=
  h {a,b,c} (is3Clique_triple_iff.mpr ⟨ab, ac, bc⟩)

-- Adding a missing edge must create a triangle through that edge.
theorem peelCommon {n : ℕ} {P : SimpleGraph (Fin n)}
    (h : Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) P)
    {x y : Fin n} (ne : x ≠ y) (miss : ¬ P.Adj x y) :
    ∃ z, P.Adj x z ∧ P.Adj y z := by
  by_contra no
  let L : SimpleGraph (Fin n) := {
    Adj := fun a b => P.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
    symm := by
      constructor
      intro a b hab
      rcases hab with hab|hab|hab
      · exact .inl hab.symm
      · exact .inr (.inr hab.symm)
      · exact .inr (.inl hab.symm)
    loopless := by
      constructor
      intro a haa
      rcases haa with haa|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact haa.ne rfl
      · exact ne rfl
      · exact ne rfl }
  have old {a c} (ac : L.Adj a c) (xc : x ≠ c) (yc : y ≠ c) : P.Adj a c := by
    rcases ac with e|e|e
    · exact e
    · exact (yc e.2.symm).elim
    · exact (xc e.2.symm).elim
  have none {c} (xc : L.Adj x c) (yc : L.Adj y c) : False :=
    no ⟨c, old xc xc.ne yc.ne, old yc xc.ne yc.ne⟩
  have liftEdge {a b c} (ab : L.Adj a b) (ac : L.Adj a c) (bc : L.Adj b c) :
      P.Adj a b := by
    rcases ab with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    · exact (none ac bc).elim
    · exact (none bc ac).elim
  have tri : L.CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact peelNoTri h.1 (liftEdge ab ac bc) (liftEdge ac ab bc.symm)
      (liftEdge bc ab.symm ac.symm)
  have incl : P ≤ L := fun _ _ hab => .inl hab
  exact miss (h.2 tri incl (show L.Adj x y from .inr (.inl ⟨rfl, rfl⟩)))

theorem peelComplete {n : ℕ} {P : SimpleGraph (Fin n)}
    (h : P.CliqueFree 3) (hs : Safe P) : ∃ H, Good H ∧ P ≤ H := by
  let s := {D : SimpleGraph (Fin n) | P ≤ D ∧ D.CliqueFree 3}
  obtain ⟨H,⟨le,tri⟩,max⟩ := (Set.toFinite s).exists_maximal
    ⟨P, le_rfl, h⟩
  refine ⟨H, ⟨⟨tri, ?_⟩, ?_⟩, le⟩
  · intro K hK hk
    exact max ⟨le.trans hk, hK⟩ hk
  · rintro ⟨f, hf⟩
    exact hs ⟨f, fun i j hij hbit edge => hf i j hij hbit (le edge)⟩

theorem peelCount {n : ℕ} (e : Fin (n+1) ≃ Fin (n+1)) (Q : Fin (n+1) → Prop)
    [DecidablePred Q] :
    (univ.filter Q).card = (univ.filter (fun j : Fin n => Q (e j.castSucc))).card +
      (if Q (e (Fin.last n)) then 1 else 0) := by
  rw [card_filter, card_filter, ← e.sum_comp (fun j => if Q j then 1 else (0 : ℕ)),
    Fin.sum_univ_castSucc]

theorem peelMin {n : ℕ} (P : SimpleGraph (Fin (n+1))) :
    ∃ e : Fin (n+1) ≃ Fin (n+1), ∀ i : Fin n,
      (univ.filter (fun j : Fin n => P.Adj (e j.castSucc) (e (Fin.last n)))).card ≤
        (univ.filter (fun j : Fin n => P.Adj (e i.castSucc) (e j.castSucc))).card +
        (if P.Adj (e i.castSucc) (e (Fin.last n)) then 1 else 0) := by
  obtain ⟨v, _, h⟩ := univ.exists_min_image (fun x => (univ.filter (P.Adj x)).card)
    univ_nonempty
  let e := Equiv.swap (Fin.last n) v
  refine ⟨e, fun i => ?_⟩
  have hv : e (Fin.last n) = v := Equiv.swap_apply_left _ _
  have lt : (univ.filter (P.Adj (e (Fin.last n)))).card ≤
      (univ.filter (P.Adj (e i.castSucc))).card := by
    rw [hv]
    exact h _ (mem_univ _)
  rw [peelCount e, peelCount e (P.Adj (e i.castSucc))] at lt
  rw [if_neg (show ¬ P.Adj (e (Fin.last n)) (e (Fin.last n)) from fun hh => hh.ne rfl), add_zero] at lt
  simpa only [P.adj_comm (e (Fin.last n))] using lt

-- Delete a vertex of least degree and complete the remaining graph.
theorem peel {n : ℕ} (_hn : 0 < n) (P : SimpleGraph (Fin (n+1))) (hp : Good P) :
    ∃ H : SimpleGraph (Fin n), Good H ∧
      ∃ (e : Fin (n+1) ≃ Fin (n+1)) (S : Finset (Fin n)), Growth P H e S := by
  obtain ⟨e, hmin⟩ := peelMin P
  let f : Fin n ↪ Fin (n+1) := Fin.castSuccEmb.trans e.toEmbedding
  let v := e (Fin.last n)
  have old {z} (hz : z ≠ v) : ∃ k, z = f k := by
    obtain ⟨i, rfl⟩ := e.surjective z
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩|rfl
    · exact ⟨k, rfl⟩
    · exact (hz rfl).elim
  have safe : Safe (P.comap f) := by
    rintro ⟨g, hg⟩
    exact hp.2 ⟨g.trans f, hg⟩
  obtain ⟨H, hg, inc⟩ := peelComplete (CliqueFree.comap (Embedding.comap f P).isContained hp.1.1) safe
  have liftEdge {i j} (h : P.Adj (f i) (f j)) : H.Adj i j := inc h
  let S := univ.filter (fun i : Fin n => P.Adj (f i) v)
  have mem (i : Fin n) : P.Adj (f i) v ↔ i ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and]
  -- A new edge in H can only join two neighbours of v. Any other common
  -- neighbour in P would give a triangle in H.
  have recov (i j : Fin n) : P.Adj (f i) (f j) ↔ H.Adj i j ∧ ¬(i ∈ S ∧ j ∈ S) := by
    constructor
    · intro ij
      exact ⟨liftEdge ij, fun ⟨hi,hj⟩ => peelNoTri hp.1.1 ij ((mem i).mpr hi) ((mem j).mpr hj)⟩
    · rintro ⟨ij, h⟩
      by_contra miss
      obtain ⟨z, iz, jz⟩ := peelCommon hp.1 (f.injective.ne ij.ne) miss
      by_cases hz : z = v
      · subst z
        exact h ⟨(mem i).mp iz, (mem j).mp jz⟩
      obtain ⟨k,rfl⟩ := old hz
      exact peelNoTri hg.1.1 ij (liftEdge iz) (liftEdge jz)
  refine ⟨H, hg, e, S, mem, recov, ?_, ?_, ?_⟩
  · intro i hi
    have ne : f i ≠ v := e.injective.ne (Fin.castSucc_lt_last i).ne
    obtain ⟨z, iz, vz⟩ := peelCommon hp.1 ne (fun iv => hi ((mem i).mp iv))
    obtain ⟨j,rfl⟩ := old vz.ne.symm
    exact ⟨j, (mem j).mp vz.symm, liftEdge iz⟩
  · intro i hi j hj miss
    have ne : i ≠ j := fun eq => hj (eq ▸ hi)
    obtain ⟨z, iz, jz⟩ := peelCommon hp.1 (f.injective.ne ne) (fun ij => miss (liftEdge ij))
    have nz : z ≠ v := fun eq => hj ((mem j).mp (eq ▸ jz))
    obtain ⟨k,rfl⟩ := old nz
    exact ⟨k, fun hk => ((recov i k).mp iz).2 ⟨hi,hk⟩, liftEdge iz, liftEdge jz⟩
  · intro i
    have lt : S.card ≤ (univ.filter (fun j => P.Adj (f i) (f j))).card +
        (if P.Adj (f i) v then 1 else 0) := hmin i
    simpa only [mem, recov] using lt

end Mtf

namespace Mtf
open SimpleGraph Finset
open scoped Classical

theorem min_count_relabel {n : ℕ} (w : Fin n ≃ Fin n)
    (A B : Fin n → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ i, A i ↔ B (w i)) :
    (univ.filter A).card = (univ.filter B).card := by
  apply Finset.card_bij' (fun i _ => w i) (fun i _ => w.symm i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (h i).mp (mem_filter.mp hi).2⟩
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _, (h _).mpr ?_⟩
    rw [w.apply_symm_apply]
    exact (mem_filter.mp hi).2
  · intro i _
    exact w.symm_apply_apply i
  · intro i _
    exact w.apply_symm_apply i

theorem liftMin {n : ℕ} {P : SimpleGraph (Fin (n+1))} {H : SimpleGraph (Fin n)}
    {e S q} (hg : Growth P H e S) (hr : Rep H q) :
    ∃ T : Finset (Fin n), Valid n q T ∧
    (∀ b : Fin n ≃ Fin n, (∀ i j, arc q (b i).val (b j).val ↔ arc q i.val j.val) →
        pack T ≤ pack (Finset.univ.filter fun i => b i ∈ T)) ∧
    ∃ p : Fin (n+1) ≃ Fin (n+1),
    ∀ i j, P.Adj (p i) (p j) ↔ child n q (pack T) i.val j.val := by
  obtain ⟨last, old, dom, common, degree⟩ := hg
  -- Choose a representation of H minimizing the number coding the new neighborhood.
  let possible : ℕ → Prop := fun k =>
    ∃ w : Fin n ≃ Fin n, (∀ i j, H.Adj (w i) (w j) ↔ arc q i.val j.val) ∧
      pack (S.map w.symm.toEmbedding) = k
  have hex : ∃ k, possible k := by
    obtain ⟨u, hu⟩ := hr
    exact ⟨_, u, hu, rfl⟩
  obtain ⟨w, hw, hmin⟩ := Nat.find_spec hex
  let T := S.map w.symm.toEmbedding
  have ht (i : Fin n) : i ∈ T ↔ w i ∈ S := by
    simp [T]
  refine ⟨T, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, hij⟩ := dom (w i) (mt (ht i).mpr hi)
    obtain ⟨j, rfl⟩ := w.surjective j
    exact ⟨j, (ht _).mpr hj, (hw _ _).mp hij⟩
  · intro i hi j hj miss
    obtain ⟨k, hk, hik, hjk⟩ := common (w i) ((ht _).mp hi) (w j)
      (mt (ht j).mpr hj) (mt (hw i j).mp miss)
    obtain ⟨k, rfl⟩ := w.surjective k
    exact ⟨k, mt (ht k).mp hk, (hw _ _).mp hik, (hw _ _).mp hjk⟩
  · intro i
    have hc := min_count_relabel w
      (fun j => arc q i.val j.val ∧ ¬(i ∈ T ∧ j ∈ T))
      (fun j => H.Adj (w i) j ∧ ¬(w i ∈ S ∧ j ∈ S))
      (by intro j; simp only [hw, ht])
    have card : T.card = S.card := Finset.card_map _
    rw [hc, card, if_congr (ht i) rfl rfl]
    exact degree (w i)
  · intro b hb
    refine le_trans (le_of_eq hmin) (Nat.find_min' hex ?_)
    refine ⟨b.trans w, fun i j => (hw (b i) (b j)).trans (hb i j), ?_⟩
    congr 1
    ext i
    simp [Finset.mem_map, Equiv.symm_apply_eq, ht]
  · let p := (finSuccEquivLast.trans ((Equiv.optionCongr w).trans
      finSuccEquivLast.symm)).trans e
    have hp (i : Fin n) : p i.castSucc = e (w i).castSucc := by simp [p]
    have hl : p (Fin.last n) = e (Fin.last n) := by simp [p]
    refine ⟨p, ?_⟩
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · simp [child, Nat.testBit_lt_two_pow (pack_lt T)]
    · rename_i j
      rw [hl, hp, adj_comm, last]
      simp [child, pack_test, ht]
    · rename_i i
      rw [hp, hl, last]
      simp [child, ne_of_lt i.isLt, pack_test, ht]
    · rename_i i j
      rw [hp, hp, old, hw]
      simp [child, ne_of_lt i.isLt, ne_of_lt j.isLt, pack_test, ht]

end Mtf

namespace Mtf
open SimpleGraph

def orUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => orUp f k ||| f k

theorem orUp_bit (f : ℕ → ℕ) (k r : ℕ) :
    (orUp f k).testBit r = true ↔ ∃ i : Fin k, (f i.val).testBit r = true := by
  induction k with
  | zero => simp [orUp]
  | succ k ih =>
    rw [orUp, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i,h⟩|h)
      · exact ⟨i.castSucc,h⟩
      · exact ⟨Fin.last k,h⟩
    · rintro ⟨i,h⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩|rfl
      · exact Or.inl ⟨j,h⟩
      · exact Or.inr h

def digit (w i : ℕ) : ℕ := (w >>> (5*i)) &&& 31

def rowNew (n q s i : ℕ) : ℕ :=
  if i = n then s else
  if s.testBit i then ((q >>> (i*18)) &&& (262143 ^^^ s)) ||| (1 <<< n)
  else (q >>> (i*18)) &&& (262143 ^^^ (1 <<< n))

def vbar : ℕ := 0x40001000040001000040001000040001000040001000040001000040001000040001000040001

def checkIso (n q s w t : ℕ) : Bool :=
  (orUp (fun i => 1 <<< digit w i) (n+1) == (1 <<< (n+1))-1) &&
  (orUp (fun i => (rowNew n q s i &&& 262143) <<< (digit w i*18)) (n+1) ==
   orUp (fun j => (((t >>> digit w j) &&& vbar) <<< j)) (n+1))

theorem bitOne (n j : ℕ) : (1 <<< n : ℕ).testBit j = decide (n = j) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

theorem bitWord (j : ℕ) : (262143 : ℕ).testBit j = decide (j < 18) :=
  Nat.testBit_two_pow_sub_one 18 j

theorem rowNew_bit {n q s i j : ℕ} (hj : j ≤ n) (hn : n < 18) :
    (rowNew n q s i).testBit j = true ↔ child n q s i j := by
  unfold rowNew child arc
  by_cases hi : i = n
  · simp [hi]
  have lt : j < 18 := by omega
  by_cases he : j = n
  · subst j
    cases hs : s.testBit i <;>
      simp [hi, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, bitWord, lt]
  cases hs : s.testBit i <;> cases ht : s.testBit j <;>
    simp [hi, ht, he, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, bitWord,
      lt, Nat.testBit_shiftRight, show ¬ n ≤ j by omega]

theorem hor_bit {i j a r : ℕ} (hj : j < 18) :
    ((r &&& 262143) <<< (a*18)).testBit (i*18+j) = true ↔
      a = i ∧ r.testBit j = true := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_and, bitWord]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases e : a = i
  · subst a
    simp [hj]
  · simp only [e, false_and, iff_false]
    omega

set_option maxHeartbeats 2000000 in
theorem vbar_bits : ∀ i j : Fin 18, vbar.testBit (i.val*18+j.val) = decide (j.val = 0) := by
  decide +kernel

theorem vert_bit {i j a t b : ℕ} (hi : i < 18) (hj : j < 18) (ha : a < 18) :
    (((t >>> b) &&& vbar) <<< a).testBit (i*18+j) = true ↔
      a = j ∧ arc t i b := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have h (u v : ℕ) (hu : u < 18) (hv : v < 18) :
      vbar.testBit (u*18+v) = decide (v = 0) := vbar_bits ⟨u,hu⟩ ⟨v,hv⟩
  rcases lt_trichotomy a j with l|rfl|l
  · rw [show i*18+j-a=i*18+(j-a) by omega, h _ _ hi (by omega)]
    simp [l.ne, show j-a ≠ 0 by omega]
  · have h0 := h i 0 hi (by decide)
    simp only [Nat.add_zero, decide_true] at h0
    simp [h0, arc, Nat.add_comm b]
  · by_cases hi' : i = 0
    · simp [hi', show ¬ j ≥ a by omega, l.ne.symm]
    rw [show i*18+j-a=(i-1)*18+(18+j-a) by omega, h _ _ (by omega) (by omega)]
    simp [l.ne.symm, show 18+j-a ≠ 0 by omega]

theorem perm_cover {n w : ℕ}
    (h : orUp (fun i => 1 <<< digit w i) (n+1) = (1 <<< (n+1))-1) :
    ∃ b : Fin (n+1) ≃ Fin (n+1), ∀ i, digit w (b i).val = i.val := by
  have H (i : Fin (n+1)) : ∃ j : Fin (n+1), digit w j.val = i.val := by
    have hh := congrArg (fun z : ℕ => z.testBit i.val) h
    change (orUp _ _).testBit _ = ((1 <<< (n+1) : ℕ)-1).testBit _ at hh
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt] at hh
    simpa only [bitOne, decide_eq_true_eq] using (orUp_bit _ _ _).mp hh
  choose b hb using H
  have inj : Function.Injective b := by
    intro i j eq
    exact Fin.ext ((hb i).symm.trans (eq.symm ▸ hb j))
  exact ⟨Equiv.ofBijective b ⟨inj,Finite.injective_iff_surjective.mp inj⟩, hb⟩

theorem iso_sound {n q s w t : ℕ} (hn : n < 18)
    {P : SimpleGraph (Fin (n+1))} {p : Fin (n+1) ≃ Fin (n+1)}
    (hc : ∀ i j, P.Adj (p i) (p j) ↔ child n q s i.val j.val)
    (h : checkIso n q s w t = true) : Rep P t := by
  simp only [checkIso, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨b,hb⟩ := perm_cover h.1
  refine ⟨b.trans p,fun i j => ?_⟩
  change P.Adj (p (b i)) (p (b j)) ↔ _
  rw [hc, ← rowNew_bit (Nat.le_of_lt_succ (b j).isLt) hn]
  have hi := i.isLt
  have hj := (b j).isLt
  have eq := congrArg (fun z : ℕ => z.testBit (i.val*18+(b j).val) = true) h.2
  apply Iff.trans _ (Iff.trans (iff_of_eq eq) _)
  · rw [orUp_bit]
    constructor
    · exact fun hz => ⟨b i,(hor_bit (by omega)).mpr ⟨hb i,hz⟩⟩
    · rintro ⟨k,hk⟩
      obtain ⟨a,rfl⟩ := b.surjective k
      obtain ⟨l,r⟩ := (hor_bit (by omega)).mp hk
      have ea : a = i := Fin.ext ((hb a).symm.trans l)
      exact ea ▸ r
  · rw [orUp_bit]
    constructor
    · rintro ⟨k,hk⟩
      obtain ⟨l,r⟩ := (vert_bit (by omega) (by omega) (by have := k.isLt; omega)).mp hk
      rw [show k = b j from Fin.ext l,hb] at r
      exact r
    · intro hz
      exact ⟨b j,(vert_bit (by omega) (by omega) (by omega)).mpr ⟨rfl, by rw [hb]; exact hz⟩⟩

end Mtf

namespace Mtf

def checkAuto (n q w : ℕ) : Bool :=
  (orUp (fun i => 1 <<< digit w i) n == (1 <<< n)-1) &&
  (orUp (fun i => ((q >>> (i*18)) &&& 262143) <<< (digit w i*18)) n ==
   orUp (fun j => (((q >>> digit w j) &&& vbar) <<< j)) n)

-- At position (b i, j), the two words compare q(i,j) with q(b i,b j).
theorem auto_sound {n q w : ℕ} (hn : n < 18) (hp : 0 < n) (h : checkAuto n q w = true) :
    ∃ b : Fin n ≃ Fin n, (∀ i, digit w i.val = (b i).val) ∧
      ∀ i j, arc q (b i).val (b j).val ↔ arc q i.val j.val := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [checkAuto, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨a,ha⟩ := perm_cover h.1
    let b := a.symm
    have hb (i) : digit w i.val = (b i).val := by
      simpa only [b, Equiv.apply_symm_apply] using ha (a.symm i)
    refine ⟨b,hb,fun i j => ?_⟩
    have hi := lt_trans (b i).isLt hn
    have hj := lt_trans j.isLt hn
    have eq := congrArg (fun z : ℕ => z.testBit ((b i).val*18+j.val) = true) h.2
    symm
    apply Iff.trans _ (Iff.trans (iff_of_eq eq) _)
    · rw [orUp_bit]
      constructor
      · intro hz
        exact ⟨i,(hor_bit hj).mpr ⟨hb i, by rw [Nat.testBit_shiftRight]; exact hz⟩⟩
      · rintro ⟨k,hk⟩
        obtain ⟨l,r⟩ := (hor_bit hj).mp hk
        have ki : k = i := b.injective (Fin.ext ((hb k).symm.trans l))
        rw [ki, Nat.testBit_shiftRight] at r
        exact r
    · rw [orUp_bit]
      constructor
      · rintro ⟨k,hk⟩
        obtain ⟨l,r⟩ := (vert_bit hi hj (lt_trans k.isLt hn)).mp hk
        rw [show k = j from Fin.ext l,hb] at r
        exact r
      · intro hz
        exact ⟨j,(vert_bit hi hj hj).mpr ⟨rfl, by rw [hb]; exact hz⟩⟩

end Mtf

namespace Mtf
namespace Slices

def full (n : ℕ) : ℕ := 2^(2^n) - 1

theorem full_bit {n s : ℕ} (h : s < 2^n) : (full n).testBit s = true := by
  simp [full, Nat.testBit_two_pow_sub_one,h]


-- The repeating column has runs of 2^i zeros alternating with 2^i ones.
def col (n i : ℕ) := (full n / ((1 <<< (2^i))+1)) <<< (2^i)

theorem full_step (n : ℕ) : full (n+1) = (2^(2^n)+1) * full n := by
  unfold full
  rw [← Nat.sq_sub_sq, Nat.two_pow_succ n, Nat.pow_add, pow_two, one_pow]

theorem full_div {n i : ℕ} (hi : i < n) :
    (2^(2^i)+1) * (full n / (2^(2^i)+1)) = full n := by
  apply Nat.mul_div_cancel'
  induction n with
  | zero => omega
  | succ n ih =>
    rw [full_step]
    by_cases h : i = n
    · subst i
      exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

theorem col_step (n i : ℕ) (hi : i < n+1) :
    col (n+1) i = if n=i then full n <<< (2^n) else
      col n i ||| (col n i <<< (2^n)) := by
  by_cases e : n = i
  · subst i
    rw [if_pos rfl,col,Nat.one_shiftLeft,full_step,Nat.mul_div_cancel_left _ (Nat.succ_pos _)]
  · rw [if_neg e]
    have div := full_div (n := n) (i := i) (by omega)
    have h : full (n+1) / (2^(2^i)+1) =
        (2^(2^n)+1) * (full n / (2^(2^i)+1)) := by
      have hp : 0 < 2^(2^i)+1 := Nat.succ_pos _
      apply Nat.div_eq_of_eq_mul_right hp
      rw [full_step,Nat.mul_left_comm (2^(2^i)+1),div]
    have lt : col n i < 2^(2^n) := by
      rw [col,Nat.one_shiftLeft,Nat.shiftLeft_eq,Nat.mul_comm]
      apply lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ (2^(2^i))))
      rw [div]
      exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
    have hs : col (n+1) i = (2^(2^n)+1) * col n i := by
      unfold col
      rw [Nat.one_shiftLeft,h,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.mul_assoc]
    rw [hs,Nat.add_mul,one_mul,Nat.two_pow_add_eq_or_of_lt lt,Nat.or_comm,
        Nat.shiftLeft_eq,Nat.mul_comm (col n i)]

theorem col_bits {n i : ℕ} (hi : i < n) (s : ℕ) :
    (col n i).testBit s = true ↔ s < 2^n ∧ s.testBit i = true := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [col_step n i hi,Nat.two_pow_succ]
    by_cases h : n=i
    · subst i
      simp only [if_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        full, Nat.testBit_two_pow_sub_one]
      constructor
      · rintro ⟨hl,hu⟩
        have hb : s / 2^n = 1 := Nat.div_eq_of_lt_le (by simpa using hl) (by
          rw [one_add_one_eq_two,two_mul];omega)
        exact ⟨by omega,by rw [Nat.testBit_eq_decide_div_mod_eq,hb];rfl⟩
      · rintro ⟨hu,hb⟩
        have hl : ¬ s < 2^n := fun hl => by rw [Nat.testBit_lt_two_pow hl] at hb;contradiction
        omega
    · have hlt : i < n := by omega
      simp only [if_neg h,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
        Bool.and_eq_true,decide_eq_true_eq,ih hlt]
      by_cases hl : s < 2^n
      · have : ¬s ≥ 2^n := by omega
        simp [this,hl,show s < 2^n+2^n by omega]
      · have eq : (s-2^n)%2^n = s%2^n := by
          exact Nat.mod_eq_sub_mod (by omega) |>.symm
        have hb := congrArg (fun x : ℕ => x.testBit i) eq
        simp only [Nat.testBit_mod_two_pow,hlt,decide_true,Bool.true_and] at hb
        rw [hb]
        simp [hl,show s ≥ 2^n by omega, Nat.sub_lt_iff_lt_add (show 2^n ≤ s by omega)]

theorem col_at {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    (col n i.val).testBit (pack T) = true ↔ i ∈ T := by
  rw [col_bits i.isLt,pack_test]
  exact and_iff_right (pack_lt T)

def neg (n a : ℕ) := full n ^^^ a

theorem neg_at {n : ℕ} (T : Finset (Fin n)) (a : ℕ) :
    (neg n a).testBit (pack T) = true ↔ ¬a.testBit (pack T) = true := by
  rw [neg,Nat.testBit_xor,full_bit (pack_lt T),Bool.true_xor]
  simp


def low (x : ℕ) := (0x254459caf6450333a0268400 >>> (((x &&& (x ^^^ (x-1))) % 19)*5)) &&& 31

def both (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, r =>
    if r.beq 0 then full n else
    let i := low r
    col n i &&& both n k (r ^^^ (1 <<< i))

def row (n q i : ℕ) := (q >>> (i*18)) &&& (2^n-1)

def pairs (n q i : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 =>
    let r := row n q i
    let s := row n q j
    let recs := pairs n q i j
    if r.testBit j || s.testBit i then recs else
    recs ||| ((col n i ^^^ col n j) &&& both n n (r &&& s))

def gather (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => gather f j ||| f j

def near (n q i : ℕ) := ((List.finRange n).filter (fun j => q.testBit (i*18+j.val))).map (fun j => col n j.val)

def atLeast (n : ℕ) : ℕ → ℕ → ℕ
  | _,0 => full n
  | 0,_+1 => 0
  | i+1, k+1 => atLeast n i (k+1) ||| (col n i &&& atLeast n i k)

def viol (n : ℕ) : List ℕ → ℕ → ℕ
  | [],k => atLeast n n (k+1)
  | a::xs,k => viol n xs (k+1) ||| (a &&& viol n xs k)

def lowDegree (n q i : ℕ) :=
  let xs := near n q i
  (col n i &&& viol n xs 1) ||| (neg n (col n i) &&& atLeast n n (xs.length+1))

def far (n q i : ℕ) := neg n (col n i ||| (near n q i).foldr Nat.lor 0)

def allBad (n q : ℕ) := gather (fun i => lowDegree n q i ||| far n q i ||| pairs n q i i) n

open Finset
open scoped Classical

-- The low-bit selector only affects speed. Each step removes at most the
-- chosen bit of r and requires that specific vertex in the candidate.
theorem both_bit {n : ℕ} (T : Finset (Fin n)) (k r : ℕ) (i : Fin n)
    (hi : r.testBit i.val = true) (h : (both n k r).testBit (pack T) = true) : i ∈ T := by
  induction k generalizing r with
  | zero => simp [both] at h
  | succ k ih =>
    rw [both] at h
    split at h
    · rename_i hz
      rw [Nat.beq_eq] at hz
      simp [hz] at hi
    · rw [Nat.testBit_and, Bool.and_eq_true] at h
      by_cases e : low r = i.val
      · exact (col_at T i).mp (e ▸ h.1)
      · exact ih _ (by rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_false e, hi]; rfl) h.2

theorem row_bit {n q : ℕ} {a : ℕ} (j : Fin n) :
    (row n q a).testBit j.val = true ↔ arc q a j.val := by
  simp [row,arc,Nat.testBit_shiftRight,j.isLt]

theorem pairs_sound {n q : ℕ} (T : Finset (Fin n)) (ht : Valid n q T)
    (i : Fin n) (k : ℕ) (hk : k ≤ n) : ¬ (pairs n q i.val k).testBit (pack T) = true := by
  induction k with
  | zero => simp [pairs]
  | succ k ih =>
    intro h
    rw [pairs] at h
    specialize ih (by omega)
    split at h
    · exact ih h
    rename_i miss
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Bool.and_eq_true,Nat.testBit_xor] at h
    obtain ⟨diff,bad⟩ := h.resolve_left ih
    let j : Fin n := ⟨k,hk⟩
    change ¬ ((row n q i.val).testBit j.val || (row n q j.val).testBit i.val) = true at miss
    rw [Bool.or_eq_true,row_bit,row_bit] at miss
    have force (a : Fin n) (ia : arc q i.val a.val) (ja : arc q j.val a.val) : a ∈ T := by
      exact both_bit T n _ a (by rw [Nat.testBit_and,Bool.and_eq_true,row_bit,row_bit]; exact ⟨ia,ja⟩) bad
    have eq : i ∈ T ↔ j ∈ T := by
      constructor
      · intro hi
        by_contra hj
        obtain ⟨a,ha,ia,ja⟩ := ht.2.1 i hi j hj (fun h => miss (.inl h))
        exact ha (force a ia ja)
      · intro hj
        by_contra hi
        obtain ⟨a,ha,ja,ia⟩ := ht.2.1 j hj i hi (fun h => miss (.inr h))
        exact ha (force a ia ja)
    have bit : (col n i.val).testBit (pack T) = (col n k).testBit (pack T) :=
      Bool.eq_iff_iff.mpr ((col_at T i).trans (eq.trans (col_at T j).symm))
    simp [bit] at diff

theorem atLeast_bit {n : ℕ} (T : Finset (Fin n)) (i k : ℕ) (hi : i ≤ n) :
    (atLeast n i k).testBit (pack T) = true ↔
      k ≤ ((range i).filter (fun j => (pack T).testBit j = true)).card := by
  induction i generalizing k with
  | zero => cases k <;> simp [atLeast,full_bit (pack_lt T)]
  | succ i ih =>
    cases k with
    | zero => simp [atLeast,full_bit (pack_lt T)]
    | succ k =>
      have h : i < n := hi
      have hb : (col n i).testBit (pack T) = (pack T).testBit i :=
        Bool.eq_iff_iff.mpr ((col_at T ⟨i,h⟩).trans (pack_test T ⟨i,h⟩).symm)
      rw [atLeast,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
          hb,ih _ h.le,ih _ h.le,range_add_one,filter_insert]
      by_cases e : (pack T).testBit i = true
      · rw [if_pos e,card_insert_of_notMem (by simp)]
        simp only [e,true_and]
        omega
      · simp [e]

theorem atLeast_full {n : ℕ} (T : Finset (Fin n)) (k : ℕ) :
    (atLeast n n k).testBit (pack T) = true ↔ k ≤ T.card := by
  rw [atLeast_bit T n k le_rfl]
  have h : (range n).filter (fun j => (pack T).testBit j = true) = T.image Fin.val := by
    ext j
    rw [mem_filter,mem_range,mem_image]
    constructor
    · rintro ⟨hj,hbit⟩
      exact ⟨⟨j,hj⟩,(pack_test T ⟨j,hj⟩).mp hbit,rfl⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨i.isLt, (pack_test T i).mpr hi⟩
  rw [h,card_image_of_injective _ Fin.val_injective]

def zerosAt (s : ℕ) (xs : List ℕ) := (xs.map (fun x => if x.testBit s then 0 else 1)).sum

theorem viol_bit {n : ℕ} (T : Finset (Fin n)) (xs : List ℕ) (k : ℕ) :
    (viol n xs k).testBit (pack T) = true ↔ k + zerosAt (pack T) xs < T.card := by
  induction xs generalizing k with
  | nil => simp [viol,zerosAt,atLeast_full]
  | cons a xs ih =>
    have step : zerosAt (pack T) (a::xs) =
        (if a.testBit (pack T) then 0 else 1) + zerosAt (pack T) xs := by simp [zerosAt]
    rw [viol,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,ih,ih,step]
    cases a.testBit (pack T) <;> simp <;> omega

theorem out_count {n q : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    zerosAt (pack T) (near n q i.val) =
      (univ.filter (fun j : Fin n => arc q i.val j.val ∧ j ∉ T)).card := by
  let f := fun j : Fin n => q.testBit (i.val*18+j.val)
  let L := (List.finRange n).filter f
  have nodup : L.Nodup := (List.nodup_finRange n).filter _
  have sub : L.toFinset = univ.filter (fun j : Fin n => arc q i.val j.val) := by
    ext j
    rw [mem_filter]
    simp [L, f, arc]
  have h : (fun a : ℕ => if a.testBit (pack T) then 0 else 1) ∘
      (fun j : Fin n => col n j.val) = (fun j : Fin n => if j ∉ T then 1 else 0) := by
    funext j
    simp [col_at]
  change zerosAt (pack T) (L.map (fun j => col n j.val)) = _
  rw [zerosAt,List.map_map,h,← List.sum_toFinset _ nodup,← card_filter,sub,filter_filter]

theorem near_count (n q i : ℕ) :
    (near n q i).length = (univ.filter (fun j : Fin n => arc q i j.val)).card := by
  rw [near,List.length_map,← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
      List.toFinset_filter,List.toFinset_finRange]
  congr 1
  ext j
  rw [mem_filter,mem_filter]
  simp [arc]

theorem lowDegree_sound {n q : ℕ} (T : Finset (Fin n)) (ht : Valid n q T) (i : Fin n) :
    ¬ (lowDegree n q i.val).testBit (pack T) = true := by
  rw [lowDegree,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,
      Bool.and_eq_true,neg_at,col_at,atLeast_full,near_count,viol_bit,out_count]
  have h := ht.2.2 i
  by_cases e : i ∈ T
  · simp [e] at h ⊢
    omega
  · simp [e] at h ⊢
    omega

theorem fold_or_bit {x s : ℕ} (xs : List ℕ) (h : x ∈ xs) (hx : x.testBit s = true) :
    (xs.foldr Nat.lor 0).testBit s = true := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    change (a ||| xs.foldr Nat.lor 0).testBit s = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp h with rfl|e
    · exact .inl hx
    · exact .inr (ih e)

theorem far_sound {n q : ℕ} (T : Finset (Fin n)) (ht : Valid n q T) (i : Fin n) :
    ¬ (far n q i.val).testBit (pack T) = true := by
  rw [far,neg_at,not_not,Nat.testBit_or,Bool.or_eq_true,col_at]
  by_cases hi : i ∈ T
  · exact .inl hi
  · obtain ⟨j,hj,hij⟩ := ht.1 i hi
    exact .inr (fold_or_bit _ (List.mem_map.mpr ⟨j,List.mem_filter.mpr
      ⟨List.mem_finRange j,hij⟩,rfl⟩) ((col_at T j).mpr hj))

theorem gather_sound (f : ℕ → ℕ) (n s : ℕ) (h : ∀ i < n, ¬ (f i).testBit s = true) :
    ¬ (gather f n).testBit s = true := by
  induction n with
  | zero => simp [gather]
  | succ n ih =>
    rw [gather,Nat.testBit_or,Bool.or_eq_true]
    exact not_or.mpr ⟨ih (fun i hi => h i (by omega)),h n (by omega)⟩

end Slices

open Slices

def mask (n q : ℕ) : ℕ := neg n (allBad n q)

theorem mask_sound {n q : ℕ} (T : Finset (Fin n)) (ht : Valid n q T) :
    (mask n q).testBit (pack T) = true := by
  rw [mask,neg_at,allBad]
  apply gather_sound
  intro i hi
  rw [Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true]
  exact not_or.mpr ⟨not_or.mpr ⟨lowDegree_sound T ht ⟨i,hi⟩,far_sound T ht ⟨i,hi⟩⟩,
    pairs_sound T ht ⟨i,hi⟩ i hi.le⟩

end Mtf

namespace Mtf
open SimpleGraph
def badPos (w i : ℕ) := (w >>> (5*i)) &&& 31

def badTail (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => d 1 ||| d 2 ||| d 3 ||| d 4 ||| d 5 ||| d 6 ||| d 7 ||| d 8 ||| d 9
  | 1 => d 2 ||| d 3 ||| d 4 ||| d 5 ||| d 6 ||| d 7 ||| d 8 ||| d 9
  | 2 => d 3 ||| d 4 ||| d 5 ||| d 6 ||| d 7 ||| d 8 ||| d 9
  | 3 => d 4 ||| d 5 ||| d 6 ||| d 7 ||| d 8 ||| d 9
  | 4 => d 5 ||| d 6 ||| d 7 ||| d 8 ||| d 9
  | 5 => d 6 ||| d 7 ||| d 8 ||| d 9
  | 6 => d 7 ||| d 8 ||| d 9
  | 7 => d 8 ||| d 9
  | 8 => d 9
  | _ => 0

def badNeed (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => d 3 ||| d 6 ||| d 7 ||| d 8 ||| d 9
  | 1 => d 4 ||| d 5 ||| d 6 ||| d 8 ||| d 9
  | 2 => d 4 ||| d 5 ||| d 7 ||| d 8 ||| d 9
  | 3 => d 6 ||| d 7 ||| d 8 ||| d 9
  | 4 => d 5 ||| d 6 ||| d 7 ||| d 8 ||| d 9
  | 5 => d 7 ||| d 8 ||| d 9
  | 6 => d 7 ||| d 8 ||| d 9
  | 7 => d 8 ||| d 9
  | 8 => d 9
  | _ => 0

def badAt (n w i : ℕ) : Bool :=
  let f := badPos w
  let d := fun k => 1 <<< f k
  (f i).ble n && (d i &&& badTail d i).beq 0

def badCheck (n w : ℕ) : Bool :=
  let g := badAt n w
  g 0 && g 1 && g 2 && g 3 && g 4 && g 5 && g 6 && g 7 && g 8 && (badPos w 9).ble n

theorem badBit {x y k : ℕ} (h : x &&& y = 0)
    (hx : x.testBit k = true) (hy : y.testBit k = true) : False := by
  have t := congrArg (fun z : ℕ => z.testBit k) h
  simp [Nat.testBit_and, hx, hy] at t

theorem badIndex {i : ℕ} (hi : i < 10) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 := by
  omega

set_option maxHeartbeats 1500000 in
theorem badMasks (d : ℕ → ℕ) {i j k : ℕ} (hij : i < j) (hj : j < 10)
    (h : (d j).testBit k = true) : (badTail d i).testBit k = true ∧
    ((72057645653176374 : ℕ).testBit (i*10+j) = false → (badNeed d i).testBit k = true) := by
  have hi := badIndex (lt_trans hij hj)
  have he := badIndex hj
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact absurd hij (by decide)
          | simp [badNeed, badTail, Nat.testBit_or, h] <;> first | decide | (intro H; exact absurd H (by decide))

theorem badBounds {n w : ℕ} (hb : badCheck n w = true)
    {i : ℕ} (hi : i < 10) : badPos w i ≤ n ∧ (i < 9 → badAt n w i = true) := by
  simp only [badCheck, Bool.and_eq_true, Nat.ble_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩,h9⟩ := hb
  have row {k : ℕ} (h : badAt n w k = true) :
      badPos w k ≤ n ∧ (k < 9 → badAt n w k = true) :=
    ⟨Nat.ble_eq.mp (Bool.and_eq_true_iff.mp h).1, fun _ => h⟩
  rcases badIndex hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row h0
  · exact row h1
  · exact row h2
  · exact row h3
  · exact row h4
  · exact row h5
  · exact row h6
  · exact row h7
  · exact row h8
  · exact ⟨h9, fun e => (lt_irrefl _ e).elim⟩

end Mtf

namespace Mtf
open Slices SimpleGraph

-- A proposed injection excludes a whole family of neighborhoods.
-- The output marks the neighborhoods that can break a required nonedge.
def conflict (n q i need : ℕ) : ℕ :=
  if i = n then
    orUp (fun j => if need.testBit j then col n j else 0) n
  else
    let a := (q >>> (i*18)) &&& need
    (if need.testBit n then col n i else 0) |||
      (if a = 0 then 0 else neg n (both n n (a ||| (1 <<< i))))

def avoid (n q w : ℕ) : ℕ :=
  if badCheck n w then
    orUp (fun i => conflict n q (badPos w i)
      (badNeed (fun k => 1 <<< badPos w k) i)) 9
  else full n

theorem conflict_sound {n q i j u : ℕ} (T : Finset (Fin n)) (hi : i ≤ n)
    (hj : j ≤ n) (hne : i ≠ j) (hu : u.testBit j = true)
    (edge : child n q (pack T) i j) :
    (conflict n q i u).testBit (pack T) = true := by
  unfold conflict
  unfold child at edge
  split
  · rename_i h
    subst i
    rw [if_pos rfl] at edge
    rw [orUp_bit]
    refine ⟨⟨j,by omega⟩,?_⟩
    simp only [hu,if_true]
    exact (col_at T ⟨j,by omega⟩).mpr ((pack_test T ⟨j,by omega⟩).mp edge)
  · rename_i h
    rw [if_neg h] at edge
    let x : Fin n := ⟨i,by omega⟩
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases hjn : j = n
    · subst j
      rw [if_pos rfl] at edge
      left
      rw [if_pos hu]
      exact (col_at T x).mpr ((pack_test T x).mp edge)
    rw [if_neg hjn] at edge
    right
    let y : Fin n := ⟨j,by omega⟩
    let a := (q >>> (i*18)) &&& u
    have ha : a.testBit j = true := by
      unfold a
      rw [Nat.testBit_and, Nat.testBit_shiftRight, hu]
      exact Bool.and_eq_true_iff.mpr ⟨edge.1,rfl⟩
    have nz : a ≠ 0 := by
      intro ez
      rw [ez, Nat.zero_testBit] at ha
      contradiction
    rw [if_neg nz,neg_at]
    intro hb
    apply edge.2
    exact ⟨(pack_test T x).mpr (both_bit T n _ x
             (by rw [Nat.testBit_or,bitOne]; simp [x]) hb),
           (pack_test T y).mpr (both_bit T n _ y
             (by rw [Nat.testBit_or]; exact (Bool.or_eq_true _ _).mpr (Or.inl ha)) hb)⟩

theorem avoid_sound {n q : ℕ} (T : Finset (Fin n)) (w : ℕ)
    {P : SimpleGraph (Fin (n+1))} {p : Fin (n+1) ≃ Fin (n+1)} (hp : Safe P)
    (hc : ∀ i j, P.Adj (p i) (p j) ↔ child n q (pack T) i.val j.val) :
    (avoid n q w).testBit (pack T) = true := by
  unfold avoid
  split
  · rename_i h
    let f : Fin 10 → Fin (n+1) := fun i =>
      ⟨badPos w i.val, Nat.lt_succ_of_le (badBounds h i.isLt).1⟩
    let d := fun k => 1 <<< badPos w k
    have facts {i j : ℕ} (hij : i < j) (hj : j < 10) :
        badPos w i ≠ badPos w j ∧
        ((72057645653176374 : ℕ).testBit (i*10+j) = false →
        (badNeed d i).testBit (badPos w j) = true) := by
      have one (k) : (d k).testBit (badPos w k) = true := by simp [d]
      have a := (badBounds h (lt_trans hij hj)).2 (by omega)
      simp only [badAt, Bool.and_eq_true, Nat.beq_eq] at a
      obtain ⟨hx,hy⟩ := badMasks d hij hj (one j)
      exact ⟨fun eq => badBit a.2 (show (d i).testBit (badPos w j) = true by rw [← eq]; exact one i) hx, hy⟩
    have hinj : Function.Injective f := by
      intro i j eq
      have e : badPos w i.val = badPos w j.val := congrArg Fin.val eq
      rcases lt_trichotomy i.val j.val with l|l|l
      · exact ((facts l j.isLt).1 e).elim
      · exact Fin.ext l
      · exact ((facts l i.isLt).1 e.symm).elim
    by_contra miss
    apply hp
    refine ⟨⟨fun i => p (f i),p.injective.comp hinj⟩,?_⟩
    intro i j hij bit edge
    apply miss
    rw [orUp_bit]
    have ij : i.val < j.val := hij
    have h9 := j.isLt
    refine ⟨⟨i.val,by omega⟩,?_⟩
    exact conflict_sound T (badBounds h i.isLt).1 (badBounds h j.isLt).1
      (facts ij h9).1 ((facts ij h9).2 bit) ((hc (f i) (f j)).mp edge)
  · exact full_bit (pack_lt T)
end Mtf

namespace Mtf
open SimpleGraph Slices
def lexUp (n w : ℕ) : ℕ → ℕ
  | 0 => full n
  | i+1 =>
      let j := digit w i
      let z := lexUp n w i
      if i = j then z else
        let a := col n i
        let b := col n j
        (neg n a &&& b) ||| (neg n (a ^^^ b) &&& z)

def lexMask (n w : ℕ) : ℕ := lexUp n w n

theorem nextMod (s k : ℕ) :
    s % 2^(k+1) = (if s.testBit k then 2^k else 0) + s % 2^k := by
  let t := s % 2^(k+1)
  have ht : t < 2^k + 2^k := by
    rw [← Nat.two_pow_succ]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hd : t % 2^k = s % 2^k := by
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ k))
  have hb : t.testBit k = s.testBit k := by
    simp [t,Nat.testBit_mod_two_pow]
  change t = _
  rw [← hd,← hb]
  by_cases h : t < 2^k
  · rw [Nat.testBit_lt_two_pow h,Nat.mod_eq_of_lt h]
    simp
  · have hl : t ≥ 2^k := by omega
    have hu : t / 2^k = 1 := Nat.div_eq_of_lt_le (by simpa using hl)
      (by rw [one_add_one_eq_two,two_mul];exact ht)
    rw [Nat.testBit_eq_decide_div_mod_eq,hu,Nat.mod_eq_sub_mod hl,
      Nat.mod_eq_of_lt (show t - 2^k < 2^k by omega)]
    exact (Nat.add_sub_of_le hl).symm

theorem lexUp_sound {n w : ℕ} (T U : Finset (Fin n))
    (b : Fin n ≃ Fin n) (hb : ∀ i, digit w i.val = (b i).val)
    (hu : ∀ i, i ∈ U ↔ b i ∈ T) (k : ℕ) (hk : k ≤ n)
    (h : pack T % 2^k ≤ pack U % 2^k) :
    (lexUp n w k).testBit (pack T) = true := by
  induction k with
  | zero => exact full_bit (pack_lt T)
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have hbi : digit w k = (b i).val := hb i
    have ha : (col n k).testBit (pack T) = (pack T).testBit k := by
      exact Bool.eq_iff_iff.mpr ((col_at T i).trans (pack_test T i).symm)
    have hc : (col n (digit w k)).testBit (pack T) = (pack U).testBit k := by
      rw [hbi]
      exact Bool.eq_iff_iff.mpr ((col_at T (b i)).trans ((hu i).symm.trans (pack_test U i).symm))
    rw [nextMod,nextMod] at h
    have ht := Nat.mod_lt (pack U) (Nat.two_pow_pos k)
    rw [lexUp]
    dsimp only
    split
    · rename_i hfix
      rw [← hfix,ha] at hc
      rw [hc] at h
      exact ih (by omega) (by omega)
    · rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,
        Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,neg_at,neg_at,
        Nat.testBit_xor,ha,hc]
      cases he : (pack T).testBit k <;> cases hf : (pack U).testBit k <;>
        simp [he,hf] at h ⊢
      all_goals first | omega | exact ih (by omega) (by omega)

theorem lex_sound {n w : ℕ} (T : Finset (Fin n)) (b : Fin n ≃ Fin n)
    (hb : ∀ i, digit w i.val = (b i).val)
    (h : pack T ≤ pack (Finset.univ.filter fun i => b i ∈ T)) :
    (lexMask n w).testBit (pack T) = true := by
  let U := Finset.univ.filter fun i => b i ∈ T
  apply lexUp_sound T U b hb (by intro i; simp [U]) n le_rfl
  rw [Nat.mod_eq_of_lt (pack_lt T),Nat.mod_eq_of_lt (pack_lt U)]
  exact h


-- Instead of trusting the list, build the proposed representatives by extension.
-- The verification below works for arbitrary tables of natural numbers.
def grow (q n s : ℕ) : ℕ :=
  let v := (s * 0x100008000400020001000080004000200010000800040002000100008000400020001) &&&
    0x1000040001000040001000040001000040001000040001000040001000040001000040001
  (q ^^^ (q &&& (v*s))) ||| (s <<< (18*n)) ||| (v <<< n)

def link (prev : ℕ → ℕ) (n w i code : ℕ) : ℕ :=
  let x := (code >>> (w*(i % 64))) &&& ((1 <<< w)-1)
  grow (prev (x >>> n)) n (x &&& ((1 <<< n)-1))

def Covers (n m : ℕ) (d : ℕ → ℕ) : Prop :=
  ∀ P : SimpleGraph (Fin n), Good P → ∃ k : ℕ, k < m ∧ Rep P (d k)

def identWord : ℕ := 0x2307b9ac5a928398a418820

-- Each 19-bit lane stores the possible images of one vertex.
-- An instruction chooses the rank of the next image among those still
-- available. Prefix sums in disjoint lanes select it in a few operations.
-- All decoded maps are checked from scratch, even for malformed instructions.
def lanes : ℕ := 0x800010000200004000080001000020000400008000100002000040000800010000200004000080001
def scatter (a : ℕ) := ((a &&& 262143) * vbar) &&& lanes

-- Evaluate the state before passing it on, to avoid duplicating nested
-- arithmetic expressions during kernel reduction.
def forceNat {α : Type} (x : ℕ) (f : ℕ → α) : α :=
  Nat.casesOn x (f 0) (fun k => f (Nat.succ k))

def unpackMap (h : ℕ) (u : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, w, z => (w,z)
  | k+1, ord, a, w, z =>
    let i := ord &&& 31
    let p := scatter (a >>> (19*i))
    let c := p % 524287
    let r := z % c
    forceNat (18 - ((((p*lanes + (31-r)*lanes) >>> 5) &&& lanes) % 524287)) fun j =>
    let o := ((h >>> (18*j)) &&& 262143) * lanes
    let t := (1 <<< j) * lanes ||| (u i o)
    forceNat (a ^^^ (a &&& t)) fun a' =>
    forceNat (w ||| (j <<< (5*i))) fun w' =>
    forceNat (z / c) fun z' =>
    unpackMap h u k (ord >>> 5) a' w' z'

def isoMap (n q h z : ℕ) : ℕ × ℕ :=
  if z % 2 = 0 then (identWord,z/2) else
  if z % 4 = 1 then
    let i := (z/4) % n
    let j := (z/4/n) % n
    let v := i ^^^ j
    (identWord ^^^ ((v <<< (5*i)) ||| (v <<< (5*j))),z/4/n/n)
  else
    unpackMap h (fun i o => (scatter (q >>> (18*i))*524287) ^^^ o)
      n identWord (lanes*((1 <<< n)-1)) 0 (z/4)

def badMap (n h z : ℕ) : ℕ × ℕ :=
  unpackMap h (fun i o => (scatter (0xffc03ff00ff403db00ed803f600f2403b400dc803c9 >>> (18*i))*524287) &&& o)
    10 0x60104a431d28 (lanes*((1 <<< (n+1))-1)) 0 z

def topBit : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a =>
    let t := 1 <<< k
    let b := a >>> t
    if b = 0 then topBit k a else t + topBit k b

def scan (n q m : ℕ) (d : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => a == 0
  | k+1, a, z =>
    if a = 0 then true else
    let s := topBit n a
    let h := grow q n s
    if z % 2 = 0 then
      let p := badMap n h (z/2)
      scan n q m d k (a &&& avoid n q p.1) p.2
    else
      let i := (z/2) % m
      let p := isoMap (n+1) h (d i) (z/2/m)
      checkIso n q s p.1 (d i) &&
        scan n q m d k (a ^^^ (1 <<< s)) p.2

def trim (n q m : ℕ) (d : ℕ → ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, z => scan n q m d 512 a z
  | k+1, a, z =>
    let p := isoMap n q q z
    let b := if checkAuto n q p.1 then a &&& lexMask n p.1 else a
    trim n q m d k b p.2

def checkRow (n q m : ℕ) (d : ℕ → ℕ) (z : ℕ) : Bool :=
  trim n q m d (z%128) (mask n q) (z/128)

def batch (n : ℕ) (a : ℕ → ℕ) (m : ℕ) (d : ℕ → ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, z::zs => checkRow n (a i) m d z && batch n a m d (i+1) zs

theorem scan_sound {n q m : ℕ} {d : ℕ → ℕ} (hn : n < 18) (hm : 0 < m)
    (T : Finset (Fin n)) {P : SimpleGraph (Fin (n+1))} {p : Fin (n+1) ≃ Fin (n+1)}
    (hp : Safe P) (hc : ∀ i j, P.Adj (p i) (p j) ↔ child n q (pack T) i.val j.val)
    {k a z : ℕ} (ha : a.testBit (pack T) = true) (h : scan n q m d k a z = true) :
    ∃ i : ℕ, i < m ∧ Rep P (d i) := by
  induction k generalizing a z with
  | zero =>
    simp only [scan,beq_iff_eq] at h
    simp [h] at ha
  | succ k ih =>
    have e : a ≠ 0 := by intro e; simp [e] at ha
    simp only [scan,if_neg e] at h
    split at h
    · exact ih (by rw [Nat.testBit_and,Bool.and_eq_true]; exact ⟨ha,avoid_sound T _ hp hc⟩) h
    · rw [Bool.and_eq_true] at h
      by_cases he : topBit n a = pack T
      · rw [he] at h
        exact ⟨_,Nat.mod_lt _ hm,iso_sound hn hc h.1⟩
      · have hb : (a ^^^ (1 <<< topBit n a)).testBit (pack T) = true := by
          rw [Nat.testBit_xor,bitOne,ha,decide_eq_false he]
          rfl
        exact ih hb h.2

theorem trim_sound {n q m : ℕ} {d : ℕ → ℕ} (hn : n < 18) (hpos : 0 < n) (hm : 0 < m)
    (T : Finset (Fin n))
    (hmin : ∀ b : Fin n ≃ Fin n, (∀ i j, arc q (b i).val (b j).val ↔ arc q i.val j.val) →
        pack T ≤ pack (Finset.univ.filter fun i => b i ∈ T))
    {P : SimpleGraph (Fin (n+1))} {p : Fin (n+1) ≃ Fin (n+1)}
    (hp : Safe P) (hc : ∀ i j, P.Adj (p i) (p j) ↔ child n q (pack T) i.val j.val)
    {k a z : ℕ} (ha : a.testBit (pack T) = true) (h : trim n q m d k a z = true) :
    ∃ i : ℕ, i < m ∧ Rep P (d i) := by
  induction k generalizing a z with
  | zero => exact scan_sound hn hm T hp hc ha h
  | succ k ih =>
    simp only [trim] at h
    split at h
    · rename_i hauto
      obtain ⟨b,hb,hr⟩ := auto_sound hn hpos hauto
      apply ih _ h
      rw [Nat.testBit_and,Bool.and_eq_true]
      exact ⟨ha,lex_sound T b hb (hmin b hr)⟩
    · exact ih ha h

def RangeOK (n : ℕ) (a : ℕ → ℕ) (m : ℕ) (d : ℕ → ℕ) (lo hi : ℕ) : Prop :=
  ∀ i : ℕ, lo ≤ i → i < hi → ∃ z, checkRow n (a i) m d z = true

theorem rows {n m lo hi : ℕ} {a d : ℕ → ℕ} (zs : List ℕ)
    (len : hi = lo + zs.length) (h : batch n a m d lo zs = true) :
    RangeOK n a m d lo hi := by
  induction zs generalizing lo with
  | nil =>
    simp only [List.length_nil] at len
    intro i le lt
    omega
  | cons z zs ih =>
    rw [batch,Bool.and_eq_true] at h
    rw [List.length_cons] at len
    intro i le lt
    by_cases e : lo = i
    · exact ⟨z,e ▸ h.1⟩
    · exact ih (by omega) h.2 i (by omega) lt

theorem joinRows {n m lo hi mid : ℕ} {a d : ℕ → ℕ}
    (l : RangeOK n a m d lo mid) (r : RangeOK n a m d mid hi) :
    RangeOK n a m d lo hi := by
  intro i le lt
  by_cases h : i < mid
  · exact l i le h
  · exact r i (by omega) lt

theorem extend {n t m : ℕ} {a d : ℕ → ℕ} (hn : n < 18) (hpos : 0 < n) (hm : 0 < m)
    (prev : Covers n t a) (step : RangeOK n a m d 0 t) : Covers (n+1) m d := by
  intro P hp
  obtain ⟨H,hH,e,S,hg⟩ := peel hpos P hp
  obtain ⟨i,hi,hr⟩ := prev H hH
  obtain ⟨T,ht,hmin,p,hc⟩ := liftMin hg hr
  obtain ⟨z,hz⟩ := step i (Nat.zero_le i) hi
  exact trim_sound hn hpos hm T hmin hp.2 hc (mask_sound T ht) hz

theorem start : Covers 1 1 (fun _ => 0) := by
  intro P _
  refine ⟨0,by decide,Equiv.refl _,fun i j => ?_⟩
  have he : i = j := Subsingleton.elim _ _
  subst j
  simp [arc]

end Mtf

namespace Mtf

def data1 (_ : ℕ) : ℕ := 0
def data2 (i : ℕ) := link data1 1 2 i (0x1)
def data3 (i : ℕ) := link data2 2 2 i (0x1)
def data4 (i : ℕ) := link data3 3 3 i (0x31)
def data5 (i : ℕ) := link data4 4 5 i (0x5a61)
def data6 (i : ℕ) := link data5 5 7 i (0xb319181)
def data7 (i : ℕ) := link data6 6 8 i (0xd9c386464301)
def data8 (i : ℕ) := link data7 7 10 i (0xb9a83a6658932036188620c01)
def data9 (i : ℕ) := link data8 8 12 i (0x966907903803703719619664507519403306106206103001)
def data10 (i : ℕ) := link data9 9 13 i (0x7e67c07e07f33782f80fc0be156c33407803b01d00e83321992c460e0b0c0b729301d8e0c196263161406806103100c406001)
def data11 (i : ℕ) := link data10 10 15 i (0xf333e01fc01f60ce807c01f8156c03d80fb19b605eb90d4c9a05750a6807d017901dc2ce330c251801ee1a5c07b81764c2c865807a807400e601c8038807106600cbc19701ae299a2c346440167034c06a8523816701d003a4b0301c602d00c9c1930986064a019006080c200c4030403)
def data12 (i : ℕ) := link data11 11 17 i (if i < 64 then (0x8c944c01e601720349003c80aa300f180b8b604590a1c6111c08498448c21c07090c5c18c080e000f010c8006be00dc006d8036801b40659032c019602c2e035601ab04358c1ac039614ca858502c1202c801a380d18069c148d0a4400b20071e02ce00e40072e281201ca01c580e1c058c038616030701805920648032404c18260c24460323058) else (if i < 128 then (0xe805f401f9819c803ad02f0832c40bc230dc01ec01f5069a807d2066800f300f982ac801e401f20cd900bc60a62057100f880bbdc860853002b801bc205de19af00f7815a58c5c286d02b5815b00adc0e2d9416aa0b50a5a05ac4296007b214580aab00f580ba803ac19a9e014d08a6c12c42e901d4866a421d2166802b40669f224f8527d213214) else (0x3bccdd803ec05f6667b00fd827eb30750e3a851d02a)))
def data13 (i : ℕ) := link data12 12 20 i (if i < 128 then (if i < 64 then (0x412644136041099402143a0343a0073902a371c0359c0366c032cc0363c036681361c0362913623036390359443606636262356c03136035130351643590c35066331c033130313303106622d1031007220312d2032c0072c10c2b10c2200d21d101f05a1d01d211282100d200431f04a1f00e1d1831f00d1e00e1e0321d00d1d0431d00e1d0a60400d1800d16c08110521204c100070b850040070b00e0304c) else (0x4ea044e8841f0874e0434e04a4d7004c5084c6084b00e4b7004b5084b6084b5824b6244b1194b0431d10b4a04a4a00e461834a01549b103614c218624403936223451414900e4825848183480434858244e80460664808c1f04d4704346119465084600e46043460592191235360361c845015442844402a4433044015440314420544360442644406643264430664339043360420663623242360218524203c)) else (if i < 192 then (0x65214650386501564c0164c05640166401b64407644896408564c816421263a6463a146320563015632036301b6340b6206662015620076221462264618286102a61007612146000760038600154e2a45f00e463185f7005fc083601b341035c0a15c80a500155c015510153501d5a00b59540594a0584a058340572a0560165521455015542145182852428520075102a51007500075000b4e00d1d0664ea80) else (if i < 256 then (0x7d0077c0037a00d50205512057a20c7a00b792057980a2028154205782c0784307820c740347402a74007684057340c6940573430720037100770034700076f80c6f0036e0076e02a6d0036d0076d0666d00b6c8146c0156c0076c00b6b8a06b4a06b41461205694146a4146a038680156a0a169015698286902a69007680076800b6240b67390670156721467016668a0662a0662144b31846f004b845650a1) else (0x896668901b89007890038900f8880c880038600f87814870158700b860038600b861998600786027858688502a858288500b85007840278401b8400b8404e8404a8366083029834288302a830278380b838078202782438642168200b80c507fc307ec2881850814508142880428810297f428800347e02a800527f0157e00b7e0077d4307d40c))))
def data14 (i : ℕ) := link data13 13 22 i (if i < 384 then (if i < 192 then (if i < 64 then (0x19870066230161a04668031726205543018a4c062803142620582911887006248917a4905e54417402c5839017e0305e90c1325105c13016a00c5a1c0169908581c01531805694415883056360141b004c6c01418c032862150e4054360140660509441324304744211c01c46360118cc04460311002c2998007e2804100a100034400070f80c432d100cc0343005a0b807430066085440304c0088168210a20b62082a1280981282400e0800340c052) else (if i < 128 then (0x1989c0662311705c08464421185084066210e40622700c81583285220a6085d00720a448210520c003c5a2d00b91288003c1a08c87e8071fe1085940c18d030518031f19107a390118f007123015a7006e130161b006e9c0132700509c01bc0645a6c01b0700538c0119b0055c2011d300614c0140f00682231a05304c3c01ac4305c3c0142b0062823168f00668070c08345d00e160f00584c818a01c681c814230468330188f005e21316a01c663c0) else (0x2e8230b2608142908901681404e08c4150c013832912160530a9403170e40503901518c05e50c1688c4554220c805c661c41887205a80b1607407c0391607205a1c818a04c6680b18a02c5e1c820803c5d00d240074a2284278a109e032278054943302700549a0312608149603125842896032250d8094015244500584462399108c2642319108c491228e408c9282289908a06614211888862221910886141888c87a3501704d06240d14201c5840e))) else (if i < 256 then (0x382204e0043370128da00e360828d601533009ca61033388c4b13102a04706240b198cc05a2131885c04c11c2a84a02106209c214300871404b09e02b2584683211333d2103201d188d80a844816101c622230b604882a90290504c610c318230c418331010cbc183310230c0183317800c4d8030010cc10a42f4604c008c302604be0b12f8288bf00b2f021c9ee8025ba00bf0342f542094e802fc064bc0662f0230bc10c2f48605e2231785305d02a) else (if i < 320 then (0x5708955a225588815611885800e1600a15800555e2035752015c2125700595d4015708155c08556806d5c01b5688155a01556880d5a40b49105142038500034fa1a219040d3e00e4f00393c3184f50208a5424e30205a15816006c6582415881c6215816806c5620d1598312c0a11504344c02e1400b85c02e1380745001d16c7004c01d44a0a100a803fa810fb1203e8128b42583d8128ee00e3b1c00e8608390c60e4700390038e2700389820e2582) else (0x5bb0156dc0857501570c05306205740165d085172c015c8215722125c885172390576a1171aa05c32016ea845c00c970c0857101d7001b5c081570a845c08516ec805be4056e9815712256e01b5b84156fb005746056e2055b8e416d1185b02a16c0855a806d6a4075752056280c5a08496620359ae416646659901d66016598e456601d5980556518956e85165260590885650e0594281652a0592a81650a15928516401d590055642035728515d580)))) else (if i < 576 then (if i < 448 then (0x82801e0602a81802e038c08060c2024c08010c20283080600e0040c7fa00dfe40c57a029fe0077f8035f900a7c802de42306d25019426465085194015648285920386480558e0166325018c8a0628d013d064618038e6318619c0187408613c00b4f006150218444158e0c172234363c00bde00304114e484560d880bf031570a14c0143313a015a2155708597a0a159081d642235e30056e2255db0155d4845c3210c18055d885176ca05c32816ec84) else (if i < 512 then (0x8880562202a88802e2004788014969085866a021d05287c12a212808810a16e305884292204a888198220c505b901e20e8087d9021e44887902a1e41a8790e21ec308460521e0155d70061e0315a50161f0c087b3021d0135c70221b62087104a1cc288560161c02a57284a1d0508731421c0295cf0061785087002e1c02787401e1585084e04a1b0838461421b00786a1421885086aa0216450861a020d0058480a610428822052070148300aa0a282) else (0x8d00a6320298d2122330508c90a2312448c014a304288c00d23002a8ba11a2e04a8b90862e0278b80a62f8028be109662668b4051662138b102a2c42859881e2d4308a90aa2c02a8b40162c0318b20562c80b8b009e2a80b8a902a2b4288a80aa2a4218a80a62a4038a809e2a80789b9022602789b60226039609c1228482880166204588a51222964089e01e266608993022600b89a122278c05c0855722165c08ca242168749422128488c0d21e4c8))) else (if i < 640 then (0x8e48524a0328e40962d01592014a4202a9100aa4803491c942470529160c24382891c142468509180aa468288f202a4482891002e4401590802e420079079024002790202a4000b90012a418488fc0963e0278fa06a2c42a8fc212390158b40962e4298f82163f9808f82363e04a8f806e3e8c88fa1223e8588f61423d0148f00563c00b8f21223a8488e809e3a8588e88ca3a2128e806e3a0708e81ca3800b8e01523804a8d80a63602a87590234051) else (if i < 704 then (0x9881ca620319880ce6201b98803e4280a9820324480a9820c25e0039746425309497003e5c0329700c65d03095e0525b0a096a2825a01696a05258814914052560159602865803895802e5500c95000e5000f94c0525201594802e5000394002e5019994001e5002793c1a24f0289380aa4e00b93801e4d19893092a4c04a9349224d0589341224c00b93006e4c04e93003e4c02792f8024ae108b40d24aa1092a8c23f8c092a1a22a41a92802e3e84a) else (0x9ae6666a0039a801e6a0279a999a6a00f9a802e6a01b9a006e680279a001e6808d9a02166706899c0e2670289980aa6600b99801e6500c99000e4de4098c1c263030)))))
def data15 (i : ℕ) := link data14 14 24 i (if i < 704 then (if i < 320 then (if i < 128 then (if i < 64 then (0xe98240d683011980c11a22211890c0e900711a21111893006744010c1c810983010e0131001c41003300909c010c48c0e43c00d03c00c50260e900e0800170794300d01c40d89300d01c00ce2500bc9240c50380c08310c4a810b85880bc5440b85440b600b0bb0110b94090b84890ba2300b83600b982409898809912409820c09790009640309240609240309060309039009098808c39008e80608c9880746c007463006600a06063004900a033e000304c001c05a02805a014a600204c0) else (0x13827010023111c23210c2321086c01ad8421ae1281a62c01a21c00cc50c0e740c1a6160060c3019140c15c3c018f00318d130099130175026161c20164c30090a030689c00606c00e98c0060c6005c6c007cc300800530614c00fa1c010a68015c6c011f40810903206a22212200711600e12903410980313840b11014c12300310883210c4c811a23010e03210a4c01102131083c01106c01449c012902613a4880cc23202840d1101c403020d10e02311f44011d40c07d43011e4880b83c0)) else (if i < 192 then (0xb98300bc14c3026400801282cc4482d04842ca8300ba8300c41380c850c2cb8010b98212c09300c2821090a810d01c824001d0340172bb0222863800d62222ae4061d213028644229440b2301580b88130cc4c40bc1c80c51240cc1c40c08130c01c80b81c80cc1c80c501c1d10341c04c81cc00f19c059090a420c83302302642303600b83301fc2b01d5e001d805a0674801cc05a1dc1130b88320340560b84c81cc01d03100d0800560c50341da60802c44a1c24031ca00d1b80661b8360) else (if i < 256 then (0x3b11a00801133a803907c6302e81413a802b02200e0220071c64c00904380c88510b805a01405a31818335e05907fc0035e04335e04c359e0035808c09a08c35010c3200b132c0b13380b131c0b10924140c984131c18a3431083391303340a81b06053280a23283603283300c940931c22531e48231d13031c33009b00331d04a0e84480c83600b87400c402e06a00d0e40270c502a06010d2b81d02d901c0b87800cc2311a001d0c014c0c28030c51302081580cc48c2874800b98031a4825) else (0x5074805070a05044074f8225502007502a104fca504fca144fc2254ff4404ff8404ce4884be01a4c12054b0a054f20154dd4804d14014bc2054b420348854230002e0e983009020b06834811a88409820708c21509043409240c08820b08c23808c2070bc1580b81580d81580d015831818c08c21c09820d10c88609042c09820e08c20d44e02a09860c08c60c07810d080aa03b51a006c02e08010b30102a44001d41431841400e2841413e44070e84582851411d202a3947403a450a3de40a)))) else (if i < 512 then (if i < 384 then (0x535a1453401d53421553401553419953401753082153282453126051f24053138053281451803653003153201553280653003653201653280352c2215291a05290e05190e05180355110a150f0a05251405250a052134051d3405212605212a05192a051803350b0a052003351f10951f14051cb4051c24151c2035192605182255180b151801551809535e08c5060a151809c5190a15182155170a051318051308251001d50a8a050b40850560150a814508203507460507401504221504601) else (if i < 448 then (0x568ca0568b0456930456903256901656548456540556548155420d54c29255820355740b55420555140b554a1455401555401d55420b55420355401755009555029254f00a54f02854e03854a46054801654440754540b544205544225544a6454460354420354420754426654421354439154421554401754401d544016544a1454401e54501b54001d540a1453e0a25400b15400a15110705410305400a953e0a853c03853c0155392605380a65390e0539462538215538203534225535aa0) else (0x5fa0130bb8205054055f54055f14085f02145f201a5ec0435ed0451a6803326a105382235cc2135cc2125383915cc4895cc4855cc0865cc09654403c5cd4845cc0875cd0855cc2865cc2855cc2165cd4645342665ce032538a945cc2255cc2215cca305cc2325ce2305c80325c80a35c80335c80aa5c803a5c842a5c81995c84a85c4c805c31205c02215c12145c12305c30125b8c085ab1185ab4085ab0285ab0305ab0605a84895a8c085a84075a92305a82125a421458990159420558c128))) else (if i < 576 then (0x61a062619484616032528223606052616062614c846141855a8c056120626122606040723330c06040365f029461180534e40a327a0009b0224fd4845f54a056a0a85fe0a831e0a260b0426021215fe1286092605fa1216090a85f0ca056842a5fcca06040325c212151830360604a60724060604660600760202356b0285a8c284fc285604ca05c0c215c10165a94885fe01a31c2314f88165fa2300bb03031c2151ae0255fa0855fa2841ad3404cb5005f9b005fa320579c085ba0855fa007) else (if i < 640 then (0x52003535c2455182a164c06653021565084565104351021541784163821532910a3582c831d10a33823150028564a34035c70433210a32e10a32203132e03160ec014d74805bec8062c20750e228504605357880615c8062b40851c20753082351c2435c602a5ff0124de0071ae00d568a055b18285102834ff4805046816282235182235042235046215902254fc4895882255840a61a42386111205682a26195205c022561112835014c6002256238405fd80556a4885918055970055f2488) else (0x7368846062057304927388525c022373a700738a827358847358505aec80734c5073505231e10a4cf4807364285a82075c0207582c80736620735a80734e8073508573501373401b73500773268073001b6f1b006f0f006f04c06e30c06ee4c06f04c46f044c6ed8c06ee40c6ec41c6ec01d6e87006dd8034e340869481448a29067540866620553122150220551d2411a68226530605152215180a54ce8304fc2154f821565cf005308a13450453510453314c03610455042a13278801b300a))))) else (if i < 1088 then (if i < 896 then (if i < 768 then (0x5ae4887893007890c05c809b58a407784608787300784f007850c0784c3078440a7850c178504a6282135a9c0877dc086282834d200e77a00b778a8077a02877843874a41274e414746c28770029755c014fb84074a40a76105053409b75c48275f28075ce8075d013751a807580294c340158240a4c4a0574841232689058201a742620741a8073d4c073c88572b28073d8c073e02973c0394fe8424cf40873c80773d88473c43873d64073962031e18273849260704273942860222173a428) else (if i < 832 then (0x7a68c06070487b85287bc2057bc1057be0287871057b84286050a874b0507b68847876007b48c47856407b60857b50855a82137b60387a56407a164079a448792448778a817b044875d48273e8057ac40a74b0127a482573e02577a0387aa8c078441a4fe8127a680579a4286030127a70c078c216778a114fe8505f221278202c7730137a30c079cc3079c43874f01479ccc063c2c14ce8124be8125a6c805ed0c14d201631e40a6282a150a01c361a805f0a0578e21278d8845a921278d8a0) else (0x5a821635e2886142856468127bc3055a80877e200d5a82327a688461702880d2507f12847e91287b843860442a0b980979a02a8058845bf0486010167c88855f02155ec0c36388168008c4604a057847087844388004c8740e80778a820bb8017490525c02317c00563246487e4ac07e44a87366806061057316807397007928845fd0167e485031c60578a6087c001b7e10527a304a7dd2807412825c03217c007458e40a60444a7cd30035010e7cc0477cd6207b84585c70287c801b7c900b))) else (if i < 960 then (0x88842887a0d087882987880b85c04985264085848285084864c7046111226507044fc25883c58283858277803974a01a628c1160429260c6087c40597c00598400595f148878d4287e00397c805983c48a83c49283848a7f045864a1487e82167a504a7e202982084a83e03183d9805f302883d01283c43883d61083c48283d68083843883848283402783402b83448a834482834d80834cc08220078221038226208206605b2c8082200b7c3280538207820a08821b00820e408218c080e00b) else (if i < 1024 then (0x92c2c292c02792c0e092a4849282849282129268c075f600926084924212925a109260e092228291c01b91c28291c0e491c28691ce409140e08bac008b82668bac048b801d8b80158b82138ba0158ab0148a30848b50148820948b02138a42135328828850945402838a240a8ac40a8a24488a84288a42074c348050568088846888b4305442168a040a8a26405ce1308a20c88a20c08a24c08a21c08a204a8a14308a00328a00368a20c175d0518a003188d4308900c188c42188c0a188840a) else (0x992a10992610992210990812992212992013991a1099004999004b93684899004a99184898902596902598e84898280583c0698a042a8204e088842a9690a49260a494d0a48a044a94d05492602597a04a97805489308492a84883e62095621288c4a1979a1097802792628494d28497a0a0822d00979a809590c4979e0088c46192608594d02594da8094d85094c05392684894c04a85700993b02193562093502193421293404e93004e93228293208392423293007091c858931031933021)))) else (if i < 1280 then (if i < 1152 then (0x990a129f60149f405499602598d8c093484a8a10158a1085822b009ec2829dec209dd5809dd4809dec809d96809dccc09d62c09d22509dc8688a04329de8289310519d92849dc06a9d93809d92809d92829daa809d8ac09d887097a02389240a8938049d802a9d88689680c69da8289258129d90c49170219d4a4888140a99e0259d20079cb2809ce2829cd2809a48039a5e409a58589a58489a40499a40599a40679a404b9a404e9a405a9a404a9a080a99c80a99421299404a8ba990992e00) else (if i < 1216 then (0x8a003aa12700a14cc08227008a4232a1e6408a103495ca48964a4883e23083ea80a1b480a192105cc09b5cc266a17480a14ac0a14ca0a15210a15290a0ca308a0033a11b00a00a12a15282a15212a140a29f5214a123049f6212a1220a538213a1004a538283a100c2a12105a0f210a0d0309f604aa0841a87841a86041aa018c0a0221094c04b94a0e097884c9962149792a09fd4a09fd2a09fc0c497921483e680924a1292a0258380c99fd2149fa0c49f48549788549f484c99084a9f5e00) else (0xaf40c3aec033af00339a4843af2084af1012af1030af30a0af0032af2005af00a1af008daf001baf0027aef030aed012aec031aed003aec01baec00fa65610a4f190a4fc00a4cc12a4c412a4f410a30612a44452a2824aa4c45497881ca4c054a30232a47c00a46c10a46412a460138b8c64a31250a33210a30270a30212a30216a30072a28027a25e00a26210a17c00a15e008a041aa26013a12e00a26007a0de008b0c11a242099310619ff420a26032822119a15680a1e448a0ce10a21610))) else (if i < 1344 then (0xb1d028b20029b19028b1c034b1402ab1c052b18015b1400bb14007b11030b1100cb10007b0c003b09e40b0824ab0804ab08059b0804bb08049b0a00bb0804eb08067b0a027b06606af30e0b07600b06680b06380b06280b06281b06282b050b0afd0b0b04031b05070b040a2afd070af10b0af1070b021c0b020c0b01030afc072afc0e4afc0a4afd2a0afc2a2af0072afc0b1af00b1aec072afb0c0af80c1af9030af8058af8031af5030af5070af50d0af70c0af40d8af40c1af405aaf00a5) else (if i < 1408 then (0xb3c01bb3d005b3c007b3c085b3f084b3b640b390a4af20a4b39084b310a4b3804ab30027b390c4b3801bb3b0c0b370a0b36028b3402ab2c007b34007b35084b31084b300b0b300b1b3001bb30131b30121b2c0a8b2c085b2b600b29610b252c0b29210b29230b25068b29068b28232afa0c8b28032af20a1b28027aed061b2800bb2801baf2085b25038aed031b2400baf1032b251c0b250c0b250c8afa0c2b2406ab24027af2025b220d0b1f050b22250b1b030b17028b22050b21050b21028) else (0xb5d999b5c01bb5c007b5c003b5c00fb5a00cb58003b56068b56028b5402ab54007b50027b5004eb5004ab5000bb4c003b4c007b4c027b4c666b4c00fb4c00bb4c01bb4c09bb4a660b400a5b48031b4a070b4a0b0b4a030b48072b480b2b48033b48032b48027b4000fb4800fb46094b46034b44015b46014b44007b4400bb43980b420a4b42084b42184b40085b4008db40185b40027b40007b4001bb3f980))))))
def data16 (i : ℕ) := link data15 15 26 i (if i < 832 then (if i < 384 then (if i < 192 then (if i < 64 then (0x1d740886c80b106b20181101310866a005a0e401b6e0806d06051b30d806cca041ad04c0070c4219a082c5f980303a600c3a082518185005a89300ed600458902312e48440c84c812f9010070a4211354003a85c00ea009c3a87800ea00d83a95440ea10583a841c0eb09883a488c0e9200c3a05880e5a00c38c4300e3a0c03886300e118c03841300d230c0320cc00d440c4070a0308532001518c00c84058323c000bd249021c82206a502413540903a05600ec680035500c09850c01d40c003600500a130002b18100ad404008d10) else (if i < 128 then (0xa0834a5241000a081ca458402902d00a4514028d22806cce0028b4280a182252860984a182212861884a1860128608c4a186902862ac0a180b12861264a1422828418509fc22127e18509f550027e12509f424627c50149f424127d1c0078828527d05049f00a627342109cf40027142809c28422538e0021183023c41c007020b032610421244801c90300e888303a41602209c001418308264021f0c4807088a201c10e0090438072041c78a0661e210387886051dc090c76e0431dd1a807742120ea005c7740511dc1230770c84) else (0x2e248c0b7ec002ad200cb6c4182db0070b6a01c2d38818a5440d1de3804b4201c2cc00d4b380352cd0508ab00351de180ca511212cc0294b310502cc0254b069402bac500ab601a2ac014caf52402ac00ccae82232ba4d00a431402bb0070aea01c2ba4a80ae82a10870504a8aa202b6d108adc2032b6480cad82032b6090cad820727d2d00ad42032b2080cab69102ad2090ab00512ad0054aad8402aa6280aad0c02ab2300aaa01c2aa80589c40a12aa0074aa20162a48058a8c0512a22a20a6801d29a4148a63140298c280a4f082))) else (if i < 256 then (0x32f0288cb80a332d1804cb40a83291804ca02233291280ca02a232812a0ca00a232802a8c982663269038c980ac3279030c971803200254b968042940a18c822482e240e0c7a0a22950484b3105829241c0a510703160894c57100314c500a580a62954480c5001d30f8058c2601530f200cc3201630a0894c3024530c4980c26a14307a180c192603000894c01b40300280cbf801d2fb6180be881c2fb2048bd82252ecc9007725102eccc00acf2002ec210cb6a8a02aac900ab324029cc9007724302dc02c4ab00362e202c4b8d188) else (if i < 320 then (0x36800d4da001d3680054da00173680998da11993640a48d7020b3581824d6c81435a080cd67408358028cd600173568484d5813135604e0d5809535602e0bf801f34ec300d3a0c834e80e0d182253472850d16810343a040d0e840335a060cec43033b00e0ce54093390054ce04153380074ce041c33800f0ce009c3380070ce101c3380078cdc4053371210cba80c335a040cd2016335a020cce8603330288cce880333a020a186113301284cc44a033102a0cc00a3328028cca0033330a060cc6808330a208cba88832e82a0ca00a9) else (0x391c480ea84a83aa3204eac8053aa2604ea82323ab0814e9c40b3a70058e882213910850e68c08286088ce68c8839a3420e68c0c39a6980e68036397a4006be1403983210ab22482be8920e6423039900c86be4c02bf8068ab60162bfa440e5c5013978500e4302839602b0e5cd00396e4003ac48439630a0e5c2503970148e5c21238ac500e470300ea3230e534081dd080ce500b139202c4e54c083291884cc68883930848ca42a138ba400e2b40838b8500e2801737d8280df11060e80720dee88037b80a0deb02834e0a48c89203)))) else (if i < 576 then (if i < 448 then (0x3bb21049f46013978900ee80963bb0218e2e2403ba0a14ee54083af0848ee50483ac1294ed80a33b40294eb82323b73400ed82153b70850ede0503ae0858ede0143b73020ed63003b008d0eb82343b53200eb82923b2081cec00363aa00d8ec95083b54120ed54083b045209ef0a03b202a8ec82523b32404eb82523b30814ec82163b33400ec8d083b250a0ec00723b13200eb8d803b030a0ec02153b08850eb80723aa01c8ec63003ae3410ec30503b1c100ec30483b041a0ec71003af2c10e6842e3af0850eb82123af3200eb7040) else (if i < 512 then (0x3d55400f515013a19108b8d08a3d308a03a82383d38480f448213d180c0f414813d01218f414843cf2188f282953cf1220f3d4803ce4230f3940c3be5084f3d5003cf8480f348213cd5200f314843cc1214f310853cc5014f2e3103cb0848f24c103c20894ee82453c28484f084893c22218f088163c25210f0908c3bc2094ee88253be0894efc2413c12048f044883c10218cc49883291980efe2403be1804ef82413bf8500efd140333a220ef48413bda100ef00873bc0a18ef02853bc5084ef28603bd8500ef31203bb1224c9e08c) else (0x37dc0c0e5450942d0850df44a042d09410a348037ec0a0e28c28268a0c09ac2853a630849f45094238480e9901638a1920e5a9013a6401ce514883a03084e6148826a20586cc80503b12200ec882038c0c060b0300e108303c280540604a40e38203fa5a00df70281dd48c0e5c2160eb0f00fba04a3ee7800fbce000e81700fba1423ec202cfa028630e208cefa6013ce8484f4a1213e0088478848727d1910f7c2283c21214f7d0283da5204f642413d60258f6c22133a00f0ca00ac33002c8f678003d70848f5c2213d508a0f08087))) else (if i < 704 then (if i < 640 then (0x30b90193bc00e29d84613ba4414ee11247707044d4c028a5020727e18153296804bc81483c40324b58280afa3024a88c08e5a5404a96100e4182827c088cdd220c27e188529168027c1884e61c803a609843a02384060838bb08491820d052130283a60894e802253a2089517a094482c0a116152042e089508822548c405920b005488c0492030284780a846fc0524636401038c0c43440a9144e001ad08310d103245111207320a244eac01113240444c1085ac01a29a0c0cb38303438088d0d410543502c10d14881b32d007740a3) else (0x571114155a281570328155990456cc0c12d120556b8a0158448826a520557e40855b0160f7d3083b371015619045588a086cc20539202c8e500b25568a0955a0855543a0155908327c0a8952641853b9c015227005426c014fa70054820c14f0f0053a3c014fe30053c802d4f08d038590294e9b003fa38214c640c2e248849ba81427c029547880b035130077050c2a22230b4a1482ac852145285027e888402824e50c6810b688a12700a849f02a12e618853c98a02a00d04af80351dc09493f60284f39280a612412730214ba5260)) else (if i < 768 then (0x5e702150c5048579841179a02a4c70c113443043947020e29c084bc8c10e5ad00512a0489fc0275db2a0176c8845da8161708a215c308156fc5025bf00a4ad84275bc14096f04035bb12116e080b59e24152b0a2158da44163400d28d8280b102072c6081c6cc44803b20854f200e57412486d20a25885c01166840583404908c22144ea405604b0056aa2115ba884558a4115fd3004e8451154a08554c12495e970041244515df040577902105a484450e4015d8a21424088d4f63005752140e484a839202a913c0155729c00edd908) else (0x634cc00e286086348054e412286274c0189b3003e009858950c055a4a050bd04861e10e1559281616c0a0fb9a803ee840cab68064bc88514231082cc882933584000a421d81021639688497fb030602085966e08429508551e890239108157e02165f80814ad82135f831217e02545f830a17e0ca05f808957e02155f660157de0605f689917cc4985f311897c964039642a17be30039242a17c90c043500c96053005f310297cc0315e8cc017cc0155e6cc017c040a5e984117a19805e7241179e3005e780c17984385e72211799980))))) else (if i < 1280 then (if i < 1024 then (if i < 896 then (0x5719c00e5cb4040722119f42145548290de604843451219bb04867218059c87086723c019c8b0467224519c960867220959c892467220d0eae25043442a16190a843642a163600c66b10c1972884668d80160560065ca30155e900669241198a9403940298e580a66623300e98d2038a081ce5021365aa3016894c05da2a0574b0c05e8a0155e690054e32110d140a5bc54096f95025eb2c016388c1591801576a03855b00e190083455322118fcb0055382118d280563b43009b481263534418d16404b2b2018d4805635a4018d4904) else (if i < 960 then (0x67f1c01a121056d7c401b5e0506d784417cc4386cfcc0188e0c04d0c121b3e0306ca2c110b8a21034e0051da9010eb1b00e5c24639511298790c25589a0155268058708510a14843bb2118afe9403950919632b005564a09ab2b0044f0851694b006a980a1610e8056922116963006a2a4106c910a654a2115ad280557414195d2806534409a0c88461f4c01a7002b4618981a7198069c6a01a716800219011a611203a20c84dd422161740a13450485e38481a068505f80a999f904a634ac018e8cc055432819fd60067f4c00ef4885) else (0x7062129ce48827350940b840317252121c9048272200adc8c48472000adc80039720009dc8084a71a1429c7c02571f2121c772403088858c3c88271d4121c7708071d4301c6d30071b4821c647007192821c384c227c02c9c5c80c70f8411c5ca082c3a441c3c8140eb1601c3ca1070e2128f4e50870d002cac820b70a0a88c388a23311980e6827263380a14980334083014e6823639208c8e502326f1c1018d290446f08491c58086ef45000d54091dd188931b02837780a1b765083b77021b3a9046d98981b5f20255422919f4032))) else (if i < 1152 then (if i < 1088 then (0x7988a21e3a3807994044ef9601796c600eb0c2578f2051e3c90478ec601e3c40a78e9821e3a28878f8c01e3b30078e8c01e3cb0078eac01e3a7003be1905e3807278f00c9e380d16275801e344823be1885e3807178e00c4e7c2217890305ce448278e00cde362807898300d3d1813086a81df20d02cd8420c3803577b864118112226a09606fc0944280960c583035da00e534090666a03455de44059183010d029242c60159700d142a0869cd14886d601650e822531e0a2937401573f00c5c6084a50b04a1c38a0a63448298d104a) else (0x7e808c9fa42127460345d900c93ca1625f4d0827d3b001f490a178f9801f300a97d20285f481a17d202c5f301a17cc00e5f480a97ce0235f3021a71d009df320a87cd02a1f320387cc8054b712127048c05e7b10478ec410efa7007c48251eb49202a15400b8a8827ba0a0cb9c6017b81069e3a40a7b400e9ed005a7350849c1220927c5c01eb612027a5a01ea041a7a81661ea043832e2070cc08383c75211e7b18079e8c21e7c30178e8c21e7a0c83be1815ce408a79f00c5e7807279f00c9e7803a3be1c04ef86813ca5605e6440a)) else (if i < 1216 then (0x86f8051e204497991889c188688548511fca124836449207a0a4853010e0da7007368a81f241417cb030576d08481f0a11e204c181e8a120e20257f28c11fa230483884916f040b8380a4a0e021282c8a0a0e25045bc140e0e5c005f8099a0dc04a8264a120da320837014a0b60a05bc108e09a284824409606086880d444603450480c9411c1882a80a8c120302c280882920340708050a0a03402580d408600228280b0c1202c1247f2094a00428280021a200007880001c5a6112474a9c01fcc3047f28095e7c6227e90c11fa0a50) else (0x8d0330237225078f188a0282c28d254023193048d24d023195408b10a0a2e92c08c12302346c008d0b0823454805f910957d850b8ca54020e02868c10305fc48828ca00aa3255008c7940231d5008c700ca3092a08c700e231e028640130a31c02a8b04a11ee40c18b12a022917008a4b4022915028382a0a27805989f802e27080789d820e26e013896016625888a8920a46238289334109cc21a6088e033223805a882d024cc280a881404a1dac8087d220a1f261087792021dc88487712121da21287701261ba212876016a1d404c)))) else (if i < 1472 then (if i < 1344 then (0x8f70c12515c0066010c651208494310524e2e00937120a4b041a77c106a0d430280c00ce151230838294247cc1091a8285fe28486411c0246950491c92824720a191a94824720235e62c0a46a0e091a808e4444826561a064202867389a01ceab0090c016a31a3048fe4a120b02838c68a123fe4248ffd0021f0a828ff92021d8a84876320a3da04a4221219e390157f35881e610858f18501e7908578e4415530a8170eac023a2c208ea520238c8608c65c023495408ca54123414828e0920a2ba4c071802aa38422870e02aa386028) else (if i < 1408 then (0x1e2583261a54097a5c0261c12298700ca6142819869301c380ca718032a61e048958930078830a7a810e8a186053cf94225e8f0027f2c80e8614096d002ce8e12095904899748848ea7202591484964098659122196408965880879620a16588885873820e1ce4829620c8658892196220c658a320962a48258a120962848658a130962a0c258e030962a180ebc981960780258414296104894ee50869c21d251248294c830a53e00594e780253e5008e0940a538f0094e830a53a0c89444a12531e0094d9200e69c60946b80251c04a) else (0x9ca2a0a6c86829be130a6b86829ca0a127184529c6092a7171809c5e002713c009c41a827116809c463020321509c403827108869c4009df4cc609be120a6f82c29b20a8a6c84c29ae0a8a6f84a49ae13826b84a29af12097085199aa0b826a84829aa121a6a84a29a803926922108c7700267bc009a0f0026842c098a8a1253bc0098a8a0a66a2a0986b102668a3070e0389e7841a999012a02c025800418663342091ad081f9e40498a0a91fe606098b21223ac04a98a086662a28098b031262a0c498a2a82620a0a98821283ac390))) else (if i < 1600 then (if i < 1536 then (0x9d7a01a916500a45140a8c4a02a45048a914038a0d823290c501a3f0506906300a3f8c028fc94099b42128ce604a3382128c22c0876014e66c0a4a1e8a0687b280a1e8a2287a301a191c02864302a18038a656030a0a8132834281877019682c320a0b8c0282c301a0a832282a0c4a0b0c0a825300a091c02824304a090c02824301a0803063fc049a06c302818281a060c6281c302a040c04c0009b2b62c927fb0c09fe0c067f83039e5c3027c43409d9c0c274c0549d1c6027108e09be3209f34c609cb610272f8009a81a0a6a8c82) else (0xa999c02a66302a998c02862302a968c12a5a302a050c0a8da0a1a8a9602a3a300a8f4c02a34380a64012e943980a63104698824aa631052988454a620952988054a5c0952958213a5c184a95ce20a57088695c230a5608ca917400a56184a958212a5601ca958252a570846951041a54019e951049a544166956202a54889a95220aa54083a95021aa54092a95020aa537902949241a52092694824aa52019e94a027a4e82169380e2a4e42c293b0e0a4e841693832187601663de60230fa01a924819a49300a924822a493006924031)) else (if i < 1664 then (0xb140296c50085b140236c5009bb15009ec54007b15003ec5401bb078702c0e184b0fe002c3d820b0f2086c228a0b0a8682c3c023b0b8582c200b8b0b8482c280b1b0a0486c28129b09a182c27800b09a082c208a8b0802a2c21821b082086c20829b0802a6c08185b02006ebd01c1af4806abd00c9af50236bd4185af46606bd3980a4e41ca939232a55882a8ca0a4ae90922b9e308ae68322b8c01bae3182ab8c10dae30416b880c3ae2cc0293a0e4ac19402b04508aba8702a521c0abb820ea5a308a3d0322a76e00a9da802a6e300) else (0xb69999ada0003b68002eda001bb686666da000fb68001eda002fb68009eda0067b676602d9c0e4b670292d9c084b660216d9808db670612d98185b66009ed98007b66006ed94068b6500e2d94028b6400aad9000bb64001ed8c00cb62000ed840f0b6101c2d84030b6001cad80071b6000c6d80033b60006ed8000fb3f2612cf011db3c2436c20861b0a0586c200e8b0f00aeccc940b20a482c53980b14029ac50086b14021ec50185))))))
def data17 (i : ℕ) := link data16 16 27 i (if i < 256 then (if i < 128 then (if i < 64 then (0x243098045d02a08b88580eac20c217c09042a24608540a40ff86442130a80426e0007d105410490a0207007040c00e87cc8a00f3caa000309803af02086f80528df12121a81406329c8003dec000801070180014c2e410d05c11108ac220312e044625c18843ba8a006f02430de0c821bc188437812086f03410da15601b6088436813086d02210da044a1b408c434412086608c10cc05421980294322a8005b300d0b6600e12010a822a02883780b006e18820da06c01b48a4005a803044900a08417000cd6000190c7002d440c035160003d8040074182) else (0x30ac42461a328036811a9850c0930a19026154048c206821840d803081a026103400c2068418440523091a006102c90c2011a183a9002fe1a405fd0814bf8c2417f90482f924a01150944be4109067c2212f5900a5238500bcc828179a9002f1004a5e04814bbc12096861402cc082a59880c8b2805316412122c5010c5618500a564a000738212b5584001e9220ab0c2415612482ac044a556c040a6805894f04c829e415053c02b0a7489014e00a329c007453802c84a0c311498c082926810082c600038c0983704ca25605244cc18249a400b92280c8)) else (if i < 192 then (0x46704825642428ad0384091a84206e980a87039010f00561598c8400b48068400a31078340a0f02c141e014a83aa101074428208a8403eb044241402c901c410a02881240310a08065400ffc1141fd62403fa040e7f6001cfec0128b911143f801627ee8500b74e201f982483e6046279d2084f4c4109dc0485384104a7488218e9001d1d284a03a201527464280e643009c10245382044a6fe1220dfc0431bb884132c60905e80a14d746801ac8d0000e86846ae0c10c9c01b18c80360c9281866ec100ccc82808ab5002fe124a65e8840c640390f98053) else (0x63b0508c5a2014a7c06914f90c2373908453642a003c2260aa00b3154914225c8a85854214307802a60f006401ca0c5824018b03930004160065ca0c90ad56802f220a85db0a04b970121728d802d6080d572520825d190560b0822bfa3005551208a76819022c286007183206d4320a38403482425082098032c5011c65bc100afe12119782854d5124090840c921ca04243890148004a49002a2120014623e022547c30508f849211f0c2405b300b04171000dd3104cbd82803701ca477220842aa4211b0a80a368121468044a8d009851a4120a341241))) else (if i < 384 then (if i < 320 then (0x77b00a40362301de8f003bc9300774464061a30a180d9803ba104a2b35a008ee2415db49803b14c0475e0524ebe3401d78e8031c830505b4d0056a021d21601906480b26b3a2080341631cee01835a8b0057bc600e4a8a01c8548038980527103500d01580044f081381104a2995210e00a181bf914237f20a46fc1812df88149bf110937e821228f24a051b80c0330151b45164200f20981bc18c5b8c38036e26806dda0040dc3815790580a831868684a6005261820ba8914338630041d32806c3340198420a330801c6606210cac08354742602360258) else (0x20f8c811e1440a39e62047350828de22431b802a6370058c6c021a8d9a2010d0c410a4430444c80328991028744428e1e9140c3d88a087912810e200c45c8865430840a86100650c200547bec8042045028410a0507e0c060f501c41de0141f33220fca2121fac4243f888507f090a0fc50095f88015bf000ca3990912fa68409f4c0189d102337cd1410f798411f1200abe093007b80458f7048a08363203d700b87ae01523ee02c87bfc00184025601b03040881b41e5101c3ca30287940c9001e0039080306bc50905293180af0c02c40c802d36fa700)) else (if i < 448 then (0x8d99880cad868192844e478cc408d598811db31014e8d840d40a0b0da14621bc12c4038419d7681223a200775bc1886b78302d6f06410440f215b61212aec0455558121ab2050b55e0506aa018355403422cd42446103416a94012d52802c06e9c025580ad2a1c0a254381241b200ab4cc48c28d098243f1085388014a710428624134044b11058502e010889c01f0158016508b1a1245092400a501ce1a04d208949a1c02931624814724380941123635194119a0a04bf8e302f2a30040b8c8042319018cc28549e830292fa02274402cdeb805d480d400) else (0x1acd999b598033eb3001bd66000facc000f59800feb3000fd59cc81aae19235501176aa060ed180353a2c26c3458898e8b01b1d16027395c0c872b01a0e520170c8918059080a2b1f85054990067c27404f8180a33028052cfd081bbf20651651029241040dde18c04bb4982155402c6e80520cf0d808b7005c91cb310177c28c5b5f100))))
def data18 (i : ℕ) := (0x7fc0200ff803fe00ff803fe00ff803fe00ff803fe00ff7fc01ff007fc01ff007fc01ff007fc01ff00409e2018718428909120a90434400aa803518f00194205a10214828a4064406a20153018621414428308a4c119c221b04460403c2f00241a050918415110a2215204a81824510622ca200e220384432440 >>> (324*i)) &&& ((1 <<< 324)-1)

def target18 : List ℕ := [0xc229c119110c223403fc003412254a2900d080,0x102780187c2148488a90d11556a2002080105a8,0x1ff0000ff01fe07f83fc3fc7f9feffff0000000]
theorem target18_mem : ∀ k : Fin 3, target18.getD k.val 0 ∈ target18 := by
  decide +kernel

/- Conversion from 18-bit adjacency rows to the problem's triangular encoding. -/
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem table18_bits : ∀ (k : Fin 3) (i j : Fin 18),
    (data18 k.val).testBit (i.val*18+j.val) = true ↔
      i.val ≠ j.val ∧ (target18.getD k.val 0).testBit
        (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val) = true := by
  decide +kernel

theorem finish (h : Covers 18 3 data18) :
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ P : SimpleGraph (Fin 18), Maximal (fun D : SimpleGraph (Fin 18) => D.CliqueFree 3) P →
  (¬∃ f : Fin 10 ↪ Fin 18, ∀ i j, i<j → (72057645653176374 : ℕ).testBit (i.val*10+j.val)=false → ¬P.Adj (f i) (f j)) →
  ∃ q∈([0xc229c119110c223403fc003412254a2900d080,0x102780187c2148488a90d11556a2002080105a8,0x1ff0000ff01fe07f83fc3fc7f9feffff0000000] : List ℕ), ∃ e : Fin 18 ≃ Fin 18, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true := by
  intro c P hmax hsafe
  obtain ⟨k, hk, e, he⟩ := h P ⟨hmax, hsafe⟩
  refine ⟨target18.getD k 0, target18_mem ⟨k,hk⟩, e.symm, ?_⟩
  intro i j
  have ha := he (e.symm i) (e.symm j)
  rw [e.apply_symm_apply, e.apply_symm_apply] at ha
  exact ha.trans (table18_bits ⟨k,hk⟩ (e.symm i) (e.symm j))


set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r1x0 : RangeOK 1 data1 1 data2 0 1 :=
  rows [0x80] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r2x0 : RangeOK 2 data2 1 data3 0 1 :=
  rows [0xc81] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r3x0 : RangeOK 3 data3 2 data4 0 1 :=
  rows [0x580] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r4x0 : RangeOK 4 data4 3 data5 0 2 :=
  rows [0x80,0xa4f282] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r5x0 : RangeOK 5 data5 4 data6 0 3 :=
  rows [0x80,0xb3982,0x3ad09464883] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r6x0 : RangeOK 6 data6 6 data7 0 4 :=
  rows [0x80,0xe7381,0xdc3f09db2284,0x2877b25383] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r7x0 : RangeOK 7 data7 10 data8 0 6 :=
  rows [0x80,0x520b81,0xcc76d81,0x63b494032ddb085,0x1d26c60c82,0x22f457233a729b20c85] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r8x0 : RangeOK 8 data8 16 data9 0 10 :=
  rows [0x80,0x2550381,0x4f4e280,0x3c64fcead8c6b0a286,0x580,0x1e683f98783,0x56ca36f4d1a90dc683,0x26d0e6afcead4a2c6b086,0x475c5fc39ead4c683,0xf725cf3706dfc7d0386] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r9x0 : RangeOK 9 data9 31 data10 0 16 :=
  rows [0x80,0x18fba381,0x32a581,0x40d9b9e5f80,0x4977493d1b1c08afa2887,0x580,0x15ee6239121b4a1a3c982,0x529046015837c17d82,0x8907bd01b48d232dc83,0x1c0cf80949932871a556a433b0f884,0x152a99b7e41dde74043551887,0x52915f523529ebe0e7084,0x1480,0x154a5c7e10883,0x6722da3b7343ed84,0x88350c231056815a0042c4887] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r10x0 : RangeOK 10 data10 60 data11 0 31 :=
  rows [0x100,0x6c8b8381,0x25980,0x65578a7cb680,0x75295e2a911d0a09b3153288,0x580,0x3bd206e67e566582,0x1c3df5f9cfc0bde228b7582,0x29c8fe53dc116c2ec6b56cde4ff59b83,0xb79bfec84aaaac582,0x53a22eea522ac44bfa6f581,0x31b87efc782,0x2058a68c3507ad9343296a8315caadbd81,0x123786334e4def70df67761b081085,0x3071b5ec24397f731085,0x90580179dbddbd6a936e84,0x15a19bf92867f43abd517852a9464074677e85,0x114b9dfdbba35acd00ffa0591e488,0xc1d525c0bde6a18cef3861e85,0x1d80,0x1e80,0x1f80,0xf63a68e2cac8b83,0x2c3c0f001a72383,0x2eb9613dc9a9b5fc8894460782,0x4fed54d70e060fa6a84dae358c737d8fbd285,0xda847a554c989bc8248ca3688d085,0xd1cd514b808868fe3000805217c5f288,0x2fdf40731b95cb0400bb85,0x1e6a66f8cf602d085,0x113c6f29757ba8a3bdf3b5f7a6d8d0388] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r11x0 : RangeOK 11 data11 138 data12 0 48 :=
  rows [0x398640381,0x29aaab80581,0xf38800,0x6548800,0xc8a35af3f709f81885,0x198600,0xa947771427efe3f0ab68809d693b20a83,0xbc0a46f234c4b6d9b27f3eff583,0x6cec58a1ca490c4bdb81e046f8d846b1c483,0x3b61989c98c40fd33d66eb1e6634cf6cc10675d84,0x294fc8fb0729d7215192272781,0x1278fa9c02e3b46b11bba0bb80,0x15ab027cfb82,0x5282580627eafff329e41b6781,0x9c4262306380be71dd4b81,0x20a6efeb68d4170371fd69e4f44f4f7780,0x135080650c7cf9b182,0x1bdb5f752fae5a0f25a6781,0x4697ff98450a25a4f182b81,0xb2aedfe0364310cb3eadc2466efc6288fd830b81,0x445dcaa3b349f542aa77c84,0x1fa76da3c9135c779a4ae8e69cc92e0624486,0x1ec43cd05b7cbb2ddc2bee03924d6d86,0x1cd71d781,0xa32e122f914806fb6058b2a1fc468552886,0x27552e87c05420aaa98bffe23a11ddbb46b22a297f0886,0x1d30b427e95cc24f2d4cc1c110c0f7489,0x4abc3bafd4742360122f77f4906086,0x2980,0x171800,0x319f00,0x2a80,0x1e4f19889fe56d80,0xa0dea507a2d0697ce4d627ac82,0x91e0e4b79f5280f2cd2af81,0x24a396082d091181,0x293a0c770373493782,0x3e7bf25fc982,0x1bb7d7f6b5d3fac59eb96588b8dae6a7483,0x26b81d6db1a09e480e35982,0x1ce35852e8962d008bd69424184,0x186dd7b723aec66201bc0d4838d6ab25dd699dc125b539e9da4c3a965384,0x5ee5dbf68e4b189a1e69b9a7573e9a086,0x21355b7a8659ccc450fa01f3a74486,0xaa943864d6acca1c3d4319bd826d1e3d0822235083,0x122acb5b4eb68102e02a341a83fb26227163ac7ceec0bbd1083,0x2426c2f3f13eb93bc689526287a72035730082b083,0x5a65979bfcb4958a1952e410fe1690158186] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r11x48 : RangeOK 11 data11 138 data12 48 60 :=
  rows [0x65762269696c070640f48fc4995820f435251386,0x4fd6ae74f023c53c3392b7a5df523683a486,0x86539f0ab31f454f7d1fda9e5c53a2daf3089,0x3f75e8784ee664ec0ea4c8a186,0x2c2036f0cede4e496486,0x307e8e6249bb42782d4184,0xfee8f2c081b24058d9f5bbe769882852429c9e92086,0x7780,0x15bc445de5a871bf46368cad84,0xdba566ff24b778384,0x22f34c37f8537607802b7f3302fd9821086,0x28f54ec939fc22b94a10c9817b27ead6cc19833089] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r12x0 : RangeOK 12 data12 310 data13 0 48 :=
  rows [0xda1b9976e65d4777e583,0x511a15ee20f15b6507a84,0x8f5e0e23f57756f84,0x1daa804e701074175e507a84,0x116fda8fb7ad9689f5e98a56650583,0x2e43caf62cd1ea82,0x30953969b2e9c48a61f83,0x125b2ab181,0x10918e856e9181,0x1ddd73a4d600,0x1ad88f84500,0x23bd48acfbb29d6a7b80,0x3a24957b6fc27918381,0x673b4968c33981,0x15a9327981,0x9845e3c20529ffa4ed81,0x66548f25c1e22a806996200,0x7b7524cc6147857e3c39d81,0xbce5fc9ff181,0x65e169655f44c97fff5966a7dd4fee80,0x9a996a9a00,0xbc3b94c956f82,0x315c505c1fd7bb581,0x3c62c6dc900,0x3f2166550df41d81,0xe36d516e68ee918181,0x1a2e1144d83c981,0x9ff12c3f8fc32a3a85,0x9f1e55c58fc32ebc85,0x337798b6e01695782f7e2ee0a8a53179b070d87,0xdde3284c182,0x4beeb2fc5e497ed5f4babd047c2876c2700f408586,0x62b17d181,0x557aa37534c495a1d42336357a6e196decf7ca83,0x20d18d828f81,0x90d5b8179c3e10a084,0x4adabf40781ab2a3c85,0x30f61fd6d53b54ebc85,0x4ec2596b3834fed998886,0x128e4c3cafaf115482,0xb75400,0xa69ec00,0x511400,0x88f19bfb581,0x1c91741b12a0b0180,0x61372706b5280,0xc67c89f9c1c6b4d497f980,0x213b86b981] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r12x48 : RangeOK 12 data12 310 data13 48 96 :=
  rows [0x3d62dbd64e2897474382,0x2cc7eda1e06c7b75f11b449d70784,0x1c22d7c3b59d8ef81,0x16be8f6c200,0xe07415a5b181,0x23d47015024a85a8736dddb522d6c8406319018485630b4758db3a600383,0x5b21843b5fdc4e33e9c8d8191a82721189df75c28834dfa527ff34504982,0x40abbd36e7d4fdd952f178a957a714f15384,0x51a5cabe00,0x24b261cefa100,0x47fca134d485a8a6a19082,0x549d2c1469f409f9d9982,0xe55ce5ffdbe2b9982,0x2ed62ddd590f7b82,0x5ca0d6e03851b5e45084,0x3c5b1fd620981,0x12c7bd480,0xb052191f9d402f66a5d99b2a83cf984,0x734fa893cdc319ee13a226273f0dd6b83,0xeb999575a0736c4801f6a6b5f0d2507c9475c5983,0x2c56c7ce29b6cd4449146851b0e505652aca06290a719dfb77986c24a566654a71f94ada0915396df678fe79f85502862eadce34ff8dd5f407982,0x15bcdeb81a0c36fe7e4a29a507e0d0699078181,0xd5c66872f87e39c299727a304f6a9c127b55bb41fff1f36062c1f44b5b3c6122f8864714c685,0x1c1c14ea38b1e65068c3e970fe095a1ae518787c75cf0108682,0xc46c8d71bd1b06a61d53dcc4249dbb412ee673a328fe8f08186161b267c4699181d84,0xd011009c2ceac2bfbd7a4fad07c73b292d0a9e51b52437acd5fd0b8a3198c581,0x32794139a7934a0846f7b1654b8b7c5ce346a60c5977da071b4dd684863bccd78dbf026d84,0x9d340ce1fefd1d6b0cd33630ac504c80e42b53b10c2e2269e23a7417687ad91e5723ced9013f768d99d2ed801ab779c1c2d792f4a84,0x17230a41686a86d43762b8f705b7cc0aeba46c3b46c0ca82,0x5c0b52ba2edbd430bcea3eb436e4cc683,0x15c3d2936528aeb51f62e53729c5b9b689f2a8b980e80a55affee487d0ed8e1ba10fa67b8fb9a5f06ae6d498e77f88f816afcf5a1a999c84,0x28f27bbe3ea54ebc85,0x4320e10387876ad665dc01406887,0x771b81f86695f0dc756aa1fcba10f5ba84,0x39b791d5e82609ad06781,0x2432ef1fe033d41dd4f63480ebd83,0x6e7e8dea48d0f1019f87444cf931f95084,0xb31d6d1c456f228277050d22bc6293a82,0xc0395bebd9a3e5c431c2f83,0x2a63b4c79265b8992e3fde8b00bba83,0x4fa5cec2001b32f1c8aba44981,0xdc74eaebdc7282792ebda9fa97fa7ed843e71bdf46782e77cc2a073ed84022899e0bf7a881,0x8f0c5e9ff981,0x2b5d3cb6706af1d9981,0x758cf61eee71095a333aff8193a82,0x28c8018c3e5df234fc297c517393a82,0x1fbede0d4785dd410ca1181,0x36b8250acbbd5229333b5e5caaeebf62c13bb1c88e90f186df317bd9ffb9d0bb6278467385] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r12x96 : RangeOK 12 data12 310 data13 96 138 :=
  rows [0x13b2445213715444c3fc2084e791686d1b994183,0x8783c4e2d385e05e9167da17b2cba99f97fd7be6608d29b33a84,0x7ea7017cc45daa1ea3fe8ebb57b3363675758418991dc9319ba641c87,0x37cbf0b5478d2c2f2bf5eeebbab2c608e524c7027d3654dc908387,0xa618c3ca59f6a8b0b570222fdda37916660f0b5a1542d6226e45f23789cb079f85,0x9de5da4d7a079b38566b15b2403ed8f9b4538ff2fb138d4f9e2d798b046e83,0x895bbd10f6f6c4af02e8ee81e3d7172c384,0x2c2c012753b734aa9d4b06a50f93596a7c5d9585606cf9f39081e2aa8598ea99e1ec28e41c87,0xc9ab4040c205b2da0e6c4f1b5c01406887,0x137f9834bcd8e3f7f037d8082898ffecc546f05617e8f5ba84,0x14971f77a31aeaf8acda46f3815d54b5010d93a84,0x1b792d614bacbb180a21dcf6fe601b934f7b0e49bced5ee9092f2496e80bba84,0x1562a38bb758348e05fbdc0d8896137b5a62641c87,0x7107c57075a18664a2ab347295a07c8f536140528a,0x767e6cc5cf410f020e952710184787,0x4f4afc9cbbb7b5afa441c87,0x2e9948d4901a1337cbd1ea44f85,0x2ebd2a0b635b7e3d5d2aa68f450481e29b9d6b1b5afa43d287,0xea80,0xe2d17f07c552abb766fafd6ab09f85,0x46a0745233661c09567d983,0x4027f9fce1f82,0xb0b7d3893cc04d69475d327e286ed287,0x488000,0x2bd7a3c9f49f9d1e21696ec861922e82,0xd47fc69757fc97e6728e380,0xa20bfdaee732dfe8139037df64e35d1db3228f5ba83,0x557cc627f97eae4416d22d3779780,0xfe80,0x2f82745c00e50ffc371f84,0x7ed761e807038cd897bf573efe286ed287,0x4e8e209e3dbab9339c9e1347b831384,0x1b4c58470a29a72b03fc21bab2c621984f60484,0x4947a18b4511ff7cd600ae0b186e0a1cddd18c5fe8a64df836827fa8484,0x19a8cb42ca7ed6d32a73b9a8845f1901099136520748ed16e1a3daa0685,0x1ef2101daa60b84fa3a6a090c421d894535f82ef6ca66bcc52b84978cb10baaba87,0x292f918c2642bf69c7c887b71de6d411a542f0e154787,0xac0441615acd6aeb77918a7f7f8b870f58687,0x9ddf3aabbf24460afb7b786b82618b96286ee88a,0x65f993229f06466c91f948f60373bde98f93279b5612d95087,0x68dc2917a779b58b8f58687,0x3ad40f22be1b122c398d90d5cc9d9c3bd3334038a] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r13x0 : RangeOK 13 data13 728 data14 0 48 :=
  rows [0x6fe59cd65257a0e584,0x2d1900,0xd1f2022125d9c9f5edf81,0x10323700,0x106cbc00,0x49f3d00,0x1071be842dbb81,0x26cd17d381,0x5120f638981,0xea586666981,0x472e6a825572f39ea8a2d121e486,0x3799c9381fdbf83,0x2e6d407981,0x98f3c3ec3a9e148b921c83,0x221a073b81,0x7db9709dfbcb282,0x2c7c429469ea6d6ac84eca253f0144284,0xf12028ac60a1ae086fd8e65acbb745ad3888,0x9cbc5fd2b9182,0x55162af348c28b893e0a4506f284,0x44b6ee6d2c570e7480,0x30f0da480,0x316e84b11c5316872ab83,0x12580c0f9fcd21b660b0dd26ea6018892d4d344969f0c5d54b84,0x29d6afa17ee798342e6a8f9ce67dd49b08250994184,0x616b0e6e6cbe820816e162840f5a134fedf88ce2f934c07148b1a02085242a82284,0x1daccd55581,0x34f900,0x12503774300,0x915f282d700,0xbfc400,0xa87b8fc0f581,0x857b92280,0x2b13e29a86e077104e9421f782,0x3a804ebd74898d96036847694c7a7c8184,0x317f0e5ad128e68c6d7da4656a08e2750ff82,0x97c4e8ec61d181,0x82695f181,0x50d382c950460e10a4ece0b808dfc97b09a87f3b34742660c24d83,0x4e43da6155c6ef0c09b643d6a64f84,0x7158846a2ec3778cbbd71d8b53d4ec6c9ee22543715469d0a1be54866f07c1389dfa69807edd253d2f49a5082,0x58600a364c12980fa80,0x3f61dd6f4656ec6b188ea3add3453d0e36f35e8c4720d603d8b35afae4ec70069bf5c83,0xd417dcd730e4ae7e8b9eb6e116517dfb8bbb2a762a44ca1b1483,0x1361f396840a5fe61e2679ad6e081d66985743a47684184a5460c72b8e92a13f937c7dc768916b982,0x1143ce1e4c29e29d542e01492c1c615792113bb9e129aec02f03a42e9ead4978372112341182,0xd69bd5b614a8a1d9b560948a11a6dea16803b092aac4c71722d6ff62abfb2ba6257b2758b130812417ef85374c2c9c4cfbaa526fceebfac3e72d6cd82,0x4e39aabd25ba5b6674037a5ca428b5d0cfe5b5876c0862ac33732c91edcfbb34f82] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r13x48 : RangeOK 13 data13 728 data14 48 96 :=
  rows [0x496f32d75b38e5f70c7402780d981,0xb13dac003f0dde0cf2bae936b8b9d15a9dca2fbcb60ef22e1a86f93d1e4c5ebb1bdbc23456770adb7443436643a99002ac5b7cc4d63f9142a32fb4e4bda95ead8a3b26a4b44f308f7959e712b1e110af74d9595fc1c58d4fdcb120a5a179a221281,0x6822979b404bb249130ac77552e84eea16573eb9181,0x5a1c2c0fb39c94b4b8b6a8abd102caa0453d3e6c6dedf0bab142a33ed4379f5a50cb5485afb36271605fc3892d3b276a382,0xb64026f1ef8528015101e0ed601c78710d2f7948922c859345b1d25d2c7e218b16f3f13d076850556fb5429287a601e2e462e5ebac7b0a1d9d81,0x1cea19e19222ac792086a0983f08774cb8cbc011cccab96face3225d3d2d4b7eea7fd7a0f073358e83e23f82,0x78502c054e97ba161c29137e40506f51177b19060bc74d361877e5aa6acd8464b1183,0x4f6c089a4928ff962b42ce9d2949001cc9b6f9f54c0f276c80838537aa9a88b7ddb78bb25763c1b0f4f3ce2b6f2c553cedacda654f83,0x15c8bee4d7a5478b96cf2ff182,0xf63a9d781,0x1489c16681,0xa7dda5fe000,0x8288e88b81,0x1bb32989e893a2c9aac50117a25f27fdd48dd3153f772c83,0x18773de94f52ca161194cab377f0a4df5f0d30cf36bc700e636979d9373078c449183,0x131f51bc7efa12ef6c33aa4b644cc7f288d068c178d4321ddc6ca90ad4e8e1a9190361e7469cbdddadb9663fcef2962aaf0808382,0x1abb87a53c8f30379d83,0x27a3e39bbb1586fe9efe7c378d327a1f97b98d46ea16f3a20008ed2392dee99e967646273bc316c90bab9a4f733047a6a2571f32781,0x161156fdfdb40eb9517733e90fef23ad2925a6b164060ea4aa76de0e0f768d11c084f4d63517d2182,0x15613b1c4e277cf77b8fc00e31583b4f08aed009b01f00d9130a0c95ce10da11f076cca64fbe1a8ea8eaae1247a256f5b7ee88a93597ef0c09396fb00ef6c75473eb039a74bed1bd9a3a15626e935eb2c5b444b1a90f1168eddf068309f4a69c580,0x4de55681c0d6ebb941fada0b9bf9a733b4ba931bad6d8900cecce07755da21a9fb8dfab9b7d388873f19c465732e2c05856dba55862ed6a9b0fe18baf8336e03d7acad8c81,0x8a19db1a6b8c7b63cd2813bbbe2f0250d290fba46f55813f87f543d2558db461ecc59383,0x1f628006dc04bd766665a5fb1cf9dcd75dfe32a3300b0363ba16df34e5c14940bf46ff45eb747f8f196883,0x29da3e98b2c229fcd50c8fa1e7131c5e5f3fb29dccf2475593196dc1584,0xd841e451fd4f574e59be52f91303acd0b298eea688eac221054c3edbc6e30b88fafc5dc04f8916a3559f9e935bdb382,0xd5c2e8078bdf57ea9142c57d35f919583,0x166d317a5f63f2392f78d596e8d04bcf6f8798df4acf9bf007c395281bdd75332279bebbcca7e3ba8dedcb8b82,0x670d1a42812906e9cdf02eba99cd911a66639f90a70820bf56fd2616c81106d61457b09bd5ab28e0f575ce603650a6ae2aa203c7d2138d2845ebd82,0x23f90d488da359dbbad36ee5a66cf6881,0x1c4aefbb784a4e9956182a6da2e79525803d95e3ecb2e566b484d9939681,0x4505bebc3ab2aab51aba1ab3bd3bc92755451536836479c3382a81,0x3f77d65330ba667aa3679dd125ccd10e05ecaa0f694bc10f7a3a131b3295b017645a56e2e9dc0637e13730021bbc32d9e97fabb9a6fd8b324b71a4cc1cdb83,0x1cc735f30a1630e9141ae74c33e1e340fc482f05ae881,0x3184d5475a7eb03f5eda1130ae01a76926a20e261b75fcad5dda67124a668d4dc14e00eaac80,0xf2f2fff80,0x14603fb732609869027dfb8d02a7e5e743cebce3c7f1c40910201c0c4ee5e04cca27b81ba5c0f0f96815cdd68e03ab8995f8b9be7fd664ba43c0af39ef457cc3ed1181,0x13535c7fd00e6b0b14f845846637d160e30f6e4760f0dbc586058037a07c46caed4b6f10ab124f34f714ed5f7a534a82064b8caf0f921a644e6f90c42ceae75f4e8dd73c787d5c377a62f577bfc8b29f6c0f86158128ccdfed178313760b6641f4f3d47763f63926f67afcb00,0xa77c2c2772369fd410901899584286ebd835ddc6dae1c213089bd510f51c5c7964122209e029dafdf4a09fed39d6427a0e5cf4179cce63efc9ecb61081eda34b3585b163d03cd2bae0838b772b36c71081,0x5747b77a60119d592a140030a9e53db76e57d69bc86,0xd6121bed2cdafc4fb71c11094943df04882056083,0x1dfb5148cd808186a03798c7e755182ad49da293f08abcb4782,0x1c9870c24378b055b8d72bf9cef8b2557691311c735e64dca04acca82,0x2d889e6702c5583e9d8f07a86b47efa9ac19d5f02d32e99159c0a7d7bf8ffb0a198089085,0x15cd700,0x86c4c1bb1413970c973e24be156f7f233523d365f7861f518f60dece21deb99afdbf66a0a9a683,0x2c7b053f9505191e42c646ef1b53b7059e903f6be635a6eb5050f135405a299381,0x65506d6488321ff4877754bd2a410a1ade8e7750cf37890f0596b8f7e71590445768327388672ff860732a1e2ae961f0b266dce3009584b7dd90700959f90868481e083,0x46d1cd29e9d5d292bba4ad7b187a3fafa7047b042625d056cd328e4768a820b414d8a34bdc1411d9329da4f3188394ef62597495ac7cf1a48758969582] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r13x96 : RangeOK 13 data13 728 data14 96 144 :=
  rows [0x161e39a311bd8ca3572f4ae48f9477c1c42baec02e0e4fb870134cbe950745f43f4b9c5274e1a0fc56b987ccd5514d471c111a4b2383,0x91e0ef165f30200da990a183ca328883,0x414c935446b13d4f89ff5e81287847c30c5e89bf80c8f9ac5eafaefa6f3f0657bf9cc75eda310062c3c158fbd3cc9bec8f3384,0x29cf73638cb2ab573aeda57bbc0b9230b6d0f4517a6b0cb6ecb88bf596535c5324b72c84,0x8b4f15634964a781,0x44b84389cfdf3486fe381,0xe40ae0a01f451a6d17136d5ba8330a2ce774b20bb94e65cdc9e585789a42d4412a58c424dc1299bc54e19d3eef544d574a345dcc6583,0x15475a72b00b5b4a0fb657e38be072025f9f0cb0fdc7bdf94cef37f8bcbd02bd4eed38db3efd6a38f318dbcfbb6fccbc94a4a52daddedbbf710de182,0x1c72eb8cd10ebf51b4e1a728be9e811b50c9592bb6e506c7212d01715771a924061bef0b664f24819be367429bc5114fbad2ba13a309482ad2fedd746d185a16487a5b1d688f4f89afa7a61bc4a1bcfe1eaec6a98170020a81,0x79070c0e3213a4f8614876502a312327a47f1e53df23ad86debbdc611d93c090913c7f8661f72fca391a79e3075f4043821afe5406e79394fb3d718d81,0x1a7c722e9565d20a0f505f307539cf5b0face8d073dd7983,0x18acb7eb727bfb3bdd291abd4edf925d4befba246ccc03b7c2a43180ffa1cbf2440166e5f46a355978481,0x8ee7ee402374a8db8348f829ca116a42a8c6530717aa61771d88d720fd3c47257a7ce5a423defcfd6a1abf8098a85,0x59b15b51f50a9bd394c9baaee7a15087ff885bd483b7164a1a83,0x358c05795f78897a55389d21157c237e9746aa283,0x559d35cc8c50f5bd152cee6289d7e148fe7a27f4b983b7bd2f3d9d6285,0xd7344671810b617ff8723ee0ca2990aa02f95061fc62b02e33b38082,0x1efe2d3dbe2db1fe84d75f8370820a7baa3958309ced30ef4de41d60b033bbeceb0b580a84,0x180f269cbff165770c87fc516e05b88a912c6544f0d7ca4204250ba784,0x52a72f2a84f9b3f4c938ecdbb9d3fbc0688238b47616f304ca85,0x2b0b70963326aafbb95165222897c6a83,0x636d9e5fde6583a3bb3ef9c29a41d90a83,0x8026c31c998d2ce92e9e40d901ab912db08a84,0x32990200a583ca348a4517be9a369a7ff3c99f534fe4b9e0b5fff39e610ce2a8b6179f69608f6ea54c0d081,0x173cf00,0x256c300,0x18f92277cf00,0x56ccb5b2ca4187dffb4fa8acbe65b0ae462b083,0x5fe61e942a1cb866f5644a5d883,0x36bc5d570d3a7a3b857abad167f7eb7332cbfbf8859b3323f42bb68f09c785,0x8477f1ca51dcab8b6f81a5c8883,0x2df9f736d4a87192b2e777a6973be81eaab5b3ce5d8fea2283,0x33ad0b50570da27eb387b7075e8bb8f7a55b12084,0x4b6b2ea21db3f2c6c6ef561a84,0x1a5e9b856fff4ab29d7b1f23858175bf0208d2a6eb9bd2ffe20382642e81,0xfb2bd872cdf6e1b085,0x991b469b98609f3083,0xc625a889f60edaf083,0x3313c8a3500,0xf66708f800,0x1a5289981,0x2552c82f80,0x1f63900,0x1e03444300,0x21c3acdf00,0x207f500,0x226274ea600,0x7f3cab181] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r13x144 : RangeOK 13 data13 728 data14 144 192 :=
  rows [0x9881eb09026b5d80,0x264eab19b00,0x31bc7d576756262181,0x1f69d2781,0x8d8b97e69df0ce3bf7b0f4eefa0d48779bcfdb1cc98e0ad81bf9389be64270b37e247d3642782,0x1bd8f264700,0xbe18fcc6b0895c3882,0x52e4a9b03cbe4082,0xdf0d00,0xcbf6cdd98f3581,0x2893e341369ff81,0x153cdcc5caca86b1c7a32d786e02c7197dd55e3148387ee27ccdd4c37ab83,0x2f57544a84aca513fdf09e1f382,0xc08cbb5ed491b35cd4e68c64c7d9083,0x4a05d66943cb5db69938cf82623161efb41949d99fa2681e8369f33dd1076c60806de4faef6fcd3c85,0x16c73e60b276b002c971c2d60a97160b487e19e688e047ccb7382,0xa0f264ec1ca9a1f10dce916f8df41df840964c846d3390ff7f55e6cfd886d85f2900e503ea2085,0x9598cdd8e3e58ab83,0x1509b5ad8a3282c0690a93eb13e84dbf181,0x2162aa6b43ce81,0x19d8ecda96b2038b82,0x247f8bc506f14267c83,0x39eab1756f6f181,0xe47d69657bcddcf97f45ace082,0x7ea3a591f43e53e7184,0x87ef6049d76c31d49f5e8f0f3f97084,0x1e860fcb76eed4c6083,0x6bdcb7fc41fb8c20309e807e9083,0x8ad6f3eaa0eac6f3d63a5b0086,0xef989d7cc40072f97d9d43367f3e2ef38f4101a3b4c56cf1187e0a384fa3a388,0x1607f4ddabb60a3550e77e096d9753a9dcb8ce5e3522aa0c6dbc42d22c4feae4ad11fff5b5eb7fce38f52117c3dcdb0aa30da15b2b0f3672a4515fc998085,0x2c71aa5b181,0x17ecbcc9bdc964608448b7962cd898f53b00e6f7ec79fa45c9084,0xc576afdd1b3f1db5933792d6adfcca6c42951a3a3884,0x5686bd2b372f8096dc5fd5d011d62f488edd349bd9e97d90cc139f02e7778981f2f853dba42bd3076cd9652e68a2385,0x1b81f1640ec7e9a887bee527775bf70edee8188b80844127d6e82ea580eb14915a14c347e192d188,0x7843030b5f4d83c4be5729a0739bac584,0x437fd0ee46c940b76186363af5dba01e385,0x12a1af5f50c6bf199325f02053b5d90a79616ba86081d4782c982,0x3272ccd2b01d8b87b3174a20d1eddbe48887f0a278c62ce434b5f7b409bd17a624b13ad39ba5dcb87569af7d2a4d674afd995798c84,0x1473a30d69670ebd2a5e74bf4486b6ecb9827c0a97724e9e1cdba15cff3b8b1ae1c169defef8d414dbcbf74f0bbbf6eff196fc475bcb988e05f4b9e55ce27860c740e0256c19c0dd3f70783,0x51319f93a7c72b87f43d4e89aaf71dc451b48647218dff5e1929a8ce0655c5af792c14877f80d49cd2167474d820f6650d69e085,0x248581b48f9711cb63502e320cdd7a7ed387e4083,0x88b7360543e767478016fc22dfe94628fdf72cd87ce87f57f2390787f036a4f9a45dad1a644ab5579721c4761ffcd95fcdcc810b3cfffee383,0x788ba2e0519a9881a3ab93029448d91056327b77b83883,0x311fac7ff395d5a082,0x3552a4378bcfeebf5a7592883,0x34f80550d58a7882] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r13x192 : RangeOK 13 data13 728 data14 192 240 :=
  rows [0x41c1427da55e46ca39aef73f90686181,0x2692338de5921a083b1cf893c7ae78c1a7973a5b6a983ca444c72045c4940f73d617087354d4fa65cc482104db1784b0c4bc03e8e9ca9475413dfbf3a60ff1df50f2ecf252e78a83,0x3a57a4127572494db117c4bede7c7afeb462c1e498c824d2c0f122340ca600d406017c9d85aa61628638b51669b3ece93c85,0xf0ff1c6b45f9f6dc51ea7e0cca0674929c0ae9fcc7b41f99364100efbb461080d98a5d2e1b733a43a7e6ad4419b8cafa1c28f6215ff45cb1a1019b950aba0a884,0x6630f4b44b8e8cd3e33d7b083,0x4384f9cd4911e3a0580,0xa6b0d7c71ebe67c8307a8eabcff308460f0592262fc382,0x65df66a7cd999c94eb762f7ce8d668b1a76f5020d9c7b1ab559439084,0x70c46c085bb9ef5b7c9fb42e13139084,0x19f497c69d6625e1f45912f7071caa46ca93d9d8d919f3c41d0f884,0x14e3510bc710447f60c95bc9b1208b99a1c2d31b3788e951a650387,0xd44a82997ee8926a240c653ee5daec56f856d01088,0x179c4f3768817f5f085,0x1a4aac4deddeec20f1084,0x143647bdd02b20717083,0x61a9d1511c00,0x3d4a043c48201bac83,0xda0b4d7b81,0xb486e7ff030181,0x232cb74474ae4482,0x7c1a34e087d5381,0x26fd4d1068eb0af56482,0x9aea9cbc1122482,0xdc7a9e9cff09aa20882,0x1c078a24e617506da5c6aec98ac83,0x53ecf449f9269ede7c0661081,0x3a22c953e239c143a2b29a6b94c44765c82,0x1410431d8b20fb46668c0c85,0x3836ebfcb97ee9e5b01084,0x4957aa8235b9088246d884,0x19d49aec0fe6f303680b406c84,0x23bb8b18d308c2c777021b885,0x1ade1130c6b3f33b3c07ca884fb688a,0x53f257db43a7ab01885,0x2a92e8d1ac07371e6c83,0x1fd5a39e950e7873a47b585,0x53f257db43a7ab01885,0xc56f00,0x2fe9ee6cfe44c24f92185,0xeebe405c6ee1b83,0x2ee2f738bca182,0xf12fd84581c88c43085,0xb36ff00,0x477d16a015d3ab1351882,0x348b93525c00,0x19394c73798a87bac83,0x1a559866c00,0x45f21a369c84b83] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r13x240 : RangeOK 13 data13 728 data14 240 288 :=
  rows [0x2cf82f911882,0x15e260332f182,0x43ae0f95ece200,0x1dc69c986cdf88215cc182,0x3af8dc181,0x251fe71800,0xe6827008c982,0x10587bb5a00,0x65b9174dc00,0x5063f96383dc00,0xa793f00b6cca7ba1883,0xb747e7600,0x930037574250080,0x177c0c465df3b5c49b7ec00,0x356a00,0x28fce9ea54d7eb7c1b80,0xceb2633173f5c0ca6cc34f706cb7ecc383,0x722e568f15603c4077fd24333482,0x6d6daaa8ea2dc256f5f4e0c94d58888,0xaaf8f845383d6bb72cd67f96cda6de8199ae5085,0xbaffc1858e75427b81,0x2ccc845f35e88fdf182,0x229cc1efac0c92e282ba6b7b0aed083,0x8e9805581,0x291bd4755006338d4113a87f29083,0x153437e5021dcc63384,0x77c7821c50a16b559dfe39281af8883,0x1cbb88dfccfdceee4db108caf79ee6884,0x3befb04a48fbcba5029482,0x1afcdbc11d30563ee2cd5adfb4065675217f4375e6ea8e9bd8d5867d2a95882,0x50de830e9c84c3d5da17c25991d6631eac0d085f04be4b7eb0ea43e4e9b700b586ab658db5da5a07fbbf90a1a2608d87a1b1b0197a0ecbc885,0xa6e2428bf5587bbb4afa7a51b14803e1fa451d9af26c0dc9d6f47731367d483ec10b0e4dbda563e3189c5980d9808ca84e8609de3be9cab5e004a08d451519b0babeef4905183,0x11d3a350a7f46f2e2cd2abe493efa2d15d012f349402eb9e330f3e78dda0c78067f4187ca6fa7ba6b2f9150baacb0bb0a77345c450dfa8e99d401dc7e5926bd0249a17b0d23405fdd1e9a8ea722d9182,0x176a18090dcce84b6ad9adb5b95a28c3a35fab8c29cf8dbad76d082,0x9d08267d533ae72951fac6aa0ae03c6c1ea8bbb5f9fb04f2e736a62a253ad85656c7fb4fed83,0xacbaa034576124a873eaf1c69dd1c43afd4d54f55045a862077c862a14e4b37799a83bb67d82d60ff35b3e49d3fe532e99433723722abdec01df29bd004079980ae6e7e99414b8d9ac844acc4c6085,0x24d1831a1874055268cdf3eb299e5c586e0027dfb6a64702632bc7acc1efac5669112fa55daad1c8454ff0edb46e2f2410ddd6185,0x10d4bd5e90a43ce675ead9b781cddf0c3b63d2f0d14450d076d7b46b5dec7600682d269a26b252fdcf6adb529d565caa49888,0x1470a776c996e3c2404b80162fd6d56f02c1557895b9f3b3686187b13f0fa33ec05ba397447e6a0b2568a9c9ca7bff63fe820b791434e198d9ee1ae71b071f0ebb6c4c18dd085,0x24a35276efecfdd88183c6a13c8402b44e92227e113bdedde7dcd19757e25caf750f45137a6c63386,0x82d186034078866efe51df8afe81c47e83368f1cda7dc0183a5daa17928884,0x2390080bb84bff22dca4a66dbf8f37e543058704cc4c5592c797038885,0xc943102173be50ccf2b086fceaec03d2a654cb7d80be6363094b3ed7cfeb8884,0xc87fd3570db548f6a39df13a4f4f90c43937c2100b2903ffa6a44e6f87be62c64e4772c8651888,0x1bd48e32b8298bc1a14cce077a5b84,0x17f0b9d1ed21c2b51e3cffb5dd424fe7ab35da3bd229306b2b520b17e865796828e65986,0x3faa1a8c592a39207b4eb3ffd553ce4f5f22a47627bef7dd01d1885,0xcdf64c30829ec141b79fb48ab2cb2d66a62908006122aa9a11069e5b2fae92753d9194fcf4d03c722a0d80ec25c2517325c59d99dacd1b5fd63b79239bbb89c0b500085] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r13x288 : RangeOK 13 data13 728 data14 288 310 :=
  rows [0x6f9922225bf90294e1fcf34081b92bdb70f30eb619b03e4ec3ea2539d022854374c49198ff46f5c81efe888,0x5b3952646f7d438004b5851d9e489158888,0x3e5bff322a3414bee6c265c79ee08a9112e649babe5085,0x693971b6e1c27863f140aba29cdca647809c53607f36fc4caacceea8f5085,0x8cdb8ff4210ff8dd6212ba641cecb300ef19665085,0x157adb7a16175e1a2268479b8c73cdaec35b1ae83ff86495800d07712309146c8a6e76d4235f18e29a04a588a1c26da1d0bb86,0x22b827b8e83221d214255b65405bca15840274a39cb43f1f0b3cd6564c11569910088,0xeefa805ebe0ce7db8f10650350ba9a02ba5e7d0088,0x2a778e75fee4b0cb1c89a0295ff800a75f9064c1d40cb0cb1688b,0xa87ae1045a39e98ce4978063038fee05efd8970b754b0060d088,0x11544aaa30c838d53f4b6250088,0x27973119e0f5fc5f483eb013dbfa985024e088,0x4559042814d46c11cfda0401fd818dc97fcc97d7a69085,0x5e6c2521c9286f5e0ff173e4126990c219af17fa7753c95fc83bc1c74941e3085,0x203ea15441b9c45b19450cdb4c196d78c6fdba1221e5a7780cf3f665ad8831cf211c764b45b4ecd088,0x2b680,0xc2678aa10db62201216bba6e70ca4eee186,0x617119051975458ab578c765e452627432e1b1355a4cbd5579bc26108be23b988,0x19975bac77d6e9212370385,0x4a65842e3583a6ac59aa96287d8910c1289888,0x45cb5be08276704b5b17e75e89fc18f009dda81b334ae1188,0x1741c47a0e30f1e8d6247ae1c639ded2c4c0cca1d66333c68e46ea1688b] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x0 : RangeOK 14 data14 1461 data15 0 48 :=
  rows [0x2f18f40e781,0x6794a00,0x2a1ae17f600,0x24ab00,0x1f88b00,0x48267f6b229489ebfb3898c3c085,0x30af0764fef73f9c130ed84,0x4a06c53390aa700d461c60bcb067a9d44885,0x34dc8a570be3be020e4792ad84,0x19c09c1a33bc613903a033a884,0x1b8601d6095d0d2033d41fd14b14e20820bc4944884,0x133dd9b460dfd0106f8be3578ae15dc168e010d901e9414550a0de85,0x13d935fe3505c9b89372aee402b733451bff2786d23d7e9885,0x940dc663897aa585a4fbf340c3372ff9330e8884,0x76befe6a83ac0ae8ecccc83,0xebb600,0xe66800,0x52c000,0x2d8e381,0x14ea1bb6228333cd7d7783,0x21ea2aa520888181,0x402c7c89a00,0x540a9690071bcd0092683,0x36432e8bedb5f8b7f1d82,0xeafbab0cc770c4b6b64eb8378d310367db6bb782,0x4c1fe1d1db556b5fc3e847a2181,0x24599e280fd77a656b2c6ff4b25b67ab9cb99f3c8fde5b2c5c50581,0x21f68e85ee528aca294ada4e7e74d84,0xbb3e3565da73abb6bc39b7855788b5cb282,0x454f8e5c5e0c76278d0fb1eb0dbc791383,0xf16e7cae9a3fee262c919f8877123338322384,0x8cc29a43a66d81391e4de6f05a6bae8d0192184,0x9fe7a5e81df86e115525a0d12e53bc3fe99afefd85522ade5c268109dd6f376eee882,0x22ace872f8088f55a8eeba6ffc185055250a82,0x8c9cb420bc4f4a90eb94982,0x100757a550882ed332ede847a7e3d4fc786cc2691f962173e25a6e2e0283,0x515f764d7d6e0b03c071fbf93156220b53f5b21b61b6b96269dadf8de18783a723b98f60c1d90d81,0xe4314583e5726f36f40982,0x4dca46d34a7975312bd50df8623e9ae32aae7558640b17a3b9c48e2a05ef7ae7960831328485772aca0584b3f704d82,0x49cc628933d3ec64679442bdf97e71e41b240b148296f483,0xc456bd9089ba6400,0x3ce879c669304dc157aae6188d82,0x2470093477a3ac00,0xa2462a6f891c0c00,0x1045ba21994d00,0xf6db75bcb3a51d1d1141d3800440da5e063ec58ed82,0x35ef96c2627742967ffaece390b2c54115c8d0c8d65241fb65f0725ec2bcf29cf855ea8b1d4cef267cea1a85c78bf3bfc80ffe3405e286bac1b466e91236be4080,0x5d0b57cf74196e0b72452d5fafe39dcbb999f8c53b582] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x48 : RangeOK 14 data14 1461 data15 48 96 :=
  rows [0x900c629a7ccafe437f33ce5bbfd00fa228181f78a7b0dc33de0b1053e0eb4bb3f249f0af3681,0x4b8b48bbe734bad165a60690b74686f1d11b425aca9322a97b85e210e9e9623639bc087bfe469b39feabab3fa281,0x77e23bf7eedf61b907b65281842cfa8286810df90ce3adc843616d150256c54303c8be55b09e9bf82,0xc7978df7f7f4477437d77930d1d0e43ee520b2ed8f8b0b73b594dc2dce94a90d3ef13e28df4c9fb9f9eeb5f9a2ef4581,0x997597b586384ae5111ee6e8f319da4030164353cc2dba6006be62171750b38a46582,0x657d74069bfc2ac7695a72b4c880,0x5e82c51801c380461d101bba7186411887243a5e82,0xa71551c60e51549813c8046fe5ccd2b282,0x157e3daa20b93d07b300,0x1cf99f713d73d8337c32a875bde6644248bf3603529f6322e14e4e215ed118512be4182,0x4c3ddd3e1b103a6dcc131dfb4d80e49bd651c6b1163d361cf073b0ea1fe0b13839b37e500d514b8581,0x7cfd2650dcb3c2b222d8bfb884d83,0x2aa228c2e5e15d24581,0xa51e18815edc6210d53103ee8a7f737a80392f681,0xcca60eb1f6b3d5e940381,0x335d8cf57695f7b0d002862e182,0x1a9db0f0920372c870bd37a423a94986b2382,0x2e288e04f056f81,0xc04aac81b95243f10c14125acfaa220860e37305b12117589078196ee4f05e69bdce117053c8efd04937a1c44e860818d767acb97e4a4fcee280a234eb0280,0x58b902eb6c3678421c4433c18f69e1b7d5b3450229bc46c1b4e7eaa8e611625be5e5b8d2aad5023e0a0c6dff17d436c81,0x1d42b7ea44ffcd98b6badfee84de361e636c3519ef7d7a9a92037c7379e230b014d6ba2d81,0x5509ab65a2e4e935e3a0bdfb934a2829a7d79b1610ce125c2b9a81,0xb15924ee7b24ab2dd9816fd11bd50ac62e3585e8c075d5899079c90a5c8be68218aed6735327b2739241c2950fb859c31d46b3ac26119880,0x33ed091894f7ea10f01e9086a1e945825fbafeebbe9f57347049bc4eee6b8cd06858b22a1fbab907beda5dbf94f2dd169a94bba265c52569e80,0x2f58a06e92f8ce40b085528c0722f5c5a1cc9b669bb91280,0x2845131ac42a7b5f21d0f7f69681,0x55024abe16b0b1a44226775a8b06d4565bdab0e34bc4e18ff3939281,0x5c1d0a898173ef9ace3df7cac987bc1871663994b86cda5c3f53d01da436ddb36bd495a1e3ec0e7981,0x11c896c60acebe2fb8300fa32d668c32726eae33d9338034d9fa856bae21c5bdc1548c1c6c14cc6c00a70c6ec6500d2d0e6d1bc8ae1d1f04ccb9ab25800,0x6310f0fbc8a9435ab747bc65eb7381,0xa1ba1a1a1b7fc2a80702210f3f19d4f7b9cd7656186419d5e99c8dd2ee989e06022af2a9776c941c34da66927cea83550ef8741900,0x840046ebf4cfd4352a5b2a638f43b70cebcec0e4ad82,0x1b691329d7064018cb5504b2c16036c47487742a28c494f4ea7614e5e2547458800,0x10fdfaff9f11ca95c09626458c0e1c0d80e940c294d214df3e582,0xd8e6e2b89df2a9dcaffb24ffb44fc01bea7efa0f011b81,0x129e4324e078f77499e45e1a944c856dbe9e5aacce471733d7e14dc2190928a16a9fb72255b3fc5496401235002bcbc00e09886298a33b9b44812038d6d1b3f15f80,0x321b5a56c97039c589d21bd5332188da1b7db38242bfccd7dcaac4d81,0x23d943525dfdac19d337b0da05049ecc5de37f9549ab7bfac4a4a9081,0xe63bd95b93f51881eb4adfd9c946a59f4bca884a119891067346bf6c9f23137535627ec3571a5ff771970ada2c1964429b58fdcd02b6229571303221f94217d20bf00,0x53cf2a83f4b1fba11503018a594df6ac54be0f65130621205527c5332b7a139977f5910f78f3ce17ada11f570c2c971d73a8381,0x2c538c33d1ec32f4a200530aa600a99093d07e2e382,0x12cf0046fb8490b69fa4d8cc3ce0437e3c0d044ff8cde3ba5366d48078c3202e2f9d308dbfdaf77d1bacb57fbd249f4d2078ab184b10381,0x2bd5ab4f05329def2a9f3f4cf1556197558314ade9e05dddab9b2c6593dc180621e381,0x13b5352625a5d319d81,0x35dc102f81ec26428fee11784,0x82a07b5f8bee23566002452183,0x7452aed2a148f2dc431ec9106a3dd7caf9f82,0x639a2a371e5a267955c28da1b8ee82c06e4e16d81] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x96 : RangeOK 14 data14 1461 data15 96 144 :=
  rows [0x7eae807c631a0de5aa17f5f83,0x50665715f3e485e8ad9382,0x35847dbc294eab22381,0x783c634583ddc52aba7b8bd9eae2287734ce7d0e66efeb82e6fb0403351303c84f83,0x7710d6b9b48503fe6c05f4c4b83,0x1a94bb6f5b6c5fb75755183de9f759e58eaa6f003ce5dfc1a422383,0xac54886ecbeeed08f5c60ffec0c2eb487b17e39483,0x7286ae88323ec3bfaadef8821af451f1e7bc483,0x101fee07a222e43468b30a5592b5fe2d919b1feac380dc360399fabc54ebc60f82ceeff882,0x3d6aa36de300a276a6d9ebbd40e20ecf653a6f388651d12032a566eeebceffff8b638e14a909b4ad21dc4a16ae9e1fcc92713ebd64cb687e169c81,0x68675673d99c9c561762763598bd170be3f97936331f020856c0ecd025b05d182,0x62397a579c144f106e9fdbd6b40d92e93aeaeb56216e02a85f9beb330b75ca3495e4b6e37657df4ab3188cd782,0x13554b2a462ccb0ef0dad6228adffa42fb5835048d37d21c7fe949e3c7b6782,0x6a5a4ecf8800f30f8ce9ccd5005d434d64eef8a868603071768dfaa3fcf69b13c5e581,0x277a4997b6627c3e7481909272ed3743b7ca0fd83,0x9266264a3812eed166f588a675031bb82,0x3a617ffbcf998948392e170b6ae8a8e1c775158c3d73d6069abe5ba92cc5ad680,0x346c3ba1c2bb66eeb3ddb9c6ddb6f2cc41e3689e7878c8e088b1ee9f9a83681,0x7b104431d232aa17cc0524b3f19af4e8086284e04a141b732500,0x484fb2a1bbbfff6af5772f14966acaf05ebeff24d12d5891fd9b00e1ed83ef2ea3ff7cd1f316a4d4c87270952e0e290504e1c40380,0x50dfa9267be542f681b98a60280d21e35e49973dda1c5ecf0ca79be57aaaa6c49479cdeb6dde5d06a4676fef20992899c5442281,0x2e9904d6eeacefb77f9df1ed9e9e084f5ec6e738a50166bd6cbd81b181,0x63df53ab4899cea0e0a5ea9a88c9ebba85245e8fe8c6ac8c2d5c9c5018ae31d52ea7db4aeb630cad5eb76ac82910678784ba695ef28c81,0x4d10d8a557a581f0d20b05ae62e419e2e81cc3ceb54db5a3aeecc9e0e835e705fa6e69da2070fcb9f74733fb72fe4f916ef0bea48b34a38e3216f552375d37ac8469040f4af90d319ec80,0x17ae8acfc291b71ad20094fe5ea2a88bb861438e7af11c183387bee191cf4ffb5554ff5f1f3e56e663a4efcb10c81,0x22669a900e444a042dab5b20485b92189cf83,0x1572ab4831e406754388ae5dc871b2947f26b62b0697ee898562e7e57882,0x2bbaea5a5c2c310e6a48fb0d4340864c3fca85039b7a255f0ef9d5941bd209147882,0x967b4bcf484e0dc3299f770df289b78868acc7882,0x26b40d880a7ed3855608df0fa81,0x10cbc534f7eea40cb2745b716fbfed3b75d9adfd956d7a46c79dbf712ca401e8f191cb54f367e13bbb280,0x10464a8ca511f70fc67ca757a1587d3e163051e7583cd581,0x4d044e967b0196153e770781,0x118121808195adf947f51b3057ae7219acd84cdb51ea86a55507d1d75b743cb2525e9281,0x2221785e7bde6d3cbbe2920cad895c28b9a42ca25c081a90d01d34ba71d71585a158fefbceb5d759ce7d028fcf06088ef52187d4e2a1aaa8ece68072efc95e3fe09c2480,0x19191e29f49c95beb4d837b8503dffde77cfa81,0xec325f83803a1624f8c881b0d79447797d9dbb781,0xa3130e7d76f44b86d6e3cc003b895cd0414ac8dc8190eef5a7a377764dcb04d2481,0x4a2635b3119f2756d661f273b5cd7a2cf186a10715e1a7553168682,0x4a0fd3e2245ab5e982,0x4c2ca71a968b2ce3f86582,0x633e0a4a9c218f39532a64b2ac3f582,0x17c824d7a3480d3bd92acb07484,0xee37cdfa37bd6779e06867983,0x9da24e17e64f24e723ae61be3278ba59b575b9e483,0x4ea2aad1129d26992ccc48e2f4db51fb91cac7484,0x5d39e27af5ac269f43539d788b1c10863770cb4e4a38c8b44802984,0xbcb42d2b95be88aa83] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x144 : RangeOK 14 data14 1461 data15 144 192 :=
  rows [0xd94f941fa53ee836f52bba57a39fe260283,0x2eab3f8f9e0856b1e0583,0x6b0933db4362fcf30072c1217bd6e83,0xedf4aceb00,0x77be625cf1a9ffb6f9fe82,0xf21547d3dbd92e30df74f76c5b0383,0x35fac7eda94741b5fc9b6081,0x5de1725076d5ced0a06b82,0x56d7604396034dbf89e2281,0xc1c2000,0x11fa00,0x1a2e000,0x3674af201a647b82c0cbfa21a029ca42dbce883,0x4d56173c33dd861110f277e80e500,0x13ca75defd2ea1e7381,0xedfec77a34a3a1c4ee481,0x287100,0x8b1dea31dd47650963e4b60fc32bf0b893ede05ea3bbedb6afbbb9b0aa23c295151a66bd8708d81,0x22f70715f44751d80b6d0ba70cfb8b024334c2079a6bb2282,0x51fc2fe6c0692b1c3a8c2858d65b138ba48cc2ea426f01950e2f75042582,0x1f536c07e1139c2a9b36f30881320e01966600b85f3e2e79caaec380c932e0a487f6c0d304ab087d8b7171b1685cc69d54cb7ca33a9a600ae2d81,0x26e1d50487944ec43e15d140b73bc0fd89f4862f929ca8de663be481,0xbda463f8b654b3fa5cf90b2c5874817a2211bfca56c7ac9d17e2c9db84a1e17f80,0xdf2f78a3b6306b25a11b0a39189b49128f9c6af7f25ef8ac82,0x58059f9833c6a0aadccfc690b62bdd2dc77cc13d003ff0b581,0xda24b8e6e11ed523cbd0ef5da04ea1b6d3b89f665d92c32f0ab77c08118aa6158a89410280d3f77e981,0x60106edcfe60a80fed63f5abaa33c7792a9dcbceeaca7f1e289d257fb5d3f4df5c1679b48186ca890de92f2366cd3327500d4adcae42329010080,0x21d704a3a515d88360af8774da248671472e00,0xe36e4b1b5b1320f905f052e7360c83195555d674d644be3fb1a6a78d980,0x1831e7a0e0425670a4ee62ad981db0033f272d2c4676e02a4694865c1204f9ca113a8e828da468182,0x2e7bfed674116df8d0863d7092152446daa2b040c15093d8aae7649dfa6443516def0df7d660d66ca07442a5af8cfec75bb3a68f3e2b55f87a15962b730bb598751f0b80,0xe9359b02fcedd9657b25f2bbc4b54895db5b2df82a47cbeb8345e58fbaacac397e216e79c3a06504ed20c83f5e7a60a78feb85066b1118932b03b52a5881,0x5f853dd8b12b646afa023b0a97e91750c2100a8acc43d381f053d85d85fcfb899efd420e97a1c40c428c8c81,0x7bf728f97332aee027a2bfdfbbf2e82974c961b20e19b783e81,0x91c130c4f99e5a952390b644518579672f82d919e70d413e13de176ea3667259cc02fd4bcf1e3dc875b0c40f966dbc3644de1fe03e1a457cef81,0x1b670b77c88df9efa712e773be6a80de96d075a26fd346d8591e61a08e34f97928aef4cdecb57eb882dc70581,0x555b7fb7ab5592be48c23c6abbe74c69739b1f6acb8e79cddfae908e56c7191444c805159b75a23d949933191081,0x9d9cb403126a12011bdaf70903a99024055ff46adcc8582e69ee955c5cc0f4ac5098a315a8afd264148f4bcdc14fea93ce8fcfb1aa20f0a348e46080755057a322f19580,0x80806d39420759bb8d1e22d87e91d78b55b7dad907f3faab6311814189e94fe9493f1969aea82a5521f36f0128c90f664d468c5681d3c66cf1cafdc81,0x3c3f46f6eeb9dc7d33eb3705cd2a2817a387874806b109bc1a92d6cf624b98580,0x174580d5621c7fe4d4976c2607712b38232d249842d3cb2dd54f22f1df5476dc82,0x1c2a0821bfdbd60ac7c9b6641f80b454a83808a503637e5f70babb01a400e04944e4c63d0e0b858ee8c882,0x19abccf22b90c25de27dc9894d2ee1d8612364009dead6d0c009b982,0x29bcee40933720192dee38b1e7f399a320556a7882,0x2af69f26a6421cba2489d8e5c2df1632c81,0x3fcab6fc34440a7e18ef172e1b239f57d30081,0x2fb6e78dd200,0x9b4300] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x192 : RangeOK 14 data14 1461 data15 192 240 :=
  rows [0x50a083d0c045b0c36210b402b6d9d5506ee0196ce23ff2c4ef965d81,0x72727ba41c08e76c25442365cf162c10aae938f2d92023178c65ba4ae68fa21cfdbf6f0055de2f210c6a8ed609af4a70d487af69f98080aa3e9f44acf0acb916c6720d150cd5fa58245bd3cc495d500e8a59c48f1ad4b9faefff8e9f90280,0x192adb2a6aed62187dfd57fc6bdf63b685b20c745d66ce98c1762e68ad1de3ebd39037ad75e15a365734a2e80ee8978a98bf181809eac7cc467da94f8b48b6b4db28a3cec69353fce32a5cd5d51447665280,0x253eaca8560b87c4b54339eef10f03e390ce751822bddce01c7c5ae1cf884,0x1937aba9df4f6520f302a881,0x9df803f5f1c945f449018f862880,0xe915702821f83c8ef9b201c1f8b2e83,0x34746d810b8a806975e82850e6bdb498b6af996490bef51b7db71424ecf17647f090b9990ddc1ff4b51c328094ee29882c46f9c5443b7b68ad9023b1f12fdb1c39a52f7e1e1b4ad7a81,0xa8e6c923734fabb2b09e31c92885475f71745f6a0fc6a12777a4747c28ca2a82,0x617a36fc647d5f2ddc9de1d32464e3fd279fb5ff0f65f54eace9dade84ade0a9f16726ef1f8c771239a4d28db56fd900436a57efed2a5881,0x591371c18a68e2832ed9e42e2529599cc18156a0bc6b4b57e791bc16bfea6cc8b4e0a1595b8b097335b56ec755be05a82,0x10337cdf14fba1af596fcaa9ed0b67cfa20eac01c0807f841b6ca95a00067005537f49878aca82,0xb16277e42b0ce6c4b6cd693df6b9c5f52ece82fdd6b3dc8f74a92e0d1eafdfd208d9d23e3c83612a0c201b640735ca81,0x4fdf1e9d3e7ab902bceeab17fb65d1652f8ab4513a284ba1fdcb56f602800f090baf82b6b7b0e15ad49904de81634e83,0x1d4fab5caa458ce5cb2762d491b750a8688e0887423af5af077855c5a17081a3508a337a70410245939749172c987d0e7a778fc04de5565dbded98108b6514a25a32b653d2673bcb06a74e86583212a82,0x3b47b80d512967c6ec734aa6fbaa3a099fd68581,0x119352d0f794805624cb074699acd6de4ed9eb7667a9cb31ecaf4193b2adb3bcd78cb8f82,0x51f8c321508d62da106616cc8e8334ca9ae9f84,0xb463d3242561e62b9f9c723cb5c2d8a7381,0x1306d3a846531cdd0cedc1d9bc56a0e52ad42be6ec174a9272c4951883,0xb4680023b8f7d987397305f834f082831bdf1975b85e40b6984884,0x98389b88b4dbf149f9e43f882,0xacdc9dcdc9b9716149d8d52ee7d28cfedb42fea9ae2fd59c421dd85,0x302f1a9be8b6347e0383d43277f3a056569fec0bacac38488566f4be4a86d661916fb8e6202f7560384,0x40c14659dd663fd6636a29e2e2c3589da45e83,0x529fce9009002d4db2f6fd805b5de93e74516c02c8a465d80,0x34208258b662a759c65928952b655d6b58d73caf003e426e0037f80c2604cffe2642911bab9a6c892affd4bf884,0x23305f681,0x298307375cb04c0b53c294885,0x760036ea5a58e1b781,0x4009fc8eaa1389ea9781,0x472c300,0xc761e8cffecd99c612c0c13594f01bf8642379a7d8f340c6dad8833214dd19ae8727bcd6382,0x15cbedde843c488a191f834bc1ae071538c072c202c1d7582,0xf76514d0b91df59c9d2099d8e056c1b0c177ca7d8904ea54e6182,0x1b669191143bfc0e786e9e9c7912d0041c869c06681,0xb45711f37e92eb4c0854b096e67b81,0x25cc47c4ca15ded06776e05f956b96e88c0ec7f850ff3c8f5c1bbf319ff15ae11bfb488dea74515452459f2182,0x39400727ed79ed1b40c27ebaa9f26aa8dfee33d94389dc13bfe03a605458c9b6d83,0x62480c358f8d50f136c10768af9ca29bdc5fef83,0xc62f180c24b0d12f39aedf2a44e984ea2d3ae966ae5ac1cf7e17f059402fec14bad082,0x48517d6f5bffaba7353feaa698d56d3cd6833ef3f882,0x98b324bb895325ce621c429efd9e312d1bcf08aa460887ee253faf439e3e6e33c4569507045993c67716718166c0309b376ce0c82,0x1afaca5b4f0e1373adede49487882,0x7e03fab10510998e9e7c1e74c2cce5afdfc8dbf4ebb8d2f5abdda671bfb2e82,0xfda82c4883c5900ad348b4cd9d33482744bde1950099fa182,0x4f2b7e476e4bbf102589ea8f48a5bb39fce82,0xac888244143875bbabce859b503f705c2a67081] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x240 : RangeOK 14 data14 1461 data15 240 288 :=
  rows [0x733239f34a5d1397c5ca07f0d528e69cd1fc3628682,0x18be7e30ad103ea9f51fe85c6d55e755926afe42c27d95d6fc6498b13328b0ca8f41843a54e382,0x2f0e01401661cdd02b97ee3c765bda7e4d9e81,0x1f1975b92ae94e5fe73c96127f99cdeecc7d5d0019e45190fa557739c6f92f2ea20df7b26d8bc06a72a6428f6807d5ee0381,0xd3bc75d4871b1c376beed25ca021e5337ef9f3229f4ddd8bca1f09bb6b13feca08dfbb98c56e54a574e0b94b817a481,0x3f19571ce816e9eacf173d4dd3e1b8426b43ba3181,0x346d92e991e3e579a8213f13469b32981,0xab18b410bab2f8cce0a56b9a781827694dc399b9ee3b8215d54b28628a382,0x53a019d3402d1296df66989d7d81,0x3455c901ca75919914853da4af89a7caa271932cbf8debaf4f2a9db8a5583,0x15c0ffa4a00,0x90e764ff3c5e5f3b9882,0xbd2000,0x158c00,0x7a6400,0x1bf6bd9893f181,0x12bbaa0fca8c1bdeca6ff42736885,0x4e10308071aed76283,0x4e10308071aed76283,0xb4edd2d9005d12290093d6955c982,0x3e00a5aaa98ac139ce83,0xb13a957bd17f21439d6eb856b73c97c8cdc073dd0bf4e46d8f6a30947e84,0x6ba300,0x827d00,0x133373a4b600,0x7661e00,0x8c2799c3933852e817e21d244a984,0x1c1f5dcc33e09fa182,0xbd7f299adc373686e1c79d8883,0x11925000,0x11925000,0xb845e12f81,0x14b72774df9a6c24f7c931311b166efa2e0e74b8209027761cd81,0xf9c8b0f257237a8fb5193b4f48623bd7602c29d81,0x1caf8f3c9ae35d9ab8149312851268bd662f2edab638d701f81,0x75c2f3be175d4ad4981,0x3f72604d94717dce398b2d6f3fae3ea3e18b50a1087eb75d3c097d713dd81,0x45941f3d5ef2198f698cb867bbc307c80f16fd4c3017c9527d82,0x2724d2463cc42a575cb7309c0e0e382,0x33e1c35dba3a53971102cf7e7ab0e607093bbbdef6f4577f70f8b8af65d59c7acb183,0x2af5a73d81,0x4bb858df1cb5a17a2b35ba9cdf9362383,0x396e399fabe08bf6229768acea5ddbb8e45bdfa55f847b53260d4f7fb82,0xb96ee7b94883fbf20b3c593e41056b924b454384b7dc6350e0067509dcc91f666e364e6a440a16182,0x2e7b99fa7f954387bcfe4d720e6e467260b974a1fcf1aec6f916ece383,0xc7ebec3f0dae0ed416da7950a409867f0cb63bdb2cafdb6db30681047e3e842e0d9894779be69c725064b7f0ff4f377d5f8a54f3827949a275d5d34fe5b9d40ec581,0xf5e0f618b51021930f943ecb5c9e12a038e8dd7d8982,0x14351f3ebdcb613150630039e62f2d31517154aa443085f39eb34cd8c270f50a3a5b1107181] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x288 : RangeOK 14 data14 1461 data15 288 336 :=
  rows [0xa37602e1b6c72f2582,0x410700,0xf73185ee34ac737007cf6b55c5efd86880f89794b983,0xecb5334e441771f94e82,0x22aa601fa1f71eb86f2ee2c9dbd41385,0xa628ebb55e5b8a849c7f881,0xa06b00,0x7438163e9980,0x56b7553a74337d224dce6a1445878885,0x5a89d655c142b3f00,0x6adc00,0x841a23b00696cd81,0x409ef42bdc79b23c1e32ff64a1617f0389,0x894469d5cc53382,0xab7df7f5fd9fcbce83,0x7642fadd50fb87d7cc9b544c69f779e285,0x1540b26c32551e47e7c7e221d2b4f409df93334ab7c86,0x2a913832ecd05638762d5a46311736802cb7c86,0x7ed5a8489f8dcd79841c05c6b11bb2adb4d24a81,0x4268fa7e1845900ddf7a75b0f3828a41d4e0241f1b9a82,0x5b1e709a036cefcbb54d4e096175518b241c1b884,0x8a75619adb64061a83023f82df2e049fa84,0x83d107ee4e207500efb399dd5c83,0xc3a9b93a39b48e9cac9f04a4e63a455c84,0x7c9182e19e024ee381,0xb30ae4b1a82,0x1ec6d8a1711300c0c181,0x60771c58d799aeaf0283,0x192b2854278374fc014a7eaeeba11925886b7068d78009a6035ecda789df8c9685,0x9eca0469000,0x5806316654737b37cb7ce5ef536b817ba6112d0268f90c2d2123a2622285,0x19491f43d8bcb299a7f535a2c67dc2c7275b66193a38069bd153137d8465029ebff88a310ced6611a2abbbe41276b23573bd390d5141f6a6ade7882,0x594cd5b1613c631cbfbd846321794ceb3da688ed5edc69d64fd543c55c85,0x30ad4fb8cc49aaba50fcc813085199d48b659fa3e5e6e598fd8d2e48b8e9ba303fdfb72c563c9f18ac75140f90cfda4f2bc84,0x1e41e4cfef87e4a8fcf5ef4db772ef7b90382,0x6e87a09854d833fe6b88f1d934be8e2e84,0x301fedd782ce5f9dca9350bf7673b1d4f267bcb84,0x271570e5df0dab3f3604d0005303ec1c58a8d398e602a7e8e0385,0xf22f2dbefab95d43ef146ff8ccae88f2b72def96e2cfb73f2d7b11e6b5831bb4268bd48ab2f4c7350e01c00fbe4b96183,0xd154018076750f16cc034af4bc3ba6bce56f0636dded6e3524029a72ebc38ccede384,0x588fafd1e9b68476bd492e86f58664266a94f3dbc33a1bcfe47fc1fa8d68fb42eec30c6a29e6183,0xd9c17b371719f48ea9afda19af9300d6ed0383,0x19710112940bc09c5776ba018a178e2007a0b4ec591df2ce360445b1dab85,0x61099859c4d389658b1ac8720da4f194e4c1bf512108111cfe69332f1633a280282,0x4938bf8e9b93cd6e428391cfe2a69095f04d454276d2d8a63aa8c0e332d55b5049902fcd28a76255cf16733450b379ee108f1811e4f29a5d7db5d5282f4aa1ceb1818e8b2b59c725f9c0e989fa84,0x63e5c685713eefe05c9eb71bff4cd949334e903a43f33517e388a25c46be1334f86d06458f7d5c4386,0x11f721b3a136c0c1d43671075139ba02e8b5d20f27d3a8d470edbe0419e921c92ab00b42d1d7b8475dea394fea95386,0xa86fa998686b1b97e579d7981d89584] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x336 : RangeOK 14 data14 1461 data15 336 384 :=
  rows [0xc356488af878422e181ecad4021c0780e8ffcd777f61364986543ff4a31d551a1979d8b91667b1f86,0x2b11d179fefaa0012c3f69b8540e0b71427d1277a46c424c5c6af0e1bab1ea38767f1bcdc1adfccdb7aef880b90a850ba53387,0x791ef427ac497928c71a1dadffa3357533a7918af9c79a85,0xc3a63e93e39b6c203e595e9eaa4e5f0e3ab1639e83615e1cbd25d8c266bffef48a051b9e286,0x77ffce32ae880f24846c06ab437abbf24f920fee85933e8568769e89,0x9d4c9127eb9e18d6aaa04ed9f6541aea9d50366c262574673b12437fd4b3998fdba426c4e5ccd6f87fb83a2bf41c04376e4856e3c80c038a,0x2171a9809fd863091ef9b38a71aa0c5a8d984657a65e85,0x1675f677800,0x5389c10433d4fc6db83,0x288ab11af43c2c340314921e807d9f98af4a1a3e1ade8a19384,0x3fe0b0ec9157c91505a5f3f017b82fd6dfe448e609627459ad8404716c92e6304ff0209a34d1d53858e4301aa4d3ad722f7dca1a3a0c0e422285d91f2ba81,0xb610a73590a59a105a83aace9191c5dff583,0x72d9280dea82,0xc1e920e01480,0x1362cfd3f18b32230add1603b76f101c261605e84b28183047b83,0x647ed147674b3a32bbad5b7d4405d10d83,0xef591e789b9b786c9b49ba3ce0da582,0x3b66cde3bbc3f62d2a49abb954bdbf3191ef61c1b884,0x9d51b72f97b9d8e7024e7e82a48ec4bced646b73795c0b884,0x23dfb14bea7524b4740130d8d281,0x2e151eef7fcd44f12e9f093b443c64f972eb26732c0b7c84,0x6475bbd4c6ce5e377d14f26ae9fe2ec6eb4f87a652fed1437aedf5980990b74bf650e8d7324aa7c5a0650bc85,0x1ee655fad26319ffef00bffc8f383,0x151f9eb71e258f9e6d3c0098b68601585,0x1b4273cd01cbadece2c8d8dd5c83,0x4b47fc54a1c369c105c8fc382,0x1f1dd22088472f3a6756a84ce7a1189eb2da45d78f6906e6c34970114e57af5d2fa611847de542435954c26c2066c89af944f21bc5973063b120a96a06f9e9c237b82,0x11015dcf14d3d6eecd51db1a7da7c1682,0x2078da6500443a97be4d532e069c94008a27590b1cd8a7eca9d7b7d7746da83,0x42ed1f5a6d813177445dbb8e6a9bfe0b4194fd76e299b83,0x2cbf194e24748680818a0a7be681,0x1cfad5da4f03a46d68e1e373143fb8a7d4a3f681,0x653f538ca9ee96dd18e1ed0fd022f28cd03aa189bab4ffc3b487c6de1c6dd0560d52bb7623c65a5c1f792303d6834df565cbea8acfc82,0x1a9f273208caf992b191f82f30fe4df9127ecddf13698fa81,0x6412d4d10f288a87590208d2c5a33a63871651f667c185,0xf3ddc9f8898dbafd76f80c49be4ea9acfd76f5c1360efa1c294942f341590c0fe73056ac934f6af5c2c4bfccfb742f1810a061d36b3867228c71e000d752cc6ebd3445e928ca0c9de75f1f83216597a67da5dcb9610db6fd84,0x39336052970fb0242654079af558804b85,0x6e65a54ab1293ebc85e4e83,0x8b6557c33c472b133a82,0x1c1a97c99266a54be09a82,0x776c13c243bbbe4d18b882,0x2f71e07f81,0x99f800,0x227f182ceb4419e92fdf0e5f06c3dd3f5d0a5bca27b4b10acc6288065ec4fba29494a9f84,0x7f87359075027ef37b5a44c21ecf484271004953795f9bdda9d712a2f9c83dd13d329eafb9e181468058ccf9b01f3da8abe83370cabf6b7eefe36acaa84f4df14d19a0847f2569b1682,0x2b52feca106688e8a2376580326bc06f2f8d4951143a4611e505393dbe906fd888a137f1ade339d4384,0x2c0e7d7f0738b1f5f831f4c05ce78d134b87492fa20ee1c13d1029d1a625de2e3e0f6d2a817fd67e3ec355c80dacdf94497c68ca0d7027e3d2eab6972fbf766ec008a0ce83ed2d887f78f01ebea2a132aa30eb4958a81,0x2a2df172923655fe759297aa18dec48c833cfed52d230032477229a51717e69d56fc16ea598b4bc13c0780c141ca6bb99afe0ec9a5559ebe14cd72aa2a81] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x384 : RangeOK 14 data14 1461 data15 384 432 :=
  rows [0x16ec91d8372dea55715288cfb19a477f4c224f8822a7304fdc0ff1d1ff9740982ef9c5b8954acca79b167c82,0x48a8142b9e0f485e3d8c4f45b6bd318712d70b5952b22299ad34e1ff3eb6488b1446f9ada87f61cb25c7a86c7a2a7da79f03275975cf2ed81ea0cf4f8f89e8be76598b8e4f5284ac2df8fa58649225dec054769517b9c706f5b4fdd8b27f1b9bbfa213b2fab647120cf0bb47fb0a4f480,0x19a3887b2db5031c3999f528bb70eca00c58b5700e44b72a6d1735ec96ecb1206ca3708e2653ecfd1fafda8cda1438e5d93f49ecc379dc7afc21beaa53627421381,0x240b206f187f0a14d64edb8fbb83,0x29c53f10206af2d543d834013dc472293d88a0ec69e059cf1f9e891e23524f3f686b4f6050758b5339b6673ab02d4d1ee1c5ae4af0bb713d4b9477590b4697b82,0x98c333d4a8afd5bde324ca5a29b7df79987055ed3708a424553427c4e261f64f699a8fa6f4eff54ea2e552362b445a35f4f1e819246a54ddc297a28c9c468217b5d5314149b8eb3a81,0x6833a82c5b20e3f3834be70f112c8562af0a929424a24918bb50baf9133a470b1837ddbf9a7802ce355c29e45bdda9e4a82445473835be9a1dd85fbcb17c83,0xd736cfa56a49ca27e085cded826603091cfb0dc3a28bad8d3fd862c7f3f7ddbd4324e1f3a709d40ac3d8852898b2b3384cc9459d1b0e5c3722e934d144a019c0cd0e93834001683,0x7913133b0b99757f13291ae5a57c53bbe760095950226f58607b4fc96c084a53013a17269fa1fc823c7373097ef11e9d9780062709a660799ed93dc2cca041175c174e4bada8043e8e84908337cfc2f873f8d82,0xc1ef00,0x36345c3a8f0366d8ebeb686d86df286b3d75340fcc8c1e9a6f35bffc49360bd9defc1fd69dfee6a04835abdb7638cd40d313e8338aae4e588e87e73a07fc000b788d00ae39b8b443ca4c06cdb36479de382f552396dc47f6b64330bc290a0681,0x6c46bf7db5e9b67f3b5d98f03ae69740f43483f9f277dc1a3eee217edb12e2f71701a4a36a9ea27a030993a386443e6863bbaaf2539e9c7139682,0x37f600,0x3d84c61ee8fff6928fdb43d84ccc82af733de7bcc15ecd53f7a36026e28caa3992745c176a17c83,0x23cda47dfa705a018b89b84c9bebd148e92c9b6dc37b57a2eea1002e24284,0x2c89ff0097f4acb666687e237ecb12e9ab68e9fd0b2a804ba1f2793d25c546e74ddb2d59a8fa3123aef550b10ffba1797e5d83,0x1085e22e35ebb031ca69b9a9965f9444912afb6f25f4b9847cab1e18c1965d97e1291e2e89a835f27a670359882d89fe63b4d91f882,0xab9702eb2640f8f6a30a3d0d15d9983a698b1d88b9a35a8cc4ebc013ff647d40dd926c8be18882da4b3543c8af141bcac1754da5a6c650e8a1f495c2785281,0x96c0f0aa6bf9baf64f9319ba8d11f8ccba885265f39a57700243bb40f5dbefb2d54a97b375ace30636f7ae08e428b8baf7f4e3c58ccca47ee9d641af42c61f395d5592c5feabac5bc22e125b6ed9e7f01696da21a40d61add8b95bc15dbe98715411a81,0x29d22a875c6e05599e75096cb5a2cf531fdc19f98c40493f9650e8a5d005f85f4611b249c19a9338ac30013b46de22422b972ffc170bfbde3eb46b547e84,0x5a5c17e792f854437f17cd338858ea638ed8c4dac218b655f1f48f154d462257cf84e3276f0894da922c2a603ca4474122aa883,0x302e6a2f4daf451b42e9e6e2cbc3de01edd9842c61eb39541475ea290eccf5e05e31fd5a924c1ab8dbd5539a45abadc156296e9e20b41406f3fb7057bde65a1f51a5340a07e70375be11019d12162783fd647ef705f8538de810d8bdfce81f76ea853dd82d68fe81,0x5b33acf89f82b33bd152a6eadb28da0ea50c81c4d1e32bc5b2e03346fa787363b580080e84,0x1feaa2933b78c19a1d62de4fa7466e9e8d0641aeeaf96f7338ef5d62fdd4e84,0x46ed30b8d281dec93d4a8a4107619d0d045c835d7e22d0bfa1b51a7164a5ffb7c3291cf81df7eb5e1e015c84,0x8894b5cc6ffa086409f26d8825f430eb686c19cf54f071123f7ae16e383ac488858ed7a48778b6fe2ab5a4fe6230ec151bb503026e42bde1840a4d2548dea5a1b78bb45d6b58282,0x116ec573952f7da16e0e2982,0x2d21315642008db8064e82,0xcc7b04fd9483d777b79909a832de284,0x65e20526adca6ce3296cc1e82cd674b970947fdd584692b82345c5a46199644e33cc3aa5b086,0x872a8ae919145e028e35ce5fb2694833ce83,0x73cf5e31b7081,0x1f6a84f4a0d3cc51f2f2c56e84,0xbfbbc72396eebf7fd0de5725671b139c3eb495826f41733680,0x2cf3900809209a02fd1e4984d5985110c0e32c826f383c9fbb1b6bbc6797e84,0x1d79b31d81,0x4741b00,0x1e3a380604981,0x1982207e81,0x400e954e81dfb8682,0xd432772ea19c4220f81,0x112b0122077464dcc61789ea4181,0xd8368ade02e3c6ce83,0x11ee8bb22df17fe384,0x7806de06f07eed0dd365197aa4292688,0x5dbbbac8f900,0xaeebbde81,0x1814c00] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x432 : RangeOK 14 data14 1461 data15 432 480 :=
  rows [0x5976d00,0x6ac71fd81,0xf7af71dc500,0x1ab0e03b81,0x4dcf6c7a000,0xde1330949900,0x3b9c74f398af71683,0x43a6ea9346ac6bde92d42c9f5a1d7c3a52185,0x13b2a18083f12222182,0x18865fe81,0x22fc10697e181,0x229fe4196983d1ae6a96e8e189e26da12f7d1a5452384,0x36e71156c8350ffeadf49d8d6c978a46b15c5ae3fe9e93e184,0x303f91b02df9ab83,0x271b400,0xc772208f8682,0x363b670b81,0x1807fd1af682,0x5a8d100,0x493b60b600,0x14b5ff11400,0x3428a00,0x2015c800,0x3a39e9f181,0x2ff6f5e81,0x16e0600,0x35011ec16b91b681,0x5acf00,0x1a0071ceac4d81eead03861e555ddb516a672100c28e9c550346cc67a183,0x114dae2a8e528c97b04f7bde0f038d8700d92eb1f0bb77d923c6858eff2c8e735ead3d08fd3de7fdd61b72f387f82d98458084fd691ee06c77ae65c6c681,0x8c374119c49fb5e1d2b4113978476f1dac7a025ee87da4bb77f7d627e769e90f7b247f4a0b97fc4a63e64dd0c780ce8b5d9878b4d16381,0xbc6a72038677f1b9ef30355ee34b4618a1cc159e2be5c4b24d1819222db8cab946f3d1a30cbe7a7ba4f49a02b514563918f16e8bb6e37682,0x76a18d95db6ac6318f40a170cf02a85b389c41e63800336053954de3d6ed02d8a117dfc375f20163f70e2dcf381b1cc2fd161c47f6e16dc9a79b9832d23cf0681,0xde6c1626fc768a127109e757bda5304e6c2b6cbc0e20c51493b686,0x77cc2e29099563555765a3866e99d103dc49c0b8ddd886431780ad8cac031225cf3f140e30d90285,0x15484f4108359ce40d56d31bb484,0x1c913b3128bd0e5ea631dc5295f034579c737b883543f7b0951e793523c4df3e06d2dc3dbaf3f4491edb7648dd929683,0xad1b5aff4e3e4ff427505f0dfe413f75124cb97b1da7b8247c3bc8e615d8d622a61b884,0x114a18a054f971c9147a0bbe75c4c604d90285,0x5ba6c157b0995601e9133045d3665cb972419f396c2af04e87644ec07f167c60ab17c38d26d5844b6b48d0487111cdc9489e14b6b2284,0x248cdf80694a822bb138996cc7ed90b806327100bb7a32b2283,0x27d82a8d99dd1a5f245d3882,0x1c18fa84b9b32ab80f3b483,0x35662f1489a48411d2ae9cf64122aeb483,0x373250101fd5fd0f12b68fa08d0e6756f0d1eb7ff39388e932865fb1f8d95a18f084,0x2519e4ce7e8fc96723a28bfc2eb7a5f6a6d872dce98d78888f082,0x10a9cac0630c6b83475ab79e5e0e6c8d9bbe1f1a881db37c6b6de78cbe1a16809255013cbecf34e4ffe021ce640db6a612f943c4970fc0d897b7da931d9e7a29ee6090359439ed3d13abd45b1e707ef83caef401682,0x12bab80070f6cd4374a4703a9f2eb002abf0ae4dc2cc3663427e041b87b2b047488452383] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x480 : RangeOK 14 data14 1461 data15 480 528 :=
  rows [0x248d63a112b00031272b3c2c2a8cf04d70a3adc42a0c2f1d636892a3b52d79ed0b8f2bc7c5d68fbb9705185d9083,0x3cbe880f6b0750c48ba4df374eb53673af960de55ebddf27948f199405cd4be879efda269ddfc3b3a1770da265a66fb186e7cdb6e21bc2b6ec81f03a02a29ed3fe382,0xf01061188ce00784bed07e751e97750c2fabcf3e381,0x24d351d0b484450c1d6f3e3da0a91e00cb857b2823cc26ac045240ec7cd148f0662ee16d584968d268f8e86a31807779e20a9e5a7b1f59682,0x3dcb0265c9e841c7f385dd38059f787682,0xbe7717b0edbfeddb8dea4675310dc77ca757b1a2a607f68148be10c0dc36b4d41d2267748cdbce8fdb03cb620ffb62935d61a4a064066c99a82,0x234f84dea6ea7c1ddd5b1e250236aa0f082,0xaf59e2e8cd0d274239ab936223d22929dd0b6d5c14fcb4b0b294503cf1211ece383,0xdb94306b2bd7f720851515e0d5dd93fa48325866be92e223d477400e0a947c7e76621594f7981fe3245843adcc5d835d4e384,0xab544fbd6647ae9d6e1f222461b18d3fc163b261b4920a8261c1c2549759bfee0b4cd02babecf2797887841107497e3b79230920f2e12895eaae4b8c537116385d7ac2d8a3c6708d6a3ef901b5cae059b8a8e1dba07493db7f082,0x11dca72a58da5cf31f3072121f307fb95e29597d8ed2f49995b34aa7e731ee0d69b5f0a8ab7a0b7285239deeb8a16583,0xeee4c3379f9695b31685e26bd37b59b21f082,0x1f9372012d824237ab018b0859d866223dbe19dff64a937bc025f681,0xbd8c395502a2d49b5aff062bc66eb57836a98e6f5a0863fee341f09b2a879d8d731b073e2e2d6d1826c902844ff6c6686ba8b390b6c2c209dc1fcf082,0x38b9cb19c84805e6f53381fd755025e2b343bb0d7dde7c3153d0e2f761dcd8bff83,0x68042fc83163773d7ec0b94324e386981d48a15e5d5bbb23a3caa12fb6ccb6798203fd69a8822327f3e1b4a3cf02012c520e76749cd19a5cd15ddae6585f3ed82,0xaa4c42d154b9a439f10a004262fe6dd3ec68693139c4e9c0105d8fa8f7cd22b5f7f39f5f83,0x508a0de61722cd446f9221a132ccf2621c5957459a288d526e4b10a6940003b7f02985ff7e329154ec2d73682,0x81cc7f7cd8a382b5bea5930bc006da811a9a2e1e96f16f140361f14efc59b1ce6d157722f51aa65ce415f1f120381dfc16bbf781,0x1eda4cf8e2c31f08520e8309ae07b8e3f687b1d5a93042c594374655c6c17023a0a67c10dc8b87a4ef99419b82,0x114dcae3b74a83b1d6cff1eafc012f2f77cbb16fb528fac887ffdb83,0x3abb85a982c4750e4d41097ac1e9618d0b681,0x872c57fca31f90c087aa4bf20297197f8c2d9fdc7d6cbf81,0x9851e504a67ac03ca897a9d13ac1e2dde9a24812aec9ef1de5ad4ac243d87f7296d534055284905423883a9786dc25cdca9cfe34b4f8d8cefcdca1f0f14dbd81cbe1051ee0d624b768c9e318e1f9ba3abc9c382,0x123bb946839f78038cef4d64b684f5e5421bb1f19db33a04cb4b4fab7cb5752d3e749949a1558856e15795b5bca4c0b8001e3918e9c1cfb2575dba0811e3a7c4deae9f682,0x10a3c38db4a2c2ca3d2e6db7acc3196af2c6650e2248c1a2905e25090d3dca8ae71b048465f6631356045c27c092a1b7bee7dc073e4bc59213cff6f53bfddefb22de28cb7fabca566878cbc176c7182,0x496bb10e20b9e103f70dbd64a4d04bd000fd0ac9d07b005bf5cdaaf67838a94c810a1b82,0x3794db36b7ff6aa5d9c2ea453a681,0x7074d295bc5aa9fb922818441f4a53e56fd7c6f76a2da1c3d4f91ab2489ccc2b846771c378b28208af26439bd8469b8b3c3e0ccff251a12bf5f0ae3d69de76a5594fdcb91fc5998e81,0x74bc800,0x2c98e9393f9ea381,0xa60d6bd81,0x5500c4c8966727e49e3901ead75ed8e618c00335dc3c5fe3f94bf6ab59a23cc3a59afb33719737ed0b65558adb59338bb0aa8bdca26335c1117d0f97e29b653fe9129b6c6c104d75ea8d81,0xc127268f98cd26604d9b452efe301cf9c506b1651c014b55323b11a555dcd6a93644229e9ac6a27556e20da9c6d3f85,0x135fb79bc6f6b9164ebafbdadf85120aeb64e745e720d36566a6829dd34de39a1631a74c61bf968e7a32d75583,0x691c46398ca5da7df1a878815ece2ad7aed6db799116e19bf4c4a90f49684,0x25f57f7ad02c2cc9c9ec45aedcb8f2d67c480bc20766ae07c9376afef3c6795f84,0x20daaf86260bef9b1415acb9781c00d16334a36a0525f334ff1a3a963225e5bf3474fe54133205aa67b24327e98e59543a2f0bf8b3b0f8859cd79772c2ad34b321681,0x7baa7da1e2691d7cc152c69a5833a91c78164cca3e17c84,0x701c599d87f63fe5190374ca725c8663aeb7a8730f47d1e87b5492494f1d06383,0x1111b74d9bf594e7a046216d2eb5e3dc25da8ec5b3df5f5fd0442487ec3f868eaa26b0262e39a57fbcc2e9c345653d2a04244adb14da5a54f24c2fef7d31f08fa2000aac7251ece83,0x3d738d9c2cbc1554355f2c6fc9f1815038b0cee8942dfd3fb0bc0cb232282,0x3d7e96420d48904a59a44acf5e3ad353202a4d165269f083,0xb861ee1d6369c56a6416d96740c6f1e1221e83,0x5bbc396085c90176c39ad884df8fd943326531b24d13ae386,0x1a905542cfbc8b1ba08b22ea5c29063ebd38429ebb24392cfd87a44e4744c344e566eae23f2c3c54a522f634b997cd8822f83987,0x24cfe6e0e858cb7b209fba22990ff058bbcab550c84ca674db33246a396186,0x144d7bf33be79417390bfcb2011f1e7576f6701dd1d62da440cabb1c799a935f70607ab0b158af80df8521b4fe2d93431d1331c4c10c622f2dbeb2d16233ff7fffc29c977e81524c3ac48ee7b4f7405bfa404c10455eca2282] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x528 : RangeOK 14 data14 1461 data15 528 576 :=
  rows [0x169a5db9f42fb8176f35167681e88ce90543fb8ddefc8d1d7414fafac578378c42e1dd8b0d081b6aa63a54ff67b46ad14704eda7f00875f0ea9f4d7f46f3d82,0x1ec84e94fa5e11fc1c8bf001f4084e5e89b939208090b7a3fb22d6cd028162f1cdd200faa9e3befb8d284e12e5403846f95f102d9bbe8abdd83,0x890839bbbf8210a574070344a9db768ff2239dd9f6e71bb269af95c628cfe82,0x12e9800bff5f7f214f87fca90fb8170822b8899b798fdf01bb749cb0b76aab5024a49f160e114ab85,0x19e091b83750712fe1d759c08eb1b940163f3642b860dce6eb67f82cbc9301cfd5a8ff64078f1568525f9fa3060e1aeee856ca8667cf54d6273cfe85,0x626cb27d54d7f58e507af8ad4cbee572bbb6db2980047620e3d6899c802b084,0x63d2662a1d40e49e8801d0bee93509d349e183f34727a3465a61a7631792283c973b13b3b314b206d9d789db953bb18a37432f148dd9c8d575fdc25fdcf5516e04fa0ba285,0xe5cc7d025657444bdf3da58ff0703148f722fc7f3e17d33343a5611c9397e1903777bff2761d2da6de0f4e85,0x1339b22ee75de21d574f07ff2baf5d57b73ca8698dc89,0x8569cc50d8c55387cc1544c10a1b684,0x1dceb0d2f81,0x3f2849c5085e135e3482,0x4149f6b930acad9b683,0x4b904000acad3861d18d8ac84,0xb8fb0f0e4545565e6e8e9161162a20368bf8993401111a7f9b96a1c8d96ac86,0xddd8632bf9bcec563482,0x1c0119d33c7977f8e3c212a8d32846b1ec88243ec8f0452201c86,0xb44246fe1c41b5ed9ced7b83d39c5bccd8f56cf04bb683,0x37bc78e64adddb7665fc943ccf5ccfbe6d979e6942d8dbeced9fc85,0xae320e83adc18837c13b435175a7388ea6009c31ca31b0fcf6151d3884bbfb86ced64baa66a4f0c6c4147e31b932c9c45c85,0x87158e74b3f26345fcf0d11493e17a574aa74efb7387682,0x172dbe78631351fda229f817485b484,0x1b51f361d98ce78ab71fc83,0x82e8eedc7ccb2760765fa850635fb483,0x2755f18d7cc65993fa7ec4ca8db8398ae7b0822bfaf07ff2eea3ac2c93ce59c22e5d6741b0ec7c7ed1cc3fa870cdff6ebb830d2f8362976d0c82272337ac0ccc86c06b9b8d17eba43e77a10290e3d052fa15841a8ae70190279954c7a71f8b9f78e3d88a3daad23683,0x788c906fc01151dc8fd9bf41243c730c69f8967568031f24e717609d57a0112f8f588bbcb89c06d48bf9eee7783656111ffe1a84,0x4e884b09eb9ec2d469fadd047d1df8d7fc965084,0x37388a1a4d46632b1f8254be0a44c91f15c64979fc85,0x30c2741382b0730dfab3bb0c4e611963664bf3782fb1bfd35c43958f563584,0x5468d37541c5ca5dcb77b6f8e3bcb6a241684,0x1a2c9ac1bad9f5e11e2afc8150dcec24b5ba4c45a7a9424b75d4f05266029f01e1d88d5450acd155e1eb1f758f115986,0x27c41db529b1f8db1b685,0x4fc03adf7db16513e83,0x1d34f61e51ce53682,0xf6cbf70424dae60c69b683,0x98b6ce69ae359b683,0x8de73d5a6dec416db5ccb483,0x19e27be4e8ac188eaa86c051b684,0x1bb659053482,0x3d236e4bb00,0x1ea3121951f1f3482,0x53f2ea47000,0x3f5944ff94dc28070cd671deabcb391bd9f84,0x1d5d742fc001e45ffb684,0x1445bf4feca0f1081b541e0a48031ce1649c3683,0x157e986775b5ad99316e972b683,0x18f6b61bb6d133482,0x15fcc7e0e8c595082] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x576 : RangeOK 14 data14 1461 data15 576 624 :=
  rows [0x16a36079b36180,0x8946ae5bd0476e938a6f75e661e948848ee9efe519183c8db484,0x15e045ddcfb57bedd8ae84,0x230f8d014ded5f355c84e83,0x6b50c8ea4010d92b82,0x3a52ef23e862734682,0x3e04aee62bc081,0xa79c720df93b13607e6bbec865ad0c40a71c886eda3cb004b3a45fddb989d108784,0x58d58d46333ed2283,0x2ab00c842048eee9b521e516807bc0770d4ba098d90aa3ede06303c1260f2662b58b3e2b61e303b01d900fca54c904aebaaa1c8ed0383,0x1cdab3cca4411fe37f91b3b195e9de966234b83,0x7082394f6c1ed3f7d217aa9094189c7a2c8ea3d79c81cac3b9984,0x11ccfc8d45115485a6837ad8023a81fa22a2f00115f1b73421d8e9feca3498639a0044241dce226f1183,0x333389960db45a63340eb09e398c0e10a345600ad55b628721e74b1a8db9c405919a11c71c5779ad48f76a88c3ab716bb12ae2d747f2285,0x5e244b1c3951e748a968fc51289d284,0xc81fd27d0e52b2f82,0x390361422f680451883,0x125deaf13cb1d81,0x4212c5c7726b6ca6080821b083,0x1169db081f08b987147c6dcb82b473c1d1dd5f9c74694dd261caf3db62041f7b5ba1dc6fd04b8b2f84,0x9c0a50f2e22ccfed107e80f84,0x152d3dbdc66fefdbf52c6e6f7b282,0xacfeb8b48cf809221bb0e461bc1343720e262e1315b83,0x262f2bcedc218c7c96e2272836c6945b1cecdb135876531e86,0xdb0d42ccc753cb3a66ed0cadd697cbdd5b882,0x2019fba7fa9e836281e71efaf270d266cdd83,0x677200c126cc4478945e65703965f63287946d6759e14bb6aa2b057b64ccb741f552e237653b286,0x11ba5d84af27896af0b4433282,0xae14fd57046d0e96d0009af2a7983,0x43c2e2d24bfe04d1504b7974a2bee1cc413f8ce81b8e5de0bb483,0x5bf8af45b0dce7353b4b19c75a716f35cc96cc06a23b1f39934189ec5d11d62b86b64c22c50340ed47848bb72ada3cb064619b4af5aa8d139445e5d64f45eb760f7910585fa359f198b53011e421a8c3a56ca6235cadee9b933e49682,0x13330bf5ba6c06efb8ea02fe3082,0x111ea808df8d65d1dcd49d96578597c1f569138c080c1c93aa1b802274c4fda23a7d1fbb4a2982e80073965084,0xf86e873cc21f19e31b0ca32d77a72bccd38fb6c5dd704cfe84,0x63acd5992ea06889988de2e5b004dc64ba94c274f52f2798e54730d6440fed1886,0xeee14cf633e90e0d804ed7e6bfecc7d8c35ece3a2ce0bde6868832ddb14c586,0xe99ffb6fe8cd8f1bf6ea805ef9acf219c3111bc9ec0a07fa8104573a5a9180a146ad4aa9bb49dfdc8c826b04f47ee385520f3f4c1279e81142f20a1f9bd50f75a2e86,0x6be8a73b232b71445b8abcecc150ab54557329bb56f95885,0x14d772e83c00d696a7d38ce4598987ed95885,0x18f12ff380e87b888dadb40606bdb55ec456349cbd86a6d95885,0x196ba6a8c5d581a8749a7e042dfacd421bf53a85648d49a16d413ec4c79f4289,0x8befd92f0098597cf299c42ea37bb41be9f9c3de37f91158f724eb5efe17672bc2a85af9cd2d048a44f89,0x3513ef2cfdd4b6dec85,0x369ae64aacd32ccad3a84,0x389ef3e1d81,0x490d271dc535f2d53a83,0xef3045b14ed3082,0x6acbe6b35f421e78f3082] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x624 : RangeOK 14 data14 1461 data15 624 672 :=
  rows [0x1582f5796011e612521e1c05b085,0x438b5e4e1f940b473082,0xa1bf40f634eee5a9682,0x8ff54ce2322bd37fd92a4a1cac8c89e59683,0x16be94c5493eb6d98d21bfd24618462a747ed9e27dce49bb02cc286,0x3080ef8122b41ac855035900993c594c2be8a91b083,0x32513b25e189c771c0cf9cd57aaa213386c9f53d9142dc1cd1876c971e8600d1d139b0cbb9de804b68eb1de2eb1372dea52ac03fa879c683,0x13807d7660ac0fa6a500f35ed5a1da6742d8f7a5cf45b13839fb12d1003817dcbe34a55957063c044b5f8e184,0xd084b05b81,0x620b884e781,0x364f6b2708163082,0x7b4ff2fa5c12f1283,0x1cf747e04a8f8aca1ccfe256074ef4002b4a1779aa3318aaf84,0xba7dddcdca0f0be9101f216b761ede15aaf20cf78cf432dbc349d108a7e3af7c9d0fddb4c5585b4b33b562181e4137f8729cc69dc36662e2465b83350c129204dc4f5b8cbd26f95884,0x163b8d0935cd372c8e48e0d42f992bf7a5d900a9f83,0x557441b9e7b2811d3036a24933026ff7e66cfc6e18a3d0bc1eb2b795261804398125e87ea32c61a243c2083f2e1d72661961823ec836ae9c28d428b84,0x91ac1caa683d475e5d02045544c29986726c3a5f31312c2e9ef5cd946ca9429222b7be5f3b59852993883,0x184416b74dcb596accb12e97eb0a39c533d808ac25b484,0x15d416016ac85d080ab36216bb2b1437f60e46ba35d43504c585,0x350e973c6e680a3f5bfaa059aa279cce7253d660f012e6bd96b414e6135adc8ab16c90e587edab3cfb44d5d2e48eb07764c051645f496d1a7ea1c9a075bf97a86,0x1bcae06c69ac7908ff9b70c9819e30fec45c9528018aa68adf4edc33352b95858cdea21c47f336c2f96f639b83d0bc7091aedd7c91ab006ea2e8f19998d68fc15b00caa12c70eb65180292a83cb0cda37efcbdc5e5b7db689391c4e5efb93883,0x252f833eadbf0d3df7012dfbad0ebad90cba7298d3fdfb10d72fcc7106de80f23fe07d4e6bbaf1222a0c8bf0776b1a7d3026c8c7eea54bfe7b62713ce612ef0ce8af2c46f17bb300836905bb9ff86d80de0ad7810bb55aa38328fcb15f60600bf8683,0x2551826ae8fbf4f3edc8b6ed32038e6b7b9f67bc7ead9a83,0x4a6644461fc9f5c2d8d3968ebb46a308cb1db62e44ded21f63e5142f814a002876a7734b2b059500979a01b1eec4120b23d118c032234f02bf6c64e5a8f088b9bc83,0x1b66023d710813657c671e6c3599f78995bff38e1dd40202fb2123481e5eea683a9302740364a0c5d7cd346972b2846eaecf8685,0x543187a61fd0abe74bab63af1d312a398e61be520af2455b9fda99f28256786abc7f238e70de3e4e25752126b3251d1ca83a286,0x1195b8de2cadc285c1a1cb2055d95726e7e6de46c1b4289,0x3cea302f72d207752def7d421061575612e286,0x2ebe9c98b605334718ea7a12e1d21b5f6b6020e75dec964dd6ffebc46bb8b2523255a3fe02cc7512db486,0x1da5ec90139d1788fd260d6fbf083,0x4a2d075d1d46aabb083,0x16d98a7396860dec06b55e7840c5f084,0x948947ad60fad1647004af4585,0x1479aa23e52c5048fa14cb1d804e3e8ba198f95545f23330a1dfe34f6fcb2dacfdc9b48304e4c9e819d415497953343886,0x91cedd3cbc44337d584492bb3883,0x10b091b5b578fbcfcd523a9b63fff423b9c5fbf788d2b65c95d167eff0fa13d523039c864d5ef08b358d783cb6baf9900386,0x8548b2b7a6e13534b1a790eedfb28be3835d835e00219522dd05189,0x3053659cbfa3a19c1e95b285,0x35678dc13adf538ccd3a84,0x17348d6e1d69e362e43f084,0x397a58adb1e3ed20cf30cfb284,0x5c372aca7f268c85ec780015afd88cda456edcd3f87,0x651404ce2cc4fa5c89ca08d56a53ff0fc7dcdb289,0x554b47888a2c48d27cb6db085,0x1848bde9c5c0c559b9641f3b088,0x8fb3ed9af3f66e3c54e73f085,0x2dc46e79f9051cda82,0x6e32438c76ece73f085] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x672 : RangeOK 14 data14 1461 data15 672 720 :=
  rows [0x5792d86136849e93935fb73f085,0xf11e18956e314994fb284,0xf41ebcf494fb1ae458a048d3bb487,0xd38800,0x1c2160c96d1b4ee0b32385,0x10685f4de4984f2bec85,0x12daf0981,0x53c94813d1b0e3082,0xbaa2e792d53a83,0x108dafdeb9ce6c53a83,0x5134d8ddb01634db283,0x11e80345e5c3a5db283,0x1024d358c61924db283,0x19f58e6e5ea694ae8b083,0x7e7b2d0ea92411403082,0x2edacf62e024d31ccf099db084,0x891dcb75281c130cfb284,0x7d5a0af7d30e066bf083,0x607ed1696d68987cedb6bf083,0x1fb498a4851d37301fa70aab3b085,0x1dab33d2cede476bebf7023f085,0x7ba044bb8a6cd47145e504d4d3bb488,0xc041000,0x76443dcc84286353e3082,0x3c51f564d100,0x2d2b402a153d04db283,0x1e3a3451900,0x3e82dccf884e0d48d80dcf9e302f377a954398bbe14c409614533d5da05c2d968aef4c789,0x14e4be08c91fb71678af03f23cfe5c9ac1f29d0130b3e0bc420bf36aa2c54f4b1db63c50df74d9d0d0bccd79ce80a56ad259b0ae76416ebe3749e6f00773c86,0xdf64a855f02bbfcaa917f9f611c826caf8dd4d05f7647cf2e69d39ac132305fead94289f203cf4b3f155c66d48f1285,0x1802e35f1b257b0d74c780d25dbbe9dced052d3a3f180433685,0x3db57a9608f7d6a86b9a1f40202643874eafdcb73f41f7951397ad6fbe719074c389a9b811e9f2b5c929e0b1d85,0x346dbb66d6665883bfdac74082a6aeba3cb1d44e385,0x15161e58da3137c3bb228469bdf68b8fbc4ebeebc05b6fd41e2ec8826b1429c61251bea9737262e7881cd95ade72976d91bc1a02c690cf7e8a2f2fcdbb5b133f754208138fd596cb163f6c6595bfe39c48ccc31b09a7165462c86,0x11bdd596942e8f81f7ecbad3be83a04ce44cae1aa508bb89f004e4ed7bb00a7b499d06b6732319fbf992aa132b74fb289,0x53380,0x160d919ddd55a56a74e1fe64b2385,0x20fb3800ffeca662bc95b3347d28cca61662b54fa289,0x338d94b2863eda862dcb7be0399ddf1207ac785,0x10170453d369077cdaa5ca3847968372e8c64777b086,0x196e314dfbc0c792b84f0b339c64e2b273823ada6ca2790c2fd3a27d421405b086,0x26d2634d14f1d4aec70eb69b86addba37ed3a2e8fb62130ed7495ab4ab55728dbe8223ec31bc1d261c4387,0x41906bad449a4e08fccfbc7473f6dc74a544426444d0745d25fa5cfc8716c0a055974f0314c440ee879ffc66193fc2e683f87,0xedbe14e5aa6e1b35948bfba5ac6c24025bbd4bc0b3785,0x4640be79a8648187da28d159bf6f352b10dc2644bd276cfbb44b354256b4a5f8153e9c0be6587,0x26d0c84cfda6c459a33a3c407fafdb2bc866c1169a2bbdb21d2379362092839e86,0x2c7873906a8ac6dcb856bd9702df0bd525265237853f3790595a5b8bf72cb0c034e2fe9c659ca2d17a67460b64e6e26504ce387,0x530f8e528b4b06e079ed1f3f6db73e8c6fe1127ae40aec29170657984421cba6ec914cbbddf5f81ed6c7495d0abaa968a6b91bc89] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r14x720 : RangeOK 14 data14 1461 data15 720 728 :=
  rows [0x83d8766089f12b4b1233c3872c93e485bad69d4ddab167e281142d7cd0e4f8ccbee1b9a813689,0xbdd304282ad1f3de650952ad2992a4f5f99083b889,0xb865a6db80965c667de931b097c514103dcc5f0af6d6cdf1040743e6af3b25ad1e28fdf7c0788a9d9f3645de8d3a89,0x118135c5ed5480534342e9fa9378892dbb4bcb143e9ea4134cfba7a75f54fbc8c,0x7ef9bb3b69693d6e5eb5c2d5bf49736f4546fcc8009a22c8d4e295389,0x2f6255c1683671a054cc990ac0452d7c2bfe168bb25b6d3a89,0x2ee7cbbd62c3e94d41c69e9a83b889,0x155d5fcb7263c943469cfbfc90d901dab4a31bc87fd7810ab74ff154038c] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x0 : RangeOK 15 data15 1716 data16 0 48 :=
  rows [0x2daa100,0x2f734890183156a0f3130da2d5faa84,0x2793cc9894ddc1415382,0x49fa88f2a0859c826856d7cb904085,0x401b441f3c67d34dd0a81,0x2d927bc1d9b2af2cbe824ee07d45266bda2427a25b928acfe154f6a416c187,0xa99824480,0x1958058079a14591ebd3c581,0xb12aed3400,0x80ff64919041c567659d68883,0x138e566ed72709e9e03884b3ff4dc84,0x78f552fe99a9785a2015c9b282,0x1e928ac2520b07b8c8a3c855d89fbafe9482,0x1ace5fdb3ba905f5598581,0x29d549232a2c8374a10210eb7553614ba8e356e692b8e82f48a0580,0x1efa23d2739212e3781,0x54857d2e620442e00fd7f80,0x2e2e2c245c67800,0x92eda13ddc96cf032326cc40fce9dab6581,0xc640b3e7e7bf8ca00240cdc1ca13634b424582,0x4ec048cc3d2a81c9581,0x13c62cabcf679ee27181,0x8ae532109155db8a7736efa2d471482,0x22461ce46175f4382,0xc0f482849187cceaf81,0x3b3f4908d17f14efcd0e591cf59a0f448db1f81,0x534e76c9cf873e8381eadd6da1f5ab8e750195b042802e6280,0x8a41799acce5b73b5100,0x16d3a0bb21ae058370b34547e87183f773ad4088284faf244de80,0xc62105e0916e32304a125dfe42ec3da7a7df6bead9def9dab043f4080,0x9479c2d4d19c15b1a81,0x279fb73ce3e781,0x700d3f49cf050284172050781,0x2828ab4af8671496ea953dd2600,0x13500664028b5695575a8a4581,0xb3d1b3a1c9ef747181,0xaa07bd8046c381,0x23252afb6a3fcf81,0x7cf7afd87197154a1983,0xb74ffc95500,0x1226c1b7d50e9ad48159464583,0x2934928848c5aa866dbde1500,0x1ac65a081e5de24001dd251dcaec5581,0x43a0a5d4c46638f5416cc7ba00,0x5448cdee54a15251057880,0x69aeb2e31353944dd5269900,0x14b9f480df0a06d2982,0x3327c199eaf6d169481] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x48 : RangeOK 15 data15 1716 data16 48 96 :=
  rows [0x502c8d7edf423398d037981,0x2555398b4629c2e8ed9b72ec73d00,0xe0a02e0f337fd54381,0x8a97ee7fd00,0x1cfb3880fac09a41182200,0x33c8ef5b6d1502994dd49b4c30c03419c5e76bd80,0x5c8ceb1d00,0x328062108c3c9e1b381,0x223e0d2babef4a00,0x11be1de30aff6cf94aa996ecf87a5e9fd335b038f174525980,0x536fe3a35c1fb118c86c4483880,0x1d2d84a77ea42663432900,0x26ee70fb34c71300,0x4b5cea3567cc977f6900,0xc92e54eee221e48b43c828200,0x153bf1af16d2e71f678a8fcb52693fee8180,0x9e3a91d91a388c91df1eda00,0x97f11d9d0f0ab292fc09982,0xa511a59ec68479a00c79068f83516ca8454792d3693e5dcb43224ad8500,0xfd3229af5624b97ac229a23fef85678e669c80,0x81a642fc548cc96543769c2bfb00,0x605bd1f8a13ea9b2581,0x2c8a68c3d60e29459c00,0x126bc56f53a0981,0xc3018303509b6900,0x477dbdc8702ca8c9616f64eb2a00,0x1ebd0e661217bfaf2381,0xe866e14f02708e7c7b000,0x175ea5a77e94785af81,0x6167f10eb9dcd200,0x6603662d0b388a6d614cdf81,0x795177aff64868524cb00,0x1251d5f351a1fde389831c941cbb00,0xb062c82e304b192a0bd54200,0xb1f4cf8689874487e394030ecd633fec951d8e00,0x42af51ba0323200,0xe233ea22eebe8d00,0x6535dc7ec00,0x9da37804463b461f7a00,0xf630c7b4713bb200,0xbe1417ef78c66665d00,0x90f8779ba54ab900,0x19627e9c0b26e9900,0x1615e96c2bf039800,0x15ad1f681d58669563a2d3a07ba47d428581,0xe7488d6f30f99715fcfcbcd80,0x2ae70e39b2a0fa502353e533da5f9a149b4fdcdd81,0x9318bb2717f0d4ee1023782] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x96 : RangeOK 15 data15 1716 data16 96 144 :=
  rows [0x1ebe72ba3e68ff7e4c30c028afc500,0x30cfe45dceae7ecce14f2ba610381,0x2837449a6f2393417f6b5b7f640dabbe4c60e5eab69d20581,0x17e2d6ed88f8129f1de2d200,0x8f8099e9f2ba151bca518e83c881fbdaeed820b3a0509bc54bb82,0xff90f4fbfc954d8381,0x17a2b036a15b81,0x318439f1a0bcbe29946338a7873321046f0a866999a6582,0xcf95768f3602d039922f0400,0x30b97cc5a359fb9c0a158babeb398ae1587d630320a0e8400,0x30e8a858e4d0ca65ab9d77f70b0bcc6baf381,0x63b380b47246f78d4654c42e92378ba1d73e069cd2bd0d83,0x2249cb6604f7bc06581,0x1604b95626a636740c3f783,0x12f7418974d7b00694412d4c4860d6281,0x3b2354dfb2a3d8bbf9071c9155756d1784,0x11e6c23bbe4dc2cb5c00d5dfbe7a92aeb820382f3b138a9308cb378a33c9ef85e38d2c8d14d382,0x1a03b2bcfcd512d02b66ab764a09b662b83,0xebd5323465eaccf566182b83,0x5194a07db2ac0de23cdb86ce5270692a27f2a91d81,0x20f8cea7d1885ae53ea38014f6e58f332a5ca10bb3128de288fbeb59cfb3382,0x1ab777a8b88940133be488f8b0ae4622eda0c0faebbb8448ed1fc12365dd2c0cc73f4c42812d1f75fc5be1fbd01c669644d300e58da237f7a16583,0x474011826318e6341053013d07210926206d00,0x5c56ebded2d3900,0x64da32b9b62a140a217d27cb47441c9582fe281,0x382d076e4b74c899238a72331cf64c9169d80,0x68562742206f426882,0x2705a54f02181,0x1e955e5fd7adc0200,0x52dab371a0d87200,0x1f0264a9ce271c00,0x9bfb2d659a70200,0x293bb6545875db81,0x1abbebc14462b81,0x10f46d810f600,0xa19400a17d828c227af81,0x17287707dddaa5679aed3181,0x292765ec523a66b56e84b82,0x348effc98e9d96d6f400,0x17077687acaf2f949c0f5eef4000,0x1c74e369bdcded900,0xd02cf3ded979e7ec72a364218303247710780,0xe0603541be8502c044ef93b1209b68bb78dbea2d01c1d300ade780,0x9546b9856e8d81e03b00,0x80dc2adde1cee3d9f81,0x1480cc0758155b600,0x4e53be1e718740fd381,0xb7e167eb00] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x144 : RangeOK 15 data15 1716 data16 144 192 :=
  rows [0x35f6acdc0bb3b200,0x2d95b3c650e29cc5c0318bb4f645f81,0xe486df381,0x69aefc11b7a71109da11dd380,0x850db3619e35d4bd7e0a884,0x51324d70bd23e18bcc83,0x43759dcabe35fb54d8b24462e6b581,0x1bb61fbcf2ef781682adecec12980,0x2826a7f09899f81,0x35e859617352d266b35680,0x16966e663feb08ec7d81,0x2f3b09f1c19ab81,0x1080e0fc67115e500,0x7da91b1b69a3cafd0a00,0x26511cc29b858e2a856b24a00,0x30178b9fee8be28a181,0x1b1ca391555d7300,0x24a20ec74bfef33a749574de473d00,0x19ceef3df221f6900,0xd2e1c8d7ae3d900,0x6f967333ed53efe79bbc3892b50763e1e71fd900,0xa23234786b7b8b7d24d25928cb81,0x52c405412559f2865281,0x16029a45dc4f6f87540688e500,0x68fc02f3ddbb819e7357dcb54382,0xcd69b60dd080eebd756708900,0x6892c05c56a835d646a400,0x41f4234de65e4496de7982,0x4bb3d28677f84fdd1f300,0x8cf85832734a2aa5bcb33aa8e81,0x13b68a2c006fc4b131b00,0x83324fb562b811d2c09319100,0xfade6598fcb8f2fb512065282,0xadda97c47ec2ec4ef12d2f2897d56f29c46facd5bc5ef18b6a5581,0x1bba631b379e8eb33700,0x1ce1468695de870142a27a6b3ab90400,0x14014f7477bf61cfb48d18f902e77d6304b4b633f380,0x20d474aaead72b57a14fc492a8d98bad0c11cb9423816cdece84528a64e5ffa48a45ad680,0x93e2c330fd03a069ca880,0x1f0cf2ec3388909853900,0x7d412b3c296c1913ea4454aa19bbba5f61039f9af23e86124d5e6780,0x755362f06206e0072a00,0x5662d217000,0x86908ca2d00,0x2923903442487200,0x1cfda3b4607d0ae9181,0x6f510adde49d545ec900,0x12ae7b78abe7a04ea25d93e9765b4d81] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x192 : RangeOK 15 data15 1716 data16 192 240 :=
  rows [0x1096365f4bc924f85c796a7e3a94f211b9090f71a57b293712ccf0d6abf1df56cf949a2fbcc4b80,0x30c2230f015a0ab53ba40dd7f903742547ad8befdd2c63f812b6031d37aefcbb672b27ef05830a3900,0xe39f9c7a5de1562ef705738e19029d2a638070136a7300,0x13e5f6bf5335bca9b0439f8cadeb19a006a68030ab26651685a971ced347b926247cd900,0x47baf633011b2d052332fb05398e28381,0x137b8f44505c2900,0x1b4c82696bd397731b300,0x4ec20b63da6143135005b8b2700,0xe8a61df05c4b5bdd1900,0xa1718632fe357642fc19a304efdfb480,0x1fb8f75b2a99682fca425e201d85c8ca9389073280,0xa667b87232f9800,0x9591e187e2435b9651911efb0980809a3181,0x2ca61dac8db414178a8e406e348e14c8507c081581,0x1526a76b1ba95c42a820a01900,0x44a05207808dea00,0xbe3aeefde213b2ebc998255a381,0x475d57b102a4be688900,0x33fcb3931f7b0b915086a7a9503a0cf3a45d25fac03b781,0x11711e0ff152225a3a5f99ea28581,0x2ea4a481b00,0x709fec72561a74ef1677f07881,0xd41c5ca02d5b681ea8ac1f83815b1c1443173616db1b953c079a68729c81,0x128677763d231b157f49838382e20c587850d542fc012bd8fff2ecbd04621c81,0x181ecbcacd60416add97759a82,0x2f54058fb8916b90402503b47346b1b0fcd53522cc7314a95e58d836d7f990730e77d3edf15b2ac7d1a79a800,0x579a4343619743053b9344667651105307582,0x181bb7036f73348e44749ce9e39d68faeb3a6581,0x1f60f8aceb787a9750c41fa7d557d746781,0xf27c9c41f3f974dd881,0x15212fec3783300,0xad33568614b4773f78408a81,0x3916717548f781,0x25ecd7a407b3c69d4432b83,0x55ac051ab662ad0d82,0xb6f435ab6aa5eb84094e7d6fcac4a8b43d3600,0x1e0b745f34f3b7bbbfd328020b96d0bbf5463ec4b3d19181,0x1227dca623a8d4996b258e6938c3f06fec533101482c5a8e6aa43000,0x222418a7d0847fedeb7998d33b1fa9225d15ba2756efb409a4938d700,0xd00b2e349f6dca9fd2c35900,0xe87e22e648aa71876f153e7fd848a00,0x288c55e5b0b86d529f5fffb30fb4244fcba81,0x13668b98c5af678d82,0x64a968118fcf7acc0df1abd3325cd81,0x278126c6600,0x6e0b1af23ffb7f7af255696a0c14a1bb5385,0xacf783d236fbceb2a9a13777179cab72c9759e26e8d6ea10dea03cbbcbf199e9ec8e1a7faddd1d9d6cede477542382,0x4334db0c33b51252291edabc91e83a9420c18beb4ca2970383] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x240 : RangeOK 15 data15 1716 data16 240 288 :=
  rows [0x15e9aec8f69c19a13ee4899ce2472746d104e4eedecc83,0x185918c881c29eea9e242ffc954a48c902cdf59aea38f9c51fac22536abd24eaa34da97efad51d410f10c066609043f5b16802ed984,0x467a5cb22119e1ccbfb8a68e4ece885,0x530bb21f151b738186a5f4e1783,0x1e21be18f8ab3dddfb6ed2471841a7a09581,0x83160dc75d681b98b360f74b70160767582,0x505e3148c3fd8a52a33c7139f8d29ffed00,0x541cf703367083af198791dec91ceb08081,0x6da78e1b7bd458d809322cdb3f4a1b86d62a881,0x70c4594b6c48c4a0943571fb282,0x3f57784d9814a8ea1a8215ef383,0x38fa8af17298a32d906cbe581,0x13f42fb6a1b25c86e457d8d39fac381,0x284666a276586d88485581,0x2e9e65b69e27eca79e83881,0x65825e2bf9870981,0x2a6ae6bcc96cd4981c79a81,0xb776f7996065eb5b5e88f183,0x2a3ea5e350329771d3382,0x1a62f087f718b784d18b12b1fb1d08900,0x97e68d6c328d5025d55108014ed0a1a3182,0xbe90386b69dcb72a17dd91bc0b7f0a6b4d81,0xf6dc826c240ea0135b5783,0x2536e7ceb700,0xbb79affc1001eb302b81,0x7ad16e9788075416743f513c3c085,0x7b1847de583a1d926900b1f06c82,0x756a1061f317960d172df181,0xe992b67200,0x6d857dc696400,0x1ce641fe5ba0100eecc981,0x83949d6fd6581,0xcde01e5d5f5bad582,0x1f77493dea049f66fde182,0x292d3a12328d7ecd82,0xb5820a1c283782,0x95a1ed3c8a35fa2efa852f53f4b1e07717d58584981,0x1484f4fe1cbca675a18373400,0x570283b03f94fcb4fb8b3139781,0xcb86c6ff2ebb520a84271cd2f81,0x26189a9d271c250a99797b2a0f22cae59900,0x5ff6bf6ec45ec60a181,0x4370e3fa41e4ab8981d6bdf804500ae383,0x7254bbc1e8e3d034a4983,0xe9592bc857981,0x234612e733e984c1104e9a581,0x5b0f22206ce4298110548e9c581,0x371081dfc72457a2dec12b74f8b3faad1981] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x288 : RangeOK 15 data15 1716 data16 288 336 :=
  rows [0x28d0bac3fc2e731ff41b1c2b14bdb8e881,0x9f07b60300,0x550eccbe131b5a927dde28b91d3de54151a9b46ce9494c581,0x6d9d5640a54af2d2bfafb81,0x86cb8f2ebdb843ab655f9381,0x1621a2e89e21d469b00ec609198cf0eb97fabe8b4229a6a365a56d3b322d002a38e77a00,0x13a563fb2620030133238222d82,0x226ee389812035d985455c470a370700,0x49ba0ec26fad1b7ef8e5f237f151f82,0x234caddd5a45a2e3bdfa2aac0e776ac97db85669da68bd81,0xac5636cea86497a4559900,0xd467f0286c3b66d83,0x4a3cc3eea3fc8381,0x6c4400,0x605200,0x605200,0x20a7a0f1e2fa4311f777c9830e6ffc1f84,0x36afaad093525bd8dc21788f6e933084,0x4812b2bcb2826bfd8a43014bd281,0x2200ad4e233b3d05b50f0b790336b8f6cb6083,0x6a05d3c02122f8941f752f09d76c681,0x1f57cb92152999cc262392bebbd6b593f4a07d9e182be52b2ed96430353c83,0x78e8c278940b1a667093f9881,0xcc9ed9cb8ef97d02cd5f93376bd2ae888f079d8e49083,0x1529f9e9d2265553885724dfb0353280a1636f2e694c88b13ef3763c7481,0xd7b1ca6e73e0257995fe454aa168de1f69c93032b8dafd553c82,0x1ee7db175100d7ea8bf1746a482,0xbf4e51434940c906099a95c2c1c882,0x20509635666a5bbdca990fbc084,0xb4894a431a5f4321799bd03c943b80bcd7de17e384,0x2046a0eb78b553df7361d9e6ebc420d54d43c1a6848fd6e33bb29e7b4206fa089e083453e2ddd46f8fed5a6b07161d60bad32e3c8550f3a181e930000c4ca0473d0b61744742015c2f41cdc62af72dc7731482,0x3c09f2614a478bebffa1cb49da13034f391ff1905085c7b00b1f6ee5f3de5a33b374459a66d543aa42045ca146d883,0x134d8213a01d8500,0x44796c6b6c14600,0x5f6a88c2f81b75b27af5cbb2cbde55b1b7f493c657f4ac3e83,0x64d6cb23e9004532d6d91e3dd278cced2ae20ad8c85b734ccdbfc68230cd8c2b85855b261a7ed502bedca526c6585,0x251ed00,0x70c02f50377372e26fd7eb78f27bd697bd8766b783,0x2867d70aa8ccde32e455fa969275774598184ca4764b082,0x76c869d93d488ffa1cc33d2086c4bcef028483,0x3e8f79b15486b641471d706ff3e18ed26da79ef93b82,0x2d62341223436da212d61125d1d3908666c0b4cbc531c85,0x4aaf40572486772e43b8e1054fdfaad1f4b0ba17d09400a4102d68d60c85f5172332ca655d36f907cee6dc3e346d073d483,0x1d06d7d8ef1551eac2eb83c3f119523b54d774bcfbee2d485,0x93c2a422adff58bcec6f391f8eb6aa6fca3fa0fc89ca3c4e4b414301fb0c07384,0x291f00da99daa6414061c6067424affcb0d2cdf82,0x81fa111d4423289919b60893114aa156742163d93495a5fe8883,0xd202ffea5eb5f46ec7a1a7821705b6061dad516528f721fdef11583] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x336 : RangeOK 15 data15 1716 data16 336 384 :=
  rows [0x3ef4a0669453cdabf80305c6c326d7340e546453a7b9194f68d74629860013481,0x2d14560b70b359947a0aadae36eab3f223b682d672f357bb644d7c9d3906ce5b04bc0ce59d4feb09281,0x10358508487d57ca1422d77f85f8d22c82,0x216e7e0376983100,0x1fd671799675c211c9bff2c705582,0x26c792d1ab97230a2d24ec4a34fd327226f0a3afb76496017f55ddbd4664569eb396c41ea9b57e5ba42e81,0x714852a5c1907c1152045e4f80dd6468436e3fc933d192af2918c220cecfce42b1ab339a1f415c933bb449a7fe6f7e716390de746b1f1554b69daa81bd64f3fdbd83500937f4c47667a964081,0x543836acca152d9a124f0381,0x98a77edfca3d81,0x6cfa75e2bf37deca85167a873d33ee6a76ad19356dd5f194e85,0x537f7b0f0183d511673385f6ba5d11fa6981d68fa0f615785077a550c7dae884,0x343ab622e02b27f6c7d033ccdc9d5a8f95dc0301c4c37acb5d230ab2f2a9cd0b74005250f3f198bb3180cf1b7bec9c7de4aa8fad023f41881585482ed2cb7aee0ec84,0x27db22f07667d629629b4fce55e1ce1b83,0xff876c3c49a3a30e55c23b4797f61175cdfc77e42c5b7d8104811b684390a64aacd3cf815f23d95e7ff27381,0xeebe45454feb394ed115d67c8c56f0cb6ccf557c9a738ed57b2da3c42b55dd4c487a00aa3fca602b9ea28081,0x125a30923be6bc4a586aee1b8f3dae86eae027ca59a827a3d541742d702b743e151d1278fca853c401dbd78c6348b9f386f6db0df1363ddc268f11227fc530f081,0x281c0276c9112b922b948899d006552fd0bae7a9635408c348b1db27cd72883,0x9c67922ac0492aa4c054ab95a5d48a82d0181f190d01e781e29a2a1ff2088ce0a7f6de50c2c8d756c82,0xc24cd29f0ed4f897cc1933a430f512d3e76983,0x306dc3e39b85b350ee2cb6f06ac89c7a9882cc6dcbc8b1cf793af84b936c581b492d0a63ae20a783,0xcc9bd00,0x1711f1f581,0x60d45cd5aa2e915e762475eb97266b5795dbb06a5b8387ab794cf8bb37eec1ad3ac10ae554ee1260f7772e0e82,0xb397baea0eb36594a852032e529560b29bae94e08b6555bbd4277082,0x3b755dd88c3309c3c43319af4ed4c79aef91acb0e6e59a55efd142b2df8ff081,0x8b1eb6cf0b76117bf93335000e6231629866ca53e9aab65ffce605fb3292c0cd6b467405e50899e40f29440601736528554a5e943d1af0cc33cf082,0x1315baea5225c4efbc294b09355038a134177eafaa16e08308e872dd77f28f9bedfc70085,0xf7205e2f39c87b37a37aaa5e27aaef5bb381c0c72f2c5537ec9208c96e56476d384,0xbfed00,0x445626d9471994dd6e8fc14af0c0d19d9a229fcbbf4766a9468bcc1efeb02cc2882,0x186f2e5218c8dae11033feca2e470dc377880e14410e9ea320fcd494921d158e21d84,0xf80850212bb4b3fc4dac0f21fc22d0b64789183,0x6149773a26789e5c1d399ad40cbdef49a16b6091ed955b4a2685367c9e603263f4c4b559405de70f8d6bc83,0xa23d52fe86709cd8c3d28647007591c881ffb4c2cd620b47028eac8456c85eb3837d877454e49bcd48c1597e0ef5ce3586102a06889af3aad5d8790ed13d89e2ffe77e8a6083,0x62645dc6c3947aa8a680,0x54da33953786cdab45f2ad76b2e3dd00a16c614cbb0dc574dbc69185bb97dd250846d4c5cee2416ad922ee49092bef49502f5910149426949915252c81,0xf338c5dcfe19571aab6a80af88a2da5c7363131a9cc62ceb5965cad4a2b6761f085,0x83658f6537cecac5e14c97486f58932100f54fafde5a384,0x20d94455dedd000500c899aaba83cdd884b5d8e7f11529af3b33765bd294b8e16e1808ab5fa7898fbcc83,0x2cd27685d2b23afb2282b4d2868fecbc6dcefdf65823b8d114a14a0ddc85,0xc05f57c103314c496645885091f4c4347aeeab70221d1dbc83,0x1f5bac65ef5424eec40a4c81,0x103bd5c1cf750a33f52e8308de84,0xd152a0a11be5e40a7c3bbff948b65b68f187139087,0xa7129744425bf2be83,0xd83bfa11f8f399fa2b088d73c9d0719b960524a4fdabeb10c6fbd342e72aa4ab9c5c084,0x14d396b269b5a2dcfcc40083,0x2c9f15e9c5feea76a84a37901c8d9dfee0e34b886b2ccd4ed0386] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x384 : RangeOK 15 data15 1716 data16 384 432 :=
  rows [0xc381db1820b7b188fdbb82df13b12a18a4c00086a31beb25b07384,0x26e0fe9d0f9473a9c2af3683959bbca2408192beadd60e84e083,0x543c913855e826dc0c882,0xcc387f9aa19265667f50ae4c118a9b470bf92d56e44b7371be8a6083,0x1170564097fe0b799e8793a1e0eaf62dc75fb2b05b6bf713eb3e9d9c270160e42d3698c56b80388,0x61d3306b9c1fd36d51b092e831de8f7dadb8fcf2e329857802367d607b28626dbdd863ff8fe79085,0x7b5127bb1bd628ee79e74ea655c968724dafc070e783,0x408c45479b48128d02e3e25b61d5b09fcefa59efae1d5caa5c1d041d1dec27cf785649c8bb66c77877cd9e100d7b33a0971996a1443f393375ca29abfd3c8ed7b085,0x30dff1949db7083,0x4011f0d1100,0x15a2b120d4737034f4de4fd2dba4227e32084b16bf026b60689f1c832137969b84,0x7993e4d2962221a1b800d750c52422f523929ebc4484,0x10131bcc03d66c734a8c4b0d3983,0xfccbb6fa49b6de2c9f593334784,0x250f9d00d0e251576a06781,0x8aae4bc0a6c841f356bd89e1e9359d2699583,0x18337f0767c25f3a075bae9bab07baa2a6dd180f8bbd2e8d935383b0ac4ad10d1ca4d234e2c2de398ed247efd8145bf8d082,0x108fe1092543101051a3b163d02e9543c9ab7ff70fcf1e4dba31794a9655fd3fdc85,0xc776c97f612461cb576281b068a9ef2a7b131b537207405541bb03dc18d821648e3428b299b07086,0x3fed2a1b49856605b3dc7c0a39cf564ee554b784bd24837a5195d05bb1e5f85,0x223f95653dc5aa629d648bf2068d440f30350298569459960406d2590a240dfae3f9986d153e295d3824a79793395d7857533b157b6a583,0x13d42ccd172d7ea9b939e216d2094787396880584,0x4a5610d38be7f8f8c271aca9eaf5efb99e69142083,0x3e1b2bff621d7a558fd4e0a5035cd0eec259309efba9713853ebbd7661ca7065cca083,0x39f823a17aab2799aa5ceaf011b06b26b80b0bc1e7fe59029b55f8b342dcd43d66e3a892649425e4254e763d5ad0ee0e654904bf5a8e8814531a7cad510e98a1144dac3744032f1eab3b3bcbae134de87c86cd6aa4cb7807d60e083,0x1c9ad4e6da44f7a200a8906900387d1a090c21b7702c63f36041f7abf2ef7c00b540df0c98cb76dc084,0xbace2edade7c1a0b1f15ee37b5017034953acced51157c3af761ed0de1ca536fae4dbbd05291f087,0x1897eb5944dc9ce36483f801959507e7f21cbc83,0x33534b7e5c4e257cf79489061f428550f59f68f8510e288463778a74eb1ad4e16339c39bb181e289a67a77090d23a901957dce671b7b7fe0c1f43c042bcd1e5e76458b86,0xf4de8a9e8f502d7962777f07a7906c5e09c97b27fb79879dbbc69b8c9a754242fbc5620e7d06bd709cbdadba080b6e3d89f4158084,0x60fbeeae22e49ca4311f1ff087979c84,0x171fad455244e86a1db2163bc83,0x1d0f4ea9ad44ef41ae922c81dc6b1b09b5471356ee30e5307ae797c87,0x4906c651ee68f8eb4871d744ed506781b17bdd1c85,0x8b06cc5d35dc83a16c59c947dfc1f080085,0x2f3dd1856e99c3a20e23e82ae259e2478db5c0a49e95c5983724f83fb8ac9c87,0x1ce03753ab21b8a15131dedc282fc105835fdf06c3af69c85,0x34ca56218882,0x31b1193fbf8a49cf923c69239ad97c0e85,0x8b77b5fe60e416280ce6ae9cb8f1b27a212c272f2a93ef063b9ef180c1ca500a6f4c420ee0c4f0ae501883,0xf82c38364a79a2cb9e05b21cbffeda40f47e09eb6562d7c85,0x380f349e1e0a39218e884,0xa4d0b3f9c614b13942b33184,0x18c11d97982905a0f400ba33f53e7d3b159dcf1221dc6bbc9e0541d6d2bd4beebaa82bea8bfefc86,0x24a349788f4a9d99aa529c01e7c9b732466d4176a6b407f19f85,0x181be75c693e9d94b3fbe384,0xfe827220d320fdbdc5098aa867c967c40d384,0x52c1eda949f1e704b31f5c8084] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x432 : RangeOK 15 data15 1716 data16 432 480 :=
  rows [0x174240e0d1a621e6083,0x5c238cd038e358d52bc5bfea11705ef22fe386,0x21e55e3d2dbf9b8312129b9b1da7530d290ccad0a1c8a,0x29e33c56bb874871083,0x4a0859dfd7307eca65d1fb5c166a4b04c15345edd21241336f8de262189,0x6e16400,0xec91084cea4559114b834e6e53822217bfe43352c4083,0x3252fc35044832692bd2388084,0x59dce5d91819049595d1084,0x26b9c601dfe03f5aadee281,0x186617a4be8ff21b86601dfacf5cc082,0x80eaa1e05ad1198f92e3577f7b2a0f5d582,0xbb9780625d0d9e1062a1f8180,0x50e471cce44677d2405d4fa202a1aaad800cf3b4f95fd69e99944ac1f8482,0x25fa8537dc619451ea18777a095e6eaa59cc4bbe1a168435b3a86a7c13a92b9a517be867d1635a0ac81,0x29ab02f800e17e3d944b41ff6563801ce97e3c800,0x51a766c581,0x16909926500,0x2630db3c7b8c173898f6083,0xf2500,0x21777dd4c2bb81,0x44702982c5e10d71cf0799a65a53b90f9fb84f669ead78202ac324db7b650765d3b81,0x7ae9258ab3c0c599a50be4b65321aae0b8fe3c160a7fd066df373082,0xbe7eeeeba418c00,0x8e8bea3b3ea56d34ab0b72d5fe48f04feb0b79d52b441cf76b862c283910fd1b1f42712d3c81,0x998caf376d0e7e0d849d2fa2e9fb40b340dd109ddac59787454ed81ca6c4f1ec2533ee7ce80731b380c8b69b8003c35ae95c97f9276bd96982,0x1857265cd3bf86aef098914b77325564c9112cde5bb937bf3b4a3c903f9bb15619ce8397dd30d124cfc546f128ead0857cba14160769b956ab36c0ff856d62a64f757a83957df4b28f27a64ee513bc898c9181,0x35ffa6fbbe4b12d1fe1e6d80dd5227c9566d729ba0c463e6da00d954849d68183887cef07411e55a543872749ed40abce743459abc80ee7cbf6e5866fd674d6d4b699fe639bb4dfdc3316875d6c9ef8d58b1b8f2572e69be6208acd4cfbd10d7ef06a82ad02ee33ef10440c61f69f4a22f90f6e66dfcfe580,0x5264f0ce5f1a3822d067c579f7988410ad1c460930dda6657572b740271a6768e17a074cc4fdeb05df4fe90ebd281,0x1b739ff55b76bd3c4b68fd1cb692f800621e1146a0f8a2ae2c09d6734be81471542150d0e022b7777f4cf07eeb0b1d8bf37ec791ff68f6c2483,0x35873d00,0xbe9b5b493e452c18f29f2a7d06968981c29fcb630c16f17d19a53263882,0x526e5809aa4603c95cd76b5d48d04304ad5439906ea0c66eddd0b882,0x476f269f44020b45cd8937cb30c58c998098cdf53cd105a74fc7f1d8c83,0x15d00e5319ea066765100,0x28fe572c1e057b11049a869c82e6b4b2196dae40e8834be4fed043a6a4c6ffe6ad7d4382,0x3af900,0x31560dc28ad9b8d3f4aaf223bcec0b4fd53d799f5b3f10253acb7f0279f9f465327882b0ac9cb746700099427d88b82,0x1db940a0c67a0ed42585d49e0691f1598752f9e692b94bd6fcd6ac92e44fbd68e665de6a19cbe1656799228b8582,0x635f8c3ac8b74fb21f0f00975beee92d941afc110a3d1076e0affbcbdb417b3455bd9259fd1150296773d858b7330ed4cb4916aef34dd27dc61e725c0799f981,0x3995b826ce4600f0b52c4dc7f361efd9ecd524a302f12ef080955a706720af58dd99b2c7c305eb70e4d05731778a97ae3a7cd8be80,0x73985cdeb9b7cbdd9038b06c5a7662505ac48a4b981e409f4f5c95a77c2aa57137eb6b6d161109c81fef0106857c8056dedd3526d48f295cdf04aeaa69ce55f9dad12d2fc7dd2b137dec29b2ecc628118b81,0x5dcf597ce5e635fd1b93929670ada1f1a61e34aee854cc254786d78bdd5f28535ba8dd57cb26960cfe56dda9803b4d31ab97452c3a86cc00,0x74e5c800bd82418b28114c34042ce0d1e5e7295b0cfbd2f96d6e91f58c478c63f9d78781334e61bfc19fe6606a241c48f880d82677b63c01de1ab102333602f79f205a319519e79815ad1103d4f81,0xa8ad0c849a348067a982ac876bf581,0x8e38e29c1034b2595ee56f29e8b1c69d17b77400b6a43427a617f2422888cd77a02d368a4b9cfec835d210549cb5ce3387745686296c6afc18a500edd96768982,0x7ff4961309dea5ec81bf73caa7a4f323bd2c1ad545178781e9f3367f9eb61bb9791658866ec24e7100482ec9cd867d2a09f38bb4eb7a439c005f14eeb321a871db816e2b3800fd08b74f4077be41be3bdd2e7a62445d3998f7c84881,0x1fd731e92c3f6f8a043e88853cef33e7560df5221df22b8527642d5e8d4e1670c58392fdee1c1b0d56b9015c30f1e0ba1689f28ee48af01564223d4b17d4c2c6710000139b9dd45a535e145ccf7d45781cc20a0c2ad603b90e883fca5045f236938ac5b8ecaeba0cb6d2944482] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x480 : RangeOK 15 data15 1716 data16 480 528 :=
  rows [0x132ac30a9320bc1b728facb1318afa8f81,0x43adcdb6d2b5b666c968159d58e36a3b4b2e17914f96eb2f5f064fff9a053e37e766e6f56b64d9fd0185f49b6e5cb5a79e91be7ed02b81,0x19c5e103ce2f7a6433ad2ca2882cd1c35faf30ae06ff684f9e99b2f84,0x8cd20a7f6ab41af65595a4dbd25aac91379e2a4f525b15b41bcfcdef4c78a48c8d344942d40c1682,0x55e1eac984daae65e48401e9bc3bc2a7853eb224e7bca859e9630aa15ab89c84,0x1a64566e3331f251ba22ceb066b14ff85f5e5edca4de594dfd3f54de5f50bc7d6f0bb25a2a23c086e5e887712d990f8a734a8eff3ba933f9adff06e84,0x2158fe97ea1a84620376dad9f3ee58cda38f8b23fd11e494db1cc183829157ad7c56fc6d05a244e6948d0cad6bb76c98803ea9276fe84a6f98cc82,0x133ae70a1a2060416c1f35f0dbcb805d3f799212f8f5e41574021b8f137da4c8c46725db3638e57f74c9a4210e8e624637961421e99d7a3501eb47fdf552c8153c7c7e3f02c51e0cb70aa02ea25281,0x25d995d93c24001027b8919e5b4163dda3d077d766dd89ec7e874adfcbc0943a412d720bbaf70d08c82,0x3123314fd38ac78daabacc6eb857d82d864001e376910cfd87a4c505ea3f6dce7b7f28bc76cb0cf9048b444a8d0866c6388ae7dd8bd9143ac512ab1f681fb330d7fcd7264e7711b180196b796ea63dadeb7f1b301e8f560fde82,0xb95e4ff62534cc5243b61d58905c2f8f9fe157338b5ea11b1f9322d41dfc23ba93dacb53eb730910af5deb1933e9b654b65ac2687d44f15e2559f0427b882,0x2b6246a3d12ebf5f15c2664360deb21896b0a4ae64fd7818add828e8eefe40670af9fb489c0d399603d8c2b9ea04a75c84fe23dcc87f7f91363589984,0x4fecb10ce5e72ee625a408514edd245bdc6e51c1e8d0929bf052d7b73402b4b1c83,0x3c9b96fb827a056584ae762d8598204c1ddf3648fd8b7b6381e4e5f6c04edd643ae83,0x1d8e1b4ee2ab30daad92fae2d67b0829c1c83,0xe9dc481a038d6f6615a7d94d31759b70a1c6ca623ea5c0b994f8f41211e887177dd9483fba85781834aaec80325a6d2da1ba3f05bb533e3a323a98b02e0b8ea5a27ed21e1ccd61013cfa43a87de238d3cc7fe544766bba7c2dde82,0x20daf6eb4c871e4eabdb67c5aa574f28fd760207386d9bd300481293b57f70b313a29853281236ac41c0bdeede846294a5d032b584,0x2ab31503bf6c75bd15c18dcd995337b1470f7c352300665bf54dba0889812676c3a084,0x932a08d0a23bddc356da9f9845e56482,0x4ea71d0007c3f8155ac0541c55cdb628c766e770f613d4bb385891281,0x8030f158a9c576552a0e09efbe499f8f08993c56482,0x1acd4bb3aef409bf7032e81,0xbb48f8d9612750a20f086dff2287d9c6dea4555ec8a5aa43481,0x94f78bf1bc8b2fb1363362de6c6ba3bc004498a03be5b85e0a7d410bd98eae9f9d5f8acce9b9878d430c2f2481,0x10ad4e6afd40381,0x19827ff4e774f88d119570249083,0x84e2cf67700,0x31afc6b9981f2500,0x12722b9f19ab78b099a17c4d86c8084,0xa2cd46e6cd552ec955b29dc26c3e0929772a3e2cc67df84,0xeff7c197d05c4d85bb0fcde731927db34f81,0x755c8e2a722f3ff6ca632b6927f2482,0xd9f12f1274fecfdb0f6148b1902a53bd281,0x85227ddc0d866b4bcca2706d5800,0x174381b0f57d8f29681,0x4e8b1e7f863d630a43a4be612e975eacfb4ed34ed887c89a4bef648e1a837db96d523c47416517116abacb80,0x161432e9f6e2c0dbf2efecd814ba71e0250dbb6500,0x2eaa1501c51813900,0x52e5e425e2cf24f2400,0x4ddfc0aa6346cc71d8fa3d63d99306c123c1eeb4ddc73fd68c81,0xae0cd9048de3d30175081,0x14067dd0f1a3807c51c28c2038d4776c16ea81,0xa4826161de7e1cdf2cd6c683275ccc081,0x948af95eaaac4cfd89af0c83d27458930be5debc95367f5a2b50643076576c4780,0xc64cbe7ff6061222d062aaa1e773f6ff2c23f7e08ce366b92d10680fbe1073f638ab80,0x1386adf8feafa31b95c47d15a81,0xb3602357f74c16498f965f845ceae04e155933f099800ab5aed2af340b681,0x36396d92ee81b739a85de7eddd41ec681] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x528 : RangeOK 15 data15 1716 data16 528 576 :=
  rows [0x1cd49fa33c6adaa599856218ab6ae0240b3a20eda24808967606a892fa760acf9eee1696ce1ded15326f963ddb92a6f55281,0x2ae6fb781a3692a4ecc7be098503d36a98b5802483438cb165fc67a24abc14f50de0195232eeaf3882,0x57d0ba0cebf958df2740916fea8239de228a2864461cd4bc95c6f77f2bef645527f8d380,0xa17fb6f4e2dad3ebbe9f95adaccde81,0xd224f76c2d712053058bcd95159864f0e2a10c022295c387ddde0d71a1e6420ac600,0x1935dfd31b99af6a8f6a679dddea670bc5d106de17c109082a4699281ad66cd168400,0x3151c6f498023b523205ddf8f1718443edd8168619675d5d6325e7a360646c1998f5b9907a9fd2524392d472fd94f434ebd1977593267de430b9f8e9587f5880,0xae0c7e6baa422b4f11b4a7b3e8aac3d5e2ad6875e7149e00d040b81be9cd5be1679a43829b0c200,0xb83702d7eb0749f7040ad9df381,0x36e717b512fed88d7c1e5583ce81,0x12f18f863cb7d2b44ea47b50b0fe7878bfbd3373f31d63261bb9273ae5a419675d602deb330062c24372ff477d693a0070060ba2400,0x40d99b987c02149fff19f68ff2b0cf808f82,0x4b9683e0105344046373ce91f4644e0a601afaa626c8080d743bcf81,0x5c6b55d363808c80baa7ac327a2d74e8ceeb8e026e500,0x2b4f2aa994b4700,0x11471df577b468afdad2718741b7bb81d4500,0xe8c8033e8218f56d3338d781,0x6f552a6d6b957af9c3619345412e9e2900,0xc58e4a9a5d770396354135b166e3fb381,0x29c82e80f43318ec9d309b7491bbfc8625f00f8a3b75a4bb81,0x9290119d434000,0x87b95ca9ec035b65e0136a0e5e900,0x6e0143898a46aff0219f97ce68d4081e500,0x24b14335f175de2b6528bf7107d9ffb18186dfab988ea991ab80,0x552eec91ba3665ce13f3575470677c78353bd1ac72700bbc9a20889498364bd6079887c5d884bab91315cab003f9742a19dd35700,0x147ede607f4cdc935d6369600,0x12267880e0a42bfa20b98e494e7646d1bb00,0x1330bb3e2a2226d3240527900,0x97f92bcaf20f4e5d4ce29c66549790c0a0f0b107082a32d746849876b8e7a49b8a80,0x67efe124904e3a14509beacc0bb1816357c49bbc6f0744482,0x76196a512d1a44d11a829b65f426ada600dea34921d50476281,0x15dfa0e03a78d90336d3a14d44c405586281,0x121a11af2ee5e2eb29ffe4403b3721fb51982,0x188d33867db172e4111a04fe2e6474717cb377832eda8046005d46ad23c92f39ea5a3dd6a81,0x29584a0235df5278cfbce9ea36517ed18783ac0118345181,0x49273e9b85d8d80da552c6f149b0c0827b81,0x572bd758e562361e0cb0bbc37a95230675800,0x3067a14e42307065a124f4d4442bc383181,0x9c8371e4172ff65d4b0e8acb0e12ca81,0x4ada086f4c50a95816985e05e6e2760245e28cedf003e8ca07d992554efe7148e23614979e305a5481,0x47fa676ad9186f6017f127afabe7e500,0x763dfcf99a2b6024dc0c415e46223b882,0x288f9479772472dd22335281,0x3df9b6a9029d2d80420890f0496fa40bbb6021c12b581,0x1290bad0db10ad4ebc33e9056f2ff30095bef3656885ef81,0x4cdca776b13002ab6dbf7d698061600b82,0x7d3c7885a653868d5eb9e5c9d1cb23c83,0x9a0e95c304e59767d4e57a883] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x576 : RangeOK 15 data15 1716 data16 576 624 :=
  rows [0x2e879dfcdff531a9dcdcd8c832b2764c586e3472e090ec5546b382,0x43166e38ea9184f90bf78efd95fbb3c7c69d2802281,0x3821275441586f7f42e76613b61d3a21598d281,0x15b3441688d55920e5c945d7bad281,0xc86be582225dd2e330a4ce83ee91235b992fa66aaa7a98d31a363632b844e81,0x162c512f3d7a61c13541efe0892c7f2d3f49c12757af344bd82,0xc15528d2938ffe81d3953dea2c046bc651feaa0e0d12995cee2f820a2072f1366942cdf000,0x30a736c022c19f478552ef4d80d3981,0x2784d7daab8ee1cfab8634e585588cca7b83,0x2bc0ad16ca86a678a71af4facfde18c2919561a9e05a78d8a4b103c611d4eb829a6168ab85a94c104a1e6bcf7b2a7a7cc9ee8000,0x5711836f32fde387fe7eb33a11bc7c27e9f6083,0x3ee29e140b60f305b67f51c6c7f26e1d21a065cf102af1eb151697d81,0xaa64f865c15f9750bfa7b599f98482,0x6b5b3f85bec070de35f23930ef0d66c752e8155f174876b95778ff9de813881,0x1b4ffd502f03c08f272705c82,0x11ad877a4998b93100479e8d9615bd82,0x6cfda525665776429be7e3f304945da6b782,0x31594dc0a2e7e52efcf7bab2f945ae242ec82,0x4cdb096f79cce58766d4f7d01e20b1d13425389d9cc41742b3d871026ea1eb803dd40981081,0xe5411b0fef2280ac13399efed374b0e68ecae5b0cc2e82a81,0x145126ede06df02eed262b1287cdd6b61322ea36db27cfefbea477b43ca85eae9be5662f2f0260a0713b9e71698233ce33752c151fff825b38f0663255a1f6cb00,0x519928d9ef05570157713af41111197a3b6fb4fe1d94d6e2384a7220ed6de6a2882,0x18e19d919cbeb10933bd9781016030216f99b0a75281,0x1860e8597d61d272f47f4432047e68761ae9dd54bd00865b755da881,0xbf87f5b399f592bb0a4201e8c960c856bd1efbd98281,0x3ef8b317a2b17c730c61271724e5ed4d3a984562281,0x4f7a21732caa927ba3f71577abf004aed8bec4d5c8cc81,0xaca9f887770a3627d99c023f5b40e92c0d9c19a4d8f441363242f4ac7a376e681,0x816f614d376e3cc90a89c62fb84082,0x315f881a3955ab8e9055041ffc94463ec2c074bbc5c2fe8681,0x15c7ae30f1e8dcb62c91fa30d80ab456a1bb4aa0c9756054a458b098c5f1c7700,0x194b85f443b4926472f20c8df28cf8f37c46a5232d81,0x6980a9919585e83b554ca431962fe463cced5a81,0x367c320c2fbc75cdda8adcea9dde2db75446fb51aa1f0da6646eed3ef3f009000,0x9c784df78f11fb5a773c71685192bc98522ade8d95a9f77e982882,0x5597ee8bfdea604835b5bbc0079b072690ead56427e92268ea5281,0x1751bbc9b7ff14e8601f223b813163ca81,0xa80b0d831f29eccd0ffb4ec8ae82a81,0x2bc7e41b35dce402883134168a2dc8ca1fc281,0x1ea4e5472bb85f389c4ab8ba436aa552739850c72083,0x419398ee8c19aad0ad4b41b6de5d09837950b3c47ea155d900,0x39d05fb7c53d57b66eb2ca09a3fb32d28b7d883,0x309ec9a514ae3bd822f0eeef60e2ebb36f740d0ae882,0x3fe5fb7b3f2d3ae5c287481,0x16df5738075b5d3dd8258ac4282,0x239dbd0f89dfc235a3ec5831ff0eba82,0x28479bef7e4efd43cf389fd9abfd9268293bde78dd79881,0x6febbd6ae90527fccb84f938c34ba300d952550d681] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x624 : RangeOK 15 data15 1716 data16 624 672 :=
  rows [0x271265ef2afc9aae967d9bf979a94eb3d3104700,0x8db76477f56277fa07658dc0e0c62e66b65281,0xfee7ca5b0a2f3d269a4bda106245bb2cf481,0x5cbd08f8f8508a285c70623ac292b081,0xc5d8479206e64cc7cd5b1383,0xc462befa08196de005894a2e9ab3af481,0x11a1fbd06d0d6e00c307a992e57084,0x247a41a532b1cc201bc07274026e37436ea235bf09e88aac7060ec03f576c45f9c48197952a9a80dd10eee2a50dd0ee6e2f64b2d382dbdeb85,0x4384243e30dec4ebe6dc5ae4c3f6dbc04fa73aaa7271ac666584,0xedbf39464120bc533f26bd736af177945f7196235dfdf21d3e72bf2bfe8e380f7d7aa652cddf8f98de72f82,0x1f0dc6e57fe44f0eb9ae8083,0x11ab1523dd8fb0f51db90ad103ca42e767d48d1484,0x4b66c320197109334bd769454b5e04bdef5bc574af734e8f2e08dcf082,0x8badd22d1de048448f26b6f70fba4d5f62222eef69f3a8ac4ca4c61c792a1d7cfb06cc5329faca9f09bdce07f7829b99102ca0056ce1ba7cb4df8574f6481,0x8138519b722d45b23708739020d2634a19d979d2812adbb5a1940fd95966fb2cdf6828e1c5ca1659b68852481,0x2128a388c2fe28c6257ac02acfd3eda02bdae7f48c793e393d3c77bbc9c34649c29d0671c87281,0x2684f6c60c73651490eba9686d30f408ab69db197085b1250b2609fa844d7e6d6adc171f6c11481,0x4fa2a074f08cef946d6c95d3f0fa2fe9408c4907a4f18b0d6acbe003a93d3d26281,0x16b3992f2d78628a10fd291355444ea1173464f38dcad393adaa28f75e500,0x11e3f51a06b02ad0376c46551d30c4a5d082,0x2696a02aa346a1a8d063d4b9fdee11381,0x452023ab70e31a9a785d3418fc4fb34c82,0x9d1a434885611f686900fdd113cc34a7696392fa5c3768c0b0c4615d003208c585e495cb89834a81,0x4b22e2572b4c71c690c9a400a50ff61f1da44f1997b2de5e1dcd99f6bb00e2182,0x1d45dbf95527df37e6b66083,0xf9c8e496de624f7e693be9fc9806083,0x25536d11f3b04fede39bfdd372972a586a80,0xd74b1135d7c159edb6802cc486cf377ae3ecbd46b6ad631f23fa624bf6427bcc43ec81,0x814b79a97a9e0e158bae0d6e43d7d442cb90474547fee0d184d40984eaf91a10e375e947f6fe82,0x23774b1e81a42e51ba1863691ea84e50f882,0x22b2aa5f51ef15ff8d4d3b83debb5d9f6013382,0x2f5a82857198153843f2ae5d13a53ccf4e79fa560cfdcefa05aff28a321ef55e1e94bcbfaf29c0da55fad314fc4e92511881,0xedb483158cdc43411813407584c3da1b4e6268e9f514903a81,0xbc0474339f6bdf8949c3cd01ef22b928bedcabafd1281,0x18421714a356b1d0c5bbd3aaadb350ce0a9df265c8e81,0xb1e4f4b406eb9a9a00da630c9bf1295c92c5a69945048ec04e6537c718e4a4e96e49d9083,0x1859ce43500,0x836e8e838f6434f747ee8524284,0x1fdf6e3790a2dd81,0x502597283b89d81,0x34af663a4801c53f4248a85a4084,0x290aedc181,0x319acdd3b44853724af07be9b81,0x1dbd0e4dfba4a41f5967d5ec55b2eb668482,0x1f07f125841278a58478e5a6b3c377f7a8149485,0x1c345022ce3906c50c7edd27256a6642f4d232d82,0xfca9ac8ecf89e459e739a10dd3f431dfd671af171f529e54604bab85243f45ac680,0x15bcc6c4e9cdbc76e4a6c1fc53a3fcabb0a8249989d3650015a8171080] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x672 : RangeOK 15 data15 1716 data16 672 720 :=
  rows [0x1239e7178ab42dde2335e493a68e3c2f298df31c91a383,0x4a3acc80483cac638a3b4eb8b4b09d7dea1215582,0x948bd8cf49a768940ed443180,0x2855462442ec4b1009eb231184,0x3fd014a4028c20e63eb08f3945504b7d3dfeeddd04c1df4583,0xe9ba45125efd31bdfb2941e9ef182,0xa60bdbfcc9413aa63f2b63c276f12810f1516b844b42a1d574fe8f4c5f982,0x1c02c1e822e928180d6ec1cd494bfa4082,0xf942fc9fe03e60e48fce2c387b900,0xd4e1507a3d0ea9c691550fe8a48a1d434b5a79060c481,0x571f2cc1e397a8944e933b28bbef570f4a96bb64ec7ebe2d81d8400,0x19efa9b03e78da4a7752dee062cc0f641cafb145338b61a5b3133e0bc17b5f699fde818efe22ed302ef3aa791a333e9c80,0x77349c12c42716fa6126ac1aac19c31889ae40b48ea4c106c0d284fb2381,0x738fde5754d1e8641dacf9a881c52b2c80430af9842881,0x12844ed93349d36a5f6500,0x180cb32055772c2f3062f4098c680,0xde6ccab141c45b017f520d148872cbb646f9e6e4e2da81,0x45706efb92c188134204cde9934984b6b29a56f7cb882,0x45b6f95b34e7cbdf57ce98aa27c0b13f3710aaadfd80218c5b5332ec681,0x103ca5b93b6f67670029f5652bb3148081,0x16c0200d5b53aca639b19491321223b93ba0b053d015f48cf6f32ca225a81,0xc48b915d1f651130e8fcac997cb357f706ec921a4daee9d2b14481,0x34d0df96105ff130592f3120950220867bd281,0x496733620ae8f17a10abbe1e76ba9bb0a554e206c5a09082,0x33bbb36804910227aadaebe85705be47cef12f809c4c8e40574d311a417c325344f751bb3dd88a3d791dcb836ad11470f01820780,0x15340f95969bcf1301bc115ca7e7631b81,0x3a920ac76b8ed880765687897e7c1739d3bd66a5648f7c0bc8ca5c32ed37f0e043d98c40c17671f419eac0a53da381,0x50a98942655cf37e7706e8a1c1354e7410d53235ef42dc337e6c63d5d655311cc4b480,0xedeffecc85cd039c64fcf55bc3fdb288f74b36b20f170a6b4e80,0x1a903d6f237952d1aeec6b1749b0b0247736c7cd95ea5040e9981,0x883ada491643215e403b7bdf715ff4d35c5ae79a66800,0x648246c2e3cf14b92bf164eda96055ad336a0d28e0e9e2849521c8981,0x5e3262f4b55591d4b67c8ff072fa36e133512451b3c32ae80,0x75e1da88b65f9b8deab6bef881647b2b6a7d3943e30f1f61900c74ff16e0d6d500,0x170bd618ca8e9f056d4240e4f0c5aec396be685ca7f532c4d303a54a0c81,0xf84db4c0e35654881a3b855b4f0b39e69ef7660834f40af773d74a8f4843aacdac0300,0x2c27e448486025804576dae86eb93bb37e2ca20a4df8bc55ee581,0x3a60ac48d672c4c1e7ab09528fc7823f67402bbf887d9d627685a7af80e86345db8c2ef4f3d18f0490833999ad66de80,0x481bb9f270eee755c7871d19bc688b5dd16e070799c9e0526f8a4c620a9f3c5427f3fcbcd33a2b5f3bb54823d80,0x319cce41bcbf8bbdad8077aef40462497ac929604a403ef883,0x271f4f681ec11b1aa2168a2a553d25b02728067cfe8f1c4c82,0x17f9df45c5f9aa73aa6bbfeef814a89427c8cff82,0x1c87fd634edc26742f8bb7d12736c119a2483,0x1ebe1364081ed06cd4b843f81305bf1a81,0x171976a3ec124d2f962b782a7a2507681,0xa4ac6dba1b8751b99ef2eaab80bd881,0x47ddd9da0f0b73070a1189f92c2f082,0x6987cb673a1230bc5aedc27c33820bd73c95deaa8c2e405f81] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x720 : RangeOK 15 data15 1716 data16 720 768 :=
  rows [0x87b5d26701a103b2dd126e828b281,0x36f736a40834b8894fb3d81e07e9490fea9771886139fadfe361e3d7e4f67281,0x1faba8ef301b7698df6e19c7a15660f58796c3237a95845cc6dcbf54a649419d1a680,0x12250b068f5d4acbdf55567d600ccf860a231beab3ff19d11e0ddd81,0x30c607289e2546b1650e1259f7454de6a0d125da81,0xfc7623e91b988e344e6bdc25fdecb5281,0x7cde95d812d642f4fcccbb7810c207681,0x17be2868bcb557400,0x8446ee66dcc215ce2a8c8e458624882,0x5e756d82d2e95c74fb732878c84e181,0x17f6e8ede9249e1e7424b845084,0x147a400,0x369433546530340f2148345285c1aeb55ec3438f48b7b196d704483,0x4d529645538795564b98c5b7ef2aed0263f3a5e0e85b882,0x580217f004291b74bbb7a8d4482d2301a3f1b0dc3977d882a7bde5d734af9984,0x46202bbb517f1d8ea83439e56aa0816d7b637e1e6d3a8f0de87031102580c1af7f879c4bc293cc02b696b983,0x2d911378c0202471fce0cb8400,0xee53a145e934e21e944ca7f0272449656fc6a1129fd4247401e559257f85,0xa79817281,0xf04ff6dc8fc3e8ecb5b669b560c83,0x19e1a76f46234155358cd083,0xc95f2e6f5cba6d7c83,0x325f4da509f69882,0x1c79b7b50145cd0bc7a235f7473e8f13dd40b86,0xa552685002cce4a8898db588a8b9f0ef383,0x7de393570795ce17c8f4b6f5b716166dfbc4c83,0x53daf9e6b803fd27415582,0x248954d3700,0x2deda84300,0x2923dcdc6ef56795090b07ecdc04537560f43a5b435268d04c5979bb1f974dfea5688997134881,0x2c038429661dd30b376002f83,0x3dcf4bb6e87cca327bedc924f8f0582dcb88217da949233cf2fc911f381,0x4253228a97deadcd23ca97324c3a615d7adb383,0xbdb0d9e34aae9974506e2bd9ed6ac6b584fb564d74bde6c781e4983ff8ac3f3221f03c5213f4f4b2f8481,0x19b3a39e840c27e35d11838f52adeda631e6f8dffe0301ea94247d693deeca5772dcdf18c8cc26ba6e87474dbf5a81,0x27b4a08cecd1801d044e1566033d17c2d5809f77dd7d52c5e5ac8e44d79d726e443822f17fe3d1ff480a7df799ed175ce48a8466495d3f50dd968edc5f6d752685f5e49e4337409d76fa64480,0x37cbda3581ee69d79a69f8da4ec2d39e2dca6bacfebb545f1e36bea14c07b104809f5e01726a3d181,0xa0cbd20a2f2dad1ba0e600,0x3b3a20b92235f1933c79b08c049f99511982,0x3640c31d717fb2daf72dfe4581,0x212f4d121e10c9a1d06182918df7d4a9b452b622b947583,0x15671ae5b41663918e410cd1a87382beb866523e3dfe0748352fafebf930f07c07783193f81ea087dd3146d024897f3b2d546de6f2c36e9e03535d239d341c6f7ae110b8024f94d82,0x30074ab8077553ab81,0x5dc2610213d68a72092f2d233b4f0c2b3b9b32ce3c50369334f51689c2c8c5712a1b9b5f7aab8140ad2582,0x2daed367a12f1689a08c3550ed01129c43c7f3dba5275d5e806abc0790043526efe2a72eb6e5250d858c7cb6f49d77f3d870bfd1d3f4efd71826dc80f16e20290f2d1d14a541cbff5e1e7e382,0xd577d00,0x123edfb6b81,0x7ef3238dd84f92a47a3b2fa01cc5281] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x768 : RangeOK 15 data15 1716 data16 768 816 :=
  rows [0x1949cdc651f65e6fe25900db7417eadaee4ba9945029bcc599ba3c01f63deb16173063b0181,0x9394e699ddd62bdc3fe0161f26196183bc897e424ea5af465ad5f35281,0x23ad0757a3131c2360091eff36dcd65c7356ce86ed0ce2333bc0fcf382,0x8f425167f6f72b4229f4bef277ddfff580aa5634ecfa6717d2dde700ac36828da8a8083,0x1909590a176289594cad950719a9bd9d744e81,0xd47d783248776aaf6f5cd2f7417bd3882,0x76b6a5da29d6cbd2acf09d7e4305566c65d653e6ed2f67751082,0x6b17cb645d1fc0b3fe65970f5f140b36ad794297521cad31c34e4a8836a0a0709fef0757ac76b178c4d04197859c5a5266cd11d95d4437580,0x6020032c7cfa93677ef7ef74ad7f4b43a9be0d9e5bf481,0xf220a4a27db34cf6ad76fc082,0x250d505318b43c4559982176d0c3c61f86ab4b43f568c7482,0x1cad95f3366002704982578bffaf00330c43ea4bc9349f4712b40b023f9d9fbd588fbad6c81,0x13a0fece322721ce49f26d781,0xaac2d32b60c7e500,0x3c2f7c9ea2c0c2b4dd20a381,0xb9c35a75e8e43766279f28b3b95a9320320330377e4f3d6a6f8d19fe78b59981,0x14faa758e9c9a99fd7018547bd2d882,0x8fdf4018398e7fe605159ef033e51c551dfca75c82,0x59ae72a2236c9fec533cb65c441440783d4560db9d4183,0x16e0ff6d048371bfb78a253c53c2f24e9d416ee646b69a4adaadc0848bb3a40e3cbeec1d8a769b2032337b6470cdb65f6389982,0xc79915456cf9dd044a83394cc2953e83b6142985,0x5894b5c02ca7cedd008128c7bc6659e0e3c83,0x105d623e76dcf0118878515b5f59bc55dc38e25f3f174f192a7fc882,0x26d4736ed96f33f010cbe29834a55f5fcd74c27f36060edc82,0x53d040fee86853d1e997ad3a582,0xf6cb3710e484953a80b1a46a0346b563fe67821d531c882,0x76cf00654be48a1c6f6dc77bf53ad220399bf9a33d0eadc86be2cd9249a682484d227cbba449f71dae3504b507fcea6e2b73cd76198a9d8320be08d3b4b079ddfc70e32ff06c470e180,0x5464dabf7ec7c15f965161ec65db28945200638643d36d214c120882,0x375e09499b307c3d7d086fab1c2311c7ca3cc83,0x1ca4ac78012e22bd01ededb52fa33efc5b9bf0e34f02e2c566defbf583,0x8bc4307eaba7efa43ea281,0x2d0ac875eb8df859ee6b0c29abb01a33c7cc14572bcf7e7e06ef63d5c9274aab8500,0x153f83ca5459c78d56718cb60b7b29b0497952bbd39c0b8b9090427181,0xbdb478f425aa8a450dadec2e1c8489f4ca48281,0xdab0a2e85c14de8fffcc5d40892b96882,0x5a027c2e4a5c15611227d077b56d1dc25ba1a10f548b7a0107aa914482,0x97d49da9c32615365ebc4a428ac8a3c83,0x27bd00,0x69260ee92d22f76186d19b73f0017a59fccc8033482,0x154458d4867cb3e796765624e808bfab9959ea53c9fb723d33c46a0beb1bc9ef4a11d219015a09da48fcc9a46eb7d5a3174a5280,0x303100,0xbac86707170bb2177d8785017119038b775103c7d0316663d482,0xc18610ba12edad020f6c50774524cd3102409d382,0x156e42b53cf419cc59828895e7fc0dbc82,0x4031be840598c6fb1e5cb3d856a0e4e8e01125bd5882,0xdb071caccf2d4b1f4a1c6b5b8881720244e1319c441763b4482,0xa2057872bf2fb512d333288d149aab214b1519934ff4dc915c9d082,0x4ac62903c32493d5e85c4214dc605288df70bb3f64504d281] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x816 : RangeOK 15 data15 1716 data16 816 864 :=
  rows [0x77c085081ecd569e4abb1a65cd2e0e8df577bdfe10d71831f82,0x24260e93d9c25176123e3f57cad3e66aec3bb73c4796a711dd88b13af020f4c9beba81,0x6be11dd83281d15fa08ec8908aab86f147fedd8a626b420c462ea7cf70592dfba2ae6665257f48a0a547e14c14e108300,0x37dc00b29cdef8acde599f35d83b81,0x267c1ee7d846654c56556c600ed9a785b130f06c90a7ecdd4b1061a8969ec9c281037cccb654381,0x50f6faeb17e1c322ac35146a4a4b6f67054337cc4a67888de90d4d39df282bd33c194482ec8be48e5045c4c1c81,0x77326565ac044b9e3ad6a56ec8460cc3a26890cebea03c2504d5e1b8e9481bb66f8c200e083,0xfa03721a254cbfa8b7a45bd7fc8334a6b257a504f995ff5d428ba91262177c4104fb4c2632aa4f3b81,0x1aa6735a088327b2d81,0x22b3be55288885e237f042fb579a547f6a676004eb63c8e94fde141f6a3f910fd324de95a91991084ff36ec8e3b28fbbf79a421b6061b4c414caed083ed4ec82c5002e3df71b4c184,0x136298fe4c2a581,0x14bb379caca467688781,0x13b15c6e0adc381,0x9d43063ecd0a8211189d7149b7a1a370718a944580,0x1a5a0be2e9facc44e283b588a0aaaeb3833911214f89a754e4b2b9d6fcdd4cc803d70263d76214f79eef213e7ae7190b69c8c4beb9f153a84d8c0dd5672dabaea40354e065541e30410f2306280,0x54e8d01b9f3d6a7a24648ae36cfbd2932efc11c48f42a86aad61dd07847e49ca50620737c8149a521a46116c9e0443480a46517915c15d1a98c11f96ec01c16d2f5818c9f84a80,0x5f3487a2926208d43a0416dc4e36b80fddfb124d0d15bdd5a6a781d8b8bfe59d294fd5ac385900,0x72a44a0baa3c7b67a7c9f9eee2045b2732c9301eec392c65900,0x3ddd0cf20602edb5a220b1ea1f565d8ccdf23e6001099158c33060d034897ef96550f5a176ab3381,0x76acdfb3ff3a70cdcbe7dfc8828a99939100,0x41ee319a29275f3bf92f82,0x783355bc7b8e9a4dbbb4b381,0x44fc07c7d2b80f59924c5183981,0x18308f84d954b520181,0xa504f6a0f923ff822988d43aa181,0x29c78c5979ad3580ce42d5681,0x51c9130763214b4d82,0x6db1d61bdd7cef6a25365ac2c58e125db688e0702dc1f81,0xe331769ab677c2958479b422043e85acada0b7242768e5aa3d7f7de3bb757af4a776181,0x340256b0a2e5e3381,0x1af890f9a293f7fdbecff8c8571f5b638f4096616e98a02d04e123e88e9d9cf1a79a8b5d0102de19950d84,0x2a3a5e014b384569000f0829da2583,0x59e5bbc5ba1b2c8641359f9998815a54678954ca7182,0x4e5dd8bc6595ff1e038a2b18ccb54fe4cddcc25c6cca244ac6de44f32871587066de656195a5a719739458a250693a02c34eb3b516c3500e3e44e09cbce9196210a2b7d25fa84842738d00,0x12f7ca8137b21c93f63cb1d8ad372e6a3f9d13f1f9524f9d4047258bebf64cb7cf681,0x10760419bdda1800,0x1e462865436a7e6e3dc720639a6e14f0b185cb9b8481,0xa31b6ab4a0cc60e55f3271c17088ff873f4920b63261e1da6466512dbd6df281,0x1a54bf0b9b633913d270b3e345bd6d59d9267f7a1f8a1b42ed1b6870012283c7684dee0b8e049857f07f37cee1e946686fa749ac25d44a381,0x1fda9e477f189244eb863d67b2c0f6dab664490add3261d13eedf2cee25f5ee56e8ce90c482,0x6fe8aeee312104dc9442a69b4edfcb31f94101640bc00,0x1b8530e1dd3b645069e13e86eee968d1feb977573f283d5ec6cacfdf6d9a6b681c7aa82d0b3f0fd01832af42b52af0f214845edf1bc80,0x2b07e380f408f7ebf1f59d30281,0x34d479c3eb7726fdcea03fe831f06d3852800,0xa28765aa3ebdd691ebe281,0x32b48a789d496f4dbb510a77700,0xebac135f4c0b30fe4a8a14bcafb0c0e04c4af5a6640cd2c200,0x189a11fe36d4f5b7841f61eb3310b882] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x864 : RangeOK 15 data15 1716 data16 864 912 :=
  rows [0x37b0d1c9b33d89fb7ebefe45f791b24f902d33cd81,0x3432f3ec1b4b95be6b36188ad342e6b2a4b37c84ce1800,0xbe1c29e2861795ae186ee18e2b3764eb2b6ee6d629eb0b11ad0c820baf651ed66d3800,0x2054901d70aa144a793a5d1771c681,0x1a8741bb9de7865a7df68ef8d96da3dc163ff00e84ab90249438937a6733af8ade4ce80,0x120a791f77127cce6f7993bc0545bced5bc8b0ba9dd35788d4c29600d81,0x11cd0e1396ba49b1d80e89c862741521c8d081203036800,0xd972b52c36ac47cccb855f1e7e8cbe9ced017bf93dfda421162fe66e8beb44661d62cc010864a73ec6305981,0x39b3e0777d16eacdadf82,0xdbde6df3cd56b5eb74e37717b200,0x47cd040681fe259362da81,0xc815550a44032c43c94881ccc5b03f7a7e0d8aa31992653922fe9a4e2dc212e2646cc2730821c4894c5df3975e3ba4b3c3b47940381,0x1103e184183122d4d6c784ec09ef96670f80d6320ff60c2b70f9a17731caa9526083,0x165df9626c08a0bc675828b4846d2547ae06881,0x26513698dce898fb2ec5a9d00d22fdc04aa3170104fe829c03969225cabda120e2b82,0xde73f780178efef771f0a9caa3383,0x22ff4fa34d5f7bcafe444d81,0x76b0a12d729c730ee3b908c887ec00,0x45da4d7642e762783c779714d7e3da3302c80,0x8f5fea80afb2acde021f82,0xd06de7de7d2917475e2f82,0x1e8dc5ab623f7321ce7d83,0x83e466c07acb3d34159f891f3b7c55a87a98c77ac24ecd3ed415898ccdb88aeab8a82d02b170bdcc7b76990584b86f22c9b54129a571665c0e3cb694b80,0x22cb7ae4454ea0304bb9aac7b51f9511fdf67e200ed36cc72ca277fa87870553d59646a39984560cff281,0xf145dde78ab426323508e47b453c73d6c84151343b62d6ce1d84861bc88c1059360ec0146483a1b781,0xab52836ebb93178ed5bd52dc6d882,0xb7bfb3a7b45df1f0dae66873a0e481ab3e827f3c6169e86cfbd4c5e3dc2ce81,0x10dc3f011e22f057c381,0x11cf0df1352bea45ef6500,0x19d4aae3afdb7cd0a8d3ae18591b49614400,0x7e847f618d90c4f6cfdb64b187d217ff7f763963ca6434535a19a21cd7ce81,0x47fc6623cdf98900d7c2b1751620aeb4942fe0e9b879432e5d582,0x2f304f1f0ef37805dd0d5b9c9d916bb18fb6083,0x2f79d4ab9830b98baaeb7cac1042f3753c47c084,0xa8597df2f64a5b275519c2f0532c0a2823e3db426f06e3722e4de722cff94e8a890c58997d6ad6537996d70180dfaecc79bf082,0x86022e741d8065f375a36ab0037026c7942cbe6742384c3c8f110bac54eff01a7929500688084,0xa4be0a91c5f100,0x7ca17ba83a6a9c600413a62b6adc838345585f54e297fc882,0x2211c7c0f10a52e79ab82dfd200410539b51648cef152a5ae5d4026ab421f787ef3a6c2dfc9d33bcda482,0x9edbb6cec7bbc4a10abcefdb97f64b7baaf875acd9bac477d05f9847b11a56d080c76841e960c76da34477c604960e0ab884d839bdb01aa6dcce122c9695d7f02238d9fef9fbfeeb6646a94ede105766a1a386d333fe463417f421681,0x213c284b4af0f07ddefc5d0564ebc7b4a7e33a27f907988e79b0ccb09ac0e8990882,0x5b2d6546eab3d5a19d9efc40de585ef0dee56512de91fd2084,0x148fe3e4b1bd353cdd54a50a64d1b79e083,0x112dff4e9bfa885dbb1550331f69b7ab7af1ba7827bf8649b67a517ecc34f0fe1dfee4e4b2b6955bd906a7d4d125589294fa9c6fbec882,0x201bff9034d2e5cda6022d08aea2b98be6f8d0b081bf81ddabc6c27f2b6d80f5645c0725fc72629943dba4646c59bececdaf84ed9ce14ec584b6e083,0x31139704a2c2e76c4f4684b4dae1d2f184ca2ddf9513f07643e7b26eef0afb2b26bae6815d6bd84,0x2e548d43be539ddedea8171094d59f566be33229a6b186a11e2f0ec0a5742652e5f93f70b692bfba8ca02da155e928ab437b7084,0x34236d023c301a58f3f0e4951083] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x912 : RangeOK 15 data15 1716 data16 912 960 :=
  rows [0x3392dc5189e9c884ec92e0ca949ce32adfd15dbb40e4ae147e84a084,0x36d0c8672899133a0f0cd7b69948b5a969ff2f5d23ccbaede9f826970f9ffe23c7dc706648456d9fb750386716b85,0x6ee9e18585a1a5584194a7e2b244662e73c3b72d9882aa9f5b45115e6e498503456361494f67dc08e014f3c37eb63175c552b3786,0x29ca1c7fbd301300,0x9da6d2a8ec60eda76ca3182026fe1fa450085,0x286d6df3a799f2cd7976162aac57b2c5e40c97e33323e482,0x415d7ed92a141e9cc384acef33a53880,0xb1351741db41e0b9ff4b7483,0x2fe17e0ef49190549ac13e435ab47b7195ee02bf6083,0x431dcbb4b53ff6745a631fe81,0x3a0d054f8e0f7bec9867642d13cd7d62dbf1cba1148bd2e747d6366992a1e3ad2de335175e90e85a9ba02f1ec9bcd382517692873d87ba772e481,0x1285b6b558c7c727834c0d44574c31b5c8d1c42836cc4ac039c87e083,0x6b93cc7c61de706e0ccac6ae864f59ec14236cdedea99277b35fdf8683eb8e771208a828520370ca8f06ede39949236a5082,0x117764c7cc9942cd4fd9690dd46f52e81648f25f217ed044d5db9bd4597919a4fd4a4086905ff976a1eb4391d13866c4107c74c089a0845e75c48b6706a2b531e80,0x592b361c4ad9c12c0a37b9780bb0e5b233975e74d29e6091bad7d882,0x30eab788f25df58b9370bfe55b69945c564264e45ff608e17876297d42dcb1beeb25e2433629c88b7622c8dd7178740b1788951b03560c81,0x73ef201e3d5255382,0x94fc68c6f45c650c87a2fe7a05a98896dfdfffc7cfd82,0x60a262d34452471f1518ebd41b6782,0x4b000f53a48d711bd94a485ecac5136a783,0x2b304864def787e935310564a6030e79ffd03cda3e3a28a07f5e9364ecf81,0x1f31bc6db19730bff9b5a93b14c79d47a646f56983c908fe4d5d7de544ff85b1ed34719e581,0x4db3864c9cc8003702385ee9b8bde1a77b381,0x5808ac55254f27ce6414ad07e5a8fb31913969d882,0x188b97f76df53b8c339c7cf9f69d281,0x7847007826bbda35774cedbc0db194769811fff32b382,0x2431a6cd4584eb975eb33e3864037ab6f22081ce17ab8edae4193382,0xf386bded9e676f0d65b4480a1f691cdd3b430e182,0xef06e31e0e6668dbfb3888183132b4772296824a0d7afbc25a81,0x619413154f7591581,0x10338f93f0740113ac3f284feb8605abe1c197c6b16bcefe4d0d6b46476203bae34b82bc637e719f22a98eaec13d02011117adb7beb7f7f74b97ddea0e4e4bb96f3dcf5180,0x2c4ea7a989a653b84bf79e481a6d86ee42eb75098eb82,0x36d91980cfd11bc019e9355a878de2458b28cb033a0d304a082,0xa5bc8f1c97ccbabd527db4017fa87872a0a366bcbd4722b83,0xc3b5b6d5ca50ade3ad9b8472dd72606318f86,0x122c55f50779a8a1ee5ae3298dbdc6a26041d138e6fac689f82,0x10985690d9ed48220a83e8045aeac658c67f80d583,0x19dbbbc4aae6084e94e12c27aafbc782,0x5060ecb06fde99ce3096ba821255b23dfd83,0x22e058534081b98a8bc8d8aaaed7ce970cdd073db2cd03d22b4f185,0x13e18dbce60308b0281,0x3403120ce63d2b00,0x1f62e078835399e7094d29b571f3845427b085,0x54b91fff8269b100,0x19b6a2beb8d2c12a73e1ddd5652f1648c485,0x5cb7355ae04a7c65c7510efbf11ee7d85,0x53d4d6e2d57dcfc0b12e3d55d8dfe1bc8e64548910025ab3c03d468027f1787c0f32f02d11d9daff2ce3c2e282c84,0x184aa9750af5e31c083] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x960 : RangeOK 15 data15 1716 data16 960 1008 :=
  rows [0x184aa9750af5e31c083,0xfd46bb9fd592cca2bb681,0x5d62ca1319c04e95f81,0x6bace8b0a00,0x27123080b06aa47e1eb4e34721b84fddf5e195b56edafe942f07ba3282a9aa817f3b5985eac83,0xcded219ae3134dc1f68a81,0x47c519db398beccf1ccc5ae91bf03d6c8c519d6cb2c929978b4817ac7eaec869923b1be530f8c083,0x5567e3779e9323ea5e4c8315869e8a696245cebfed5f5e0eef28eab8e671ed543328958588bdb122e2ae8aec49c2c1cc46f012e5d69e1c823aa6a127b20798a3bd3c4f9d237862a1bfe7c8940f2164a253b95e0cd079927c0a26d4fd083c257d598b9cd982a791b32bc03d44937e9a33c86ac3e338dc4fa0883ad9b17e619211856e38480,0x113ec05b8f6fde187499982,0x1d41870bc16f268b6a000,0x18c91eb87b72b4a2bd81cab911347b9161c449ebe61aa97fc84,0x141747782292a0979cf8c0c18c4ca1ab7adaa05ab2d0906ee882,0xd57db6ea0a387d903ca66ac058720f3038289704a78b4f81c9cf6eb8a62f827b10d01f1e4b4b47217ba4f40a9dded2f9fc07a4611a3fb500541ae58009566a993f1bf60482,0x2198e23a2a7f32fa8df9d63dfd2b02c4bc5ca3068a1e255c2bc3d69669dca81,0x8ead178b146e8808c5f57332fca81,0x46c5340a6284bd9ac49b5e35f4590054b2c70e7fcbc9b018f1c2c65e5e704009595acb9dd85ec42a0b7ca24d6a52f0c8c33408f4b9ad5d56702bc760219cacbf52a3c6265868339ce8c69a8bed2809946623ffeb1cad5126356ee9914c5b056defe092c895afd0151ac60c6128ca81,0x4300d88993db003980b3eaba623c1a833ab521682,0x68f1a7b0a364814121f5d99062e92c307c3998b07bad7617a5497ac83,0x1ccfc1e741b1699cf1a388e882,0x6ae0a2925b7f54c8e7eecce7c42805c67167b8cad0837dc9d44377188246e88cda7519577650f46083,0x20412e4660e8abbbc255b987e767f23d3e13a739c991fc12e8e5bbb484,0x1b1edf2210bf338c78551c83,0x1522ae3f8225583dfccbb99c2b019bccc76cb0db818b9f751f077e32a23add27fd2b312884fcf598c6482,0x5f38f4635b6c92d5858059097d1f2084,0x1542dc74c93867ac0b85584e387033a7f2618e9c85,0xfba000,0x138f4b7311a8f5da700c1d856f6a73b8377fe00b758c8cd07c5caedbed8bdf2c0482,0x8db0400,0x3431aac7e8e87b97b7b23c7dbc334a81e21479ee527829083,0x566af82157b17625b720515cdbf8f87186428d2420563c86cb1e35c8fef076351e06720ec6af82,0x5a32bfade513687f5c2eb9a2649ff9bb68b117a1f3b98482,0x48c524ff9d33b7918d253decba8f69033c252ac8abc3211d89fd88a9d9160a5cdb1482,0x102ec905e9cc7c1f000a91c9a6d8ac54d21d2c7a08ec8f66e0ac60712454a57a545f393b82784a929c7d083,0x92b162b433b1e5fd47f0584bf8659c8fd18a8e6483819190faca2972a6f85,0x48b23083bf972f2a5c8076b2b99cbde00eb089b407527c85,0x6236000,0x12fb9c00590b636788614a39821c12231e307098d464e67e27482,0x18117a13b1c655d360a6a0d7f62584af768c69391f225c9766a98a97ac83,0x9c1479dccd4b9819e3a2e936ab72952406c372c91954403737947ca7c2696424153196f8a8a09ddbbe591440c6eebac45416741f83,0x8c02c57b56939a616dff5dfb9dbb4af3894f4cb81018b42d70219984,0x5e1a2a5ec524a93a37bc82,0x1ae124bd78bcf5c2ae027e063d53f8c48aeb2f1738389150a0e40c5e798f62608fb60d3eac973776e711dcbf7fa0d4dde15329b79a42f69bcd56deb6834a09e6a5adf15e87968fdcb6d18eab8e083,0x607436d1d1162062611297d586c77b83f6dd0a4f3a9cbc85,0x3658b95ef1dcbe55d422d26420351e70394fcaa634a8f87,0x8873d66172e04fae11773e8f83,0x416a1a7781,0x28a1b32036fef4cc955498d4482,0x4247a47581a6cb526a41dd1858024f82] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x1008 : RangeOK 15 data15 1716 data16 1008 1056 :=
  rows [0x4fb2f1f6ab6fc6b3d92582,0x6c3c4b5f7ce87df8581,0x552a69bdba7103c782,0xd2cd9bee20176b95df3bcb6c89a4ef114ba9520e8c604a39cd2bb320452bb7a83d982,0x1353d0b6280019231b3a2098edc79a9360cf595427f6d4a4028fb033280b2f0e8357ac46241168ddfe3d4110206c82,0xffb814f6c9b06398de72775a394090349a36fad673e735a89ebf00ec83,0x54613129c5db4ad2f9500,0x1494759573fd0428e9bc011cc82,0xe30caaf6ef66dad4da4b21ef1a6fc5a9a857325083,0x137cc9721100775a0a455a4eebcbc19120fc4846bee5d136ccbd4225e65410cc6ab1f1574e435281,0x19439d3281,0x4e86c89f81,0x82b79f07631dc02aa434443bb1fdedf50abfdc9bad58eaad4b655370be548a4929d377184,0xa0f6de5a117de0179d381,0xb04ec0a59be93f43849184435cc83,0x2ae6b40345bf9583,0x48a52ca4b3f67391be8bd9ad0f6282b060190ed147efa28d261019deb0319d993e91b830013c71b583,0x410e9d582c22406ebb698ff881430e16e4c950fcca8311d584,0x43b7b05bdaced6afb0fa50ada4ddf98584c06d083,0x1ddb000,0x5f701dd011db932150d6d1d09ac5a2a42a897eae4574c82,0x43e69905a3320184191081ed56d7c6cffbad7a4dce680ad0c716b9c09bc406c28da32b532c1c1c435281,0x389e75dfc3396d416f779cfa354b3e4e04f38d54e480b0d18542c5b5c6b86a6bef26fe9baabd47dd43a969739ef8b5a961b1661253c2b1abf381,0xb51414493c836f45175dc88ad485139a083,0x2744833b8d3b0e6e2fc6b30c921f385,0x703260f08917eab00,0x151249ee8fa139882,0xad7a146e62525ad228ea5f95e0368084,0x4fe55124fda5d86361bd8996a9a2d384,0x7aec695126ce745af0c843583,0xebe5dccc104cf06c07482,0x163c784e771ae121aa40944234e37d3d17b67b2fbeb49882,0x396a6ea9d15f57f43f482,0xdda2e7600262605736d2c1ba0f6d1b949d941c2d083,0x29b32987df7dda7eab79f81c1811aa531f201fd675a94c79882,0xa25f80fb8d3d8b2f0e80c8b51a75eb0af1ddf5ed60d29083,0x23fbf1ca8cf0ea3f2d4ba921c90e27325db182,0x383bcf78a40a40d47db8186d856c6057593b49c2a8f83,0x74edb59663f625cb74e98c03728125f9a0c1c63f6743bef72748069b4247aac8c1aad705835566b01e88e249a9b6214882,0x306a7ea1d63feff5f02dfc97486bd4264fb2582,0xb2cdafe4f735ae03c7a5aed141dfe38150f35a09c23bb7ffef42181,0x1cbf817760c3b431c45b58a04350f32fd4330aa20882,0xd30d20b965ea1fdbe2d06bae281,0x1169d328f1a1d7433e18d52c3f5cc4290d6e426bd94775bc1d686d7bb01fc4b23644c959ef5d0440d9aa4ddb590f67906c6344b577365cb332db58efe2ef6f0173c1a6297034b96baa729ca00,0x8f848146cd66ffccf55cf0f02ebc003c1d9b4dbf8a9aff9d7d212538c39ac962ab2174ed37dcacc693870d139ba8e49cf0d6b08661683586a8985912112da29cce6055bde4a070511b81,0x7c05614828d59588d1fa5ca2cfcc92e3655eb86083,0x1c5838910943347b3e163f62eaaa8b1ef6257336366ca3f3ce8482,0x94238c5e422f18818165451f23abe1a0e4d5400fe8c9f068d81bfcd882] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x1056 : RangeOK 15 data15 1716 data16 1056 1104 :=
  rows [0x3cd94596a6e5ab250f70b54dba2dc281,0xaeb628a85289d90e34a91e4c85771a81,0x6bcabbae18f6427ccb04608e37d79a3cdfc8f64fbfcdd6a86bb62295bf58ec2b82,0x629f6592bb57c6e25e95043a301d55a291a6087b9a44399b05bf003cab93eef93c25ee7976595538d1a681,0x51edbe774ef40900,0xffdbb60c108ea54b29818eee892d037813c4ff7735956082,0x2f483df416d5964c5bc832c2c67c66a244fe41da43a65a73e18b8ee75d8f4882,0xddf4a3bbcd3f8f4bdcd28a1b8339933b4c553588b15c4d3237d513c074f61640082,0x4f504f70121e1711035f27a4dd3ba5673d0561e614a885882,0x259bf71b21f6edc24bf72d91652201cbabe3040530f43c58dde36fcf6e60f2a8b703bd3eef2d632ec82,0x5c562458a3cd4991ab37aee5c8b4ec620aa3c376ebc7787faeee6964b774693ba073e3c90416fbf2d4c788a7a7ebb0d6c81,0x29e32841981708467bc708e2c0bafc84,0x4549eb6bc1631c083,0xfc112dfb8ecb2565eacb3763d69e4d5b2bb3c200c19118b460509e083,0x1b7b66f31b159ca353fc40d2c99f99ca53574914b9b03c661c83,0x53de5c709bceee3dfc1528c480c0d99a9722d010233f6741a87f0882,0x51336bc5426ea0f264b82e351c83,0x4296a042ca400c0840e27fa520889f67482,0x221635f22c2a867ee9ae24b40acc84,0x302a9feb7c190b08a6fb9ccc84,0x14e5992d0d7f9e8e718c047c042e2942a661cbab086,0x10bd444911931bb3c83,0xd0fd86a4b494796d74e4c0083ed451c83,0x261f9c673cc2446bffa10457e5f1aaa5ea0da0fcb02af93b5c3fc0ebe3aa301c85,0xddcbe3382c3966257882,0x2c6433024cf0c5b816c3c88aaa07814438904e6550084,0x10f542b1cf64451362d51aedf888ce4a5be86ddfad95346a7f0a8de1175368e5e75ff9965c0cf084,0x8d3f238c29608c4ddfa6806b0d2367906b2b9f55d66ad3436fbbe0afb23e07151cb2a05f1c813b60b11951e534f5c33e53914b76abd0598ccdb56db35b2083,0xef887ee90a6c185de7482,0x431df2c952a36b06a3cedd083,0x1e2c6dcaf61130e292248e65b427ae22f0c6940645119efd0969e8085,0x53328888660b3f956592928731b1885e03f984,0x26f74e86aefc463df7880b73eed02a962dc2b2867e1f0129c85,0x7d45d7bf00b5ea7e3e13a7ec6413ba35b5d3596c0883b00a2b0d8674459a20525dc87,0x17a20a41bed0fdc84,0x6ee2aab981,0x2cadc5be81,0x5cb30979640ec8caca084,0x4d7716fbb594ddfc2ea184,0xa6f1f17a838d771ef79a7145e9aa938ee18ed1f7af747b851fba49cc011bdc45c4ae0bcee04369b7c6cf86,0x23cc08057a0b2adce7e9550f55fc19eb85,0x1b38a16ac7bbfc9cd245ca549ff1155949b8efa05ecf39111eb63bb6c9b29c85,0x3ffe3da53a2f40ac406194a174fec4c69b6bd29227463e59c86,0xf697d27487cfd1387e7bba91bf5e7e12d0f6ddaea7e511781ef5c881787,0x650260b4224a6d080482,0x2e46c70373bda9482da7ce63a49555f4bc47a41f5b5e8911d5db087,0x15864f2120616781707016e29b641fc405aae842ba297224b680d351bd65fed954110110f71dd261204dead0087,0x9f207681d8c9b06d91e658e891d419b294fff85a141915b94b419c8a] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x1104 : RangeOK 15 data15 1716 data16 1104 1152 :=
  rows [0x8944d6d2144f4101083,0x4ff236181,0x672744580ea4d2225fa9eb84847e7d652583cb0a1381,0xf2c6462796c7b71e53d7300da9460d8f5547ca46482,0x1278e11ce6fe2a5448cac2542f102a87c85086,0x2f1e9692f6ff6d903713d44c84,0xf0d626a81e19984fa8037084,0x4c2240646f0899d7e1825a70166363482,0xbf8438d7afe3c8af7abb88c1435f11a4d8b083,0x60d7a8ddd00b3ddb491018d5d720b609ec7d97a2ab3942383,0x9bf8d85c5809df7de179e0ea757469c9cc82,0xa37b4e59fdfa45c32eae3407bffc10785ef446c170f3263e4c29d0d20285a6050b765483,0xa35b7c00b4eadd6aca8841bd3dd99352998ae9a9281,0xe1d0af495f59d25d3177c27149851c220ce9d1882,0x5600f100c83224ed50ed681,0xe1554101ca7afaa9fee6b7c4a1552a21c2a496882,0x41b270a9dc1ad620ec679aa657187070eaf05c7a84f86af5eb4482,0xd8073e70edc17f9a83957dd84849c4e47a59081d3a824fb2033b832882,0x3ebbb2e7b221ef5a0266bde814197d0a8569d1882,0x8d92eef98a274f8eb913c6b127f0bf62d40fe6c209a7f33c4bce538a8f2a676fbc72a4ffaff67480149180,0x18123b0b16d936e595c085a91a988cc6187d5f99afc73e7adae5155686cfdd82,0x655106d297dab0047bca64cdb3b5ad100694001520f7653b7f2c760e5798df2922e15abaa65696aea9ec84582,0x1595d2d162cf87abaf34ffb6f87581,0x13bbde81b49cae35499b04887efa666c7f0f7268fabfcc60e1482,0xac7c589a88ec6fcee3352f116bbae5b9af41b8abf6ee2de0db6922cf96e11b51cfa23e6bdcc82,0xf14544a5a31168b206caa681403a2cf4c43028f1645e4fa57ab58ca67e733ff6d90edb76bf5cbc438d11dc169d399d65d2bdbe66d87678624bf81,0xf4448fdb2217c50bcef654fd2bf1aeb5d82,0x3c2c7e2fd691fe50be34524eb092a545eb983b69e088350cd1e3484,0x1824457bc900cac340573d379a0482,0x20b15e6ef9c604a93ba5d3770f389658ac490ee0882,0x13195baf944aea6516e798670db5f2901018c3c83,0xa0e027dc8b7af4a41939a74887743aca9310823281,0x15e2df3fb60ebbf3bc53d4446193383186e4d5324c8630d6cc71c5ea63964d359db5cc43ba899ef7b0787881d4081,0x3183e50e49a6acff0203ed11330e13fc5a05ca674adf4f0418d1c2b8c6a69d748749471cf11d482,0x1d2e196e9f374c3409d74ab30e89537b626680f6e2fd83,0x184c144c91c1a571082,0x1fb47e4bb4f57b5f16102690cac31c5b7483,0x2f6dbb41a9dc699db7c6381906ccf2908de79d60460aa30b86f0b22a1ff2238f6c06a6a3ed8db5e6b1cf157a98379ada8efd84,0x228dce0181,0x76b4970f5e07a3bf4dcbd6027a08c62293803183,0x45a4811ff048a0d5d9d22f7b7f7b27892e5872a00bb25fb47a74f60e20a2404901aea9c44abd063c68392b4881,0x4c893ae319059432d17cc4c8d5c9e3637dea0368b71b699bebec8b91d082,0x2cf7a74e60a26a145cfa4183,0xa351ec1a7c3ced443e6d073ad769108d5ba814bfab81a5f19f0bdc83,0x473963c39cad9687b1f944368740ccc85,0x697fd67d46fd700,0x876a3fce5544826a253672b1882,0x1f6447821a1dea911124945eb2b8f8b4db31b9a15ba24c2e6a0df46950aaffdd9cc4ac59b9f27b3eb18bdc1fff598a9cfd4b13381b7442f998c82] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x1152 : RangeOK 15 data15 1716 data16 1152 1200 :=
  rows [0x8adba27912e23933c9afa86bae401eaa53dec634fb0184,0xe3e58e7085f0a11c63d617ec1fc08ba3cfc83,0x1c5a8e8dde1c4a7a1e91d56109183,0xaa1d319ee0d765313b7c67541281,0x10865a14165f220464f5305e82b1fc5820e016d36b9abdc8b083,0x2dcb4009e93785f2ebc2b9b02383,0x23f40d2fb92ae77757ac72b4551df81,0x14e4667d7a352c77a11693e8e2f96b35d285f69d6bfeb470d7dc3983,0x1170bf7ece17d525184e1f4953b58ed08cb4235f71bfc1f27470980be6bbcdd58ebf390275a81,0x10c90376cee4c50ffa3b572bbff392d9165281,0x1ea9c25df36a1347df6bb8a74984bfbb28aab097812d5ed982,0x4ebae613bfae480107f8db86bd7f4d78f434ad61d70ea28b68900842b41b43cf2f6d49e081,0x1af87d28526da5672180743ec21181,0x138d40cb22aa76b2b05d1551018fb3919fe69bf07ba9dd70ae78bc27eb37c226b584f982bbd75eb3a8556788e683aebd23a2a78d0e181,0x124f9dc57b4c7db016097b537b29ed06ff5f12a131b2732869c2182,0x6ba34a00bbcdf65288b71fb1b18b78867ab95339fd0d240a577f6c4fe855655a7da560bd59afad22851ed14a021b8433f75d92e5be54680,0x181555a3bcf554c34d05b6a18f3b06538bb9769527f18ddf83,0x2d37a9872a97f6a71f178bbaa96eaa773d955b67541281,0x12b653f8e231d56adce92505a81ea42908491708aed681,0x1a800505c96f3180537f43f482,0x16dfb3335c9ee81,0xe1034198a0e0c594b86a88882,0x429883b9953413e5c8142ea4b80dcd30c86,0xc8b97d834e6bdc24acd289375373ff6e685c83,0x1c648de62d64d4498001b52bbe7b27d8a715d0d595d371d7ad52922fb2515b55047086,0x100e6937d5a61d9b581958f2447de22b2cc85,0x63a0f68e9220f78a00882,0x19b84fbe7819d34fad932f44a40aabdc19548fbf47a5dbb5caa10084,0x20411a269903ad5ad644c001535adf088c81ce0483,0x13ef5fbd6012b8c681,0x6dc2d6211675ecc099582,0x1c63f2057686374767482,0x1970c76f2052950155f117f7882,0x8281979d6eb220eef272a9df3f4f3b860d6b5cb7b9ef1ca8ebb7b5d482a42b5e9dd286498155392281,0x695164590e75168a02b767526d5287719036c0c0c1e30ffac42722c0d775d2e9fe9969369a00b98916d17a3dede20100ff14c1b06ec83,0x1dc07433f04622a7a35dd08cb47257559b4d66f43f3c0fd033592d53965e04a4f2454011880b9d0877d6cf41663694a7c956f2fc56b542dbad281,0x2402aebe510c668cd32daebbef89e20a958a5e76ae561d0425d1a1da86ddd11398737654b16ef5d06200da8df06e732f98cf680aa7e0842dd15622db88c8081,0xb1176783e8250c36a99a64981,0xa3b7411f7df98caa340a3a04c50e623f60653535c086949f9d553a6961fe3f97c936a1079771c05f8b04482,0x236561a913e6b66372fd5a659da51f3b8b9774b5bcd666b1e1bf5861852f00bde4f1c2f8a852b56b8ea8130d48c6c0037ac9342538b27c322f93eac181,0x9e26f6a1fd9ea83304f1480b7c7b3de68c082,0x66e389a613e8ab99e17b2ec4b1ee08182,0x2810db1eac99349344b1e48b3c2b441f4c15af5c3637180ac461772b4082,0x349e5015d478ac0a349d5f09144ee815b2083,0x22c03f633b018c272276123559a07ab11b33c3c192b6504a5883c421bf1f5b1fd7f979beacdccb685302f081,0x3199c26d45e5a98b92477ea0882,0x1f83f21c0f30f8af1407a5c332d894551ab66f5a72bccf983,0x35da33d6b6a496afc5014a2fc8adfae09340afcb983] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x1200 : RangeOK 15 data15 1716 data16 1200 1248 :=
  rows [0x300bf38b346991e1da2b216d24423c4aa73fb00a16328693888891ef38cd1b8a7257344bbcca86e3167fee5220c67453be7982,0x5349cc8ef72579a863b0474d5f71706e4b38069ca035d65bfb67de407d2b7db7228bc74058d73c61859ed985222e0d5a0f25ec8dc44f30a65b47cbc65d4151a85947efa07c0933d119e8ae64e0aa319dbc1770cd8814f42dd963197abf071ecfca80342d783,0x7962fc2607b667dc399e553d6136eb52c5667828f141f20196d34c234160b4dcce2dcacc1a0a2b6b0ccec3c4b40c7596591ca425f71c4ba3202a87cf9443c51a1a4abe9740e4184,0x363e45ad5500,0x27edfaf4248a8955020ab99a23420e308b515c45da703a383,0x6f2f62e8ae0921a4453e14637b2c1826c52dd34d487493633f6164d4167bf3875da2e3066555dfd06e05db5f3a2ca0723cf63ebd45014220c481,0x41acd7b8692a2d4ffaaca8e224830ff889b47b023028aa7df8f69a47dff5ef9ccc6691bdc909aa73580ce2882,0x3bbb19931138a6750f2c8f5d882,0x970d627bcc3571483fa379aa3181fc83,0x596ad29860e4911a77d46117fed85626a0fb7050053ae3672bcea41ed05083,0x4ce4d06b01e2da0544b106906ea3e9e0fe051a6423454a49e5c008be184,0x1138407b1335fb29e3b006a7a1730de4c7d83,0xb9812104ebb371b8d58754a5426c367b19d953c4c8f73f634b978e4814f2083,0x3f35ec213185081283ee4b3a6c25fca3349dfc0b754c0848182,0x34bf5b4ddc3326300c0989541043d689d00d0077f9ee88d6bc83,0x42d5c8bd83f5f671d8beeecb465da9c1b5fb063db473ad61d21cf04b11083,0x4ea0ac82593ea36e73dcc841cfd2910090f20092cf1bbabd3502ac6e437ba8c9f493154385,0x815f2df859ed1985f2c89d7a760084,0x1dab2f498d57d48e89a25c532d78ec56ded201c2ed0c9ee3d8e38a7c6e8f8fdd7c57a1ac9ed04e03bf32b6a1ad230c0d04bb65882,0xbb8dba71f499f6f1cea7778b57b8f1aac7d62040f7ab349c9e7d3754136b6e1b7cebe89fe8c13013c9c533881d4da5acd7c56c73cbbd0d96a1cc51f29d2943680297fdd85223f3af4405c4544e784e8c2e586af081,0x345562812389248500345c89cc2010c3207e5a66791bc20da6d6ce4f68331cfc9929c7309fbd1b47abb38667e6a481b9fd121832831f59486b85,0x1219fda51cc6032df41142e1fa86cbbf1d7571832099cdb755a496468f80f18ab3305aed12e4a1b7d6003e1dd083,0xc56dac52aad6824e3311ce51c43c84378cf5fa02086407a5d80f83,0x46418bf13589570370a4bed28b7d2eb5d82,0x251fb5a6b9b50b378a294c1ec383,0x3c7cd73723ab9a06eca4b85,0x27e68fa71669a68471daf181db95f37708c084,0x62b2122203b0d1ebc59251612a817754d083,0x3c26268a626aa835d3e57b620f42c2b776ee3ee8fb03b9afe0fbf1083,0xa90c2f62f6be3aa118f03cea4afdf23338061ef38d1109d0146c9c0192263240b1e718a2226c083,0xa2aac20e3fcedc27aa9e3d2ec880708c447cffa9083,0xf3529cf6f3b2d3ad536de2b77205030997a8f274ff5a8c29c438a51ddfe0bcadb7b369136e1690565f0db6b0eaf739f3ce7366882,0x21a732717d274f4ce0341da845331ffd8eb440f6ef70ff6cbf2fbbe4e8a8cdbf5904f25083,0x2e4108bc5f50142e2ffb902083,0x1d444709c6e01634e057162a5de5574e5047c806b3ae863f8554938afbefa60cadee0c0e25de1a27935818bf9b968c86,0x2277e8e8ac5dcf8a11495ddb17087,0xc775a81e551ce3d7ffd16d0b4ecdc302eeaa8ee5c84,0x10e3aadaa4051bb87785c4b73928a00971a5f16e21da368da47e911ccb832fc78085,0xaffcc55043992ea312b6cf796c681,0x2271d4d89346f55a8f99d85f095e2b0994441eb1c98ace156daa5ff104efdcc35c62cafea1bd6a5f498084,0x3065271ad68df18e6a88da36a8040cbaae628ac9cb45dfdb20380762f4c4508118bfab96fc1b7ff66641778647fb018c84,0x1fb38a45b35d602a5bc4f63a2a05001b08a079b12cd78a09cbecfbc5fb8a85912083,0x1ec941b127980d86bea1a85e9ea91907249d9023ce2a648cdad598cfc1a98c676a471319d72c9b01f87,0x4e6ca8a776b2befb0f875c0767d159f276d63e51ad5dfbd084,0x179fffc1d16e60d25618ed365e66bda0a9f6e86814316ca979c9bd61174a6624c45a232124a5ce82c83,0x85b081e8b8f35cd68ed21484e8d5dd1c05e1d7475301c1056b3085,0x2bc7057bd071b6ac5a7e27c68294b084,0xf6dc69a2458d0c32cefa4931bc86b121842465bcdc07780a7307b4db2c8a77e8b26dc88dcdc674d4db9cc83] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x1248 : RangeOK 15 data15 1716 data16 1248 1296 :=
  rows [0x5387bc17fba4c429917da66c82,0x1429ee5b7e9688da3a49d330ceaf6e3586e4c82,0x306d1289ed07170a05c8b66517660d8095442316df3a532ca200378e82b5edb5f2c0e89a3a1165cab49683c83,0x1ba199f66f27fa5c33dfa12584ceda6750285a62fd3eb201fe6c5f9d3f086,0x169f37815dccda58d4cf195848bd0651aac3ac262154b131f38e3f06596fa523e5a06780ac15064dc3b3500bddf0b96c7b7482,0xad2e406b926699cc503b4a71f04fdeadffdc993c408cdb2b8117b19cd35a6b15292961e42e661d8a9a9f2c0335aed7d49079ceb59c936b849194cc2db328a3c1da1f083,0xc43b908a3211d1cc5e029c7f7c7f2f04d18054fd731369e966b6a024bd8134837b168455ce9fed384,0xe1240a42cf05d1fcbe482,0x89de2a916aec30de2a7abe360a9a1d0b66ef38137cdf985,0x8cc6b64ed278310b4f36a38599437c91b1c02e0334ff348ea753c885b8226d753a5df92a86ae7386,0x4832ac54282359d7a3411cf1a1a695a02d4cc9a995381be6c6daa5551b63d0b1d1943989a189,0x8a3a51833b9d78e5f58467b3a1519bbe8128ac084,0x2467f1ae45133a7dd2d14147f10e726d587,0x8eb5d802d19b79da7c307441335f084,0x81a63993381,0x6ec0cacb95dd3ee496cf085,0xda3c4cf32f422dd083,0x2b039d141465ace384ecc5314fd29a939a04f6c7953859c54f387,0x23f44c875773535a6ce8f8407e90af4ef384,0x14e7d48a4107622858800a9c43c83,0xc3137b61dd74b007d29e5f83084,0x7bf7f5d6bad50b473482,0x17ca383fe71e5555083,0x14a802032b455f882,0xb32a0dcc98359e086dda721ab5c2e4deb0adbc44f881ac013331c1192aefd548b4dbaa0f01c84,0x1b6098d0eb7c6482,0x2546c767df2ef4dd083,0x17ca383fe71e5555083,0x44ba68277ee66c040b8f084,0x1d2c377c67ebc4a8432e9b49ea13b564085,0x884d41c82525578dcf7a7efdcf383,0x19703b46e1fd04ad6fc39384986b700e77c60fbb5e9fbd00f8ce8484,0x287d327eb852c96c488dd0c0f36482,0x19ce62aefc8d0aeaaf99c2865530eb159c94e82af14eabf8385,0x6bcea8f4e7131ee8b7ad0d60732c83,0x65b885e251c53320d0147d5f89bfad3c7e67b9c123c606a1eec228ccf6808890bee30ccd58083,0x17cf37ba59690b41d4d734cb1ac3fa7443d702ae85cdf3fc7a8bd41ec10af85c19824f883afe5fdfa07a0ddf2e179c98383694e1ae483,0x2e7930a4c13b4beb275e4f34ec69de0901251a492ca0c5fb218d7888100eed0a09fa3b33d04df20fc6fb5e5a9d48794da9cf65e8708f2de536be9a3ab7d79c65082,0x29ba0f1e91b78b16ec99c2b5751e28e0c1f880ea44c5ef1b954701e31083,0x3083dd4fa3ebf27eb736b1983,0x57c954416482,0x88af40286900,0x24cc6839f810396482,0x3c1100,0x1cfe9ab50135e812034c5409eb15db0192392d459d9b90178920fadf84987ae7e4d14b6ce083,0x4489a3d8f0bb2af923bf0a71f84,0x5137448b2a63e8c89236a5e56f3a3d55f882,0x5786adb31a7e61227d8a1f04bd4d70de8dde33b92655d3db1818b02c3fbd4651ff3fead183] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x1296 : RangeOK 15 data15 1716 data16 1296 1344 :=
  rows [0x92e07ca8394f02941ffdfeff5c3330718e8dc85,0xe92f965b79ffe4839f4f224bebb8c54d480b5d2f536bd883,0x51e5d9ade2e7d9bfad177ab716fdf83,0x1cf25bbf5e888f800,0x11e4b556d2fcf263fcd313aa6c957d785,0x3466eab73dbc26ef92b50e215326bdc83fc83,0x1ccfb6ee7b35b23e8576c484,0x6bf9c66175b92a947a4a836efef9478c483,0x33dcf6083b491b8f49a64c9d5526b7a13ae77624f10cef18a6edfd91df0af54a04084,0x3f72ca5dd048d83a4dce7a6d608bdc3c5fde28399181dd77faecdeb8f1e512bbcb9f8085,0x6364183b22deb5fda6b050451ef9771d3d2e2bc83,0x1759a22c710f5acbe8828c5afea84c323102a4fca041cf28a12a0eee9ceef5ddddc85,0x9a6f711c2f2783298482,0x69ad6c0f9ccd9687ae9a34bfb4df8d706be09ab3e0ec692f29fdc87,0x125523137b28a128a882,0x5fc4c8134506edd3b0c19f67aebe77624b9448574d7d6e793ebf4d0b184fd6b37ef0f5e8fca526438bb5483f4dc8c807ea0c3c4b56067f14f2bcd0c83,0xd1e2602fb2b1f0c9986cba24da24639014761183,0x90c13736905ca477f91857efde07b82728d9b8a7902afbf228e6484eec32c1f62fde20980b58fc783227ffe640f940a3e7c304ee982613f8e7afd219542c033da4696c83,0x3199acb716fc84c3cb0ec28560635f10e728bec04006f98323676110f1fa7cad4605c476e1ae3f7348024440cd107a32f7f983fd814f3cf2bce5266373807f0ff4c36823fbba74083,0x133c6c388f06c5f1983dfe2859099096c83,0x10792814ba58813155b0095461bc2c2fa1fd2b2331960ab7b2e2ea69f6de812ce738bd8a5d1ada9d9a8ef753ab97a2f855b1644be0d6ab5a0e027e9dfbce18f2a169612a91a39402add67abfdabc084,0x3ce3ffd530d583a095ff093f19e30338e22daf5180883788a7c6b5bf52b9c7e0b31550e6b51ea3ea345345b61df786197eeb36390a2f8c85,0x90563f9b9573f3e6d402165a50f11bccdb93a5f5c84,0x5cde17985a05c0d15850ec66d22bd283d4020aa4bf7f687a1b94579b6daadad6a521c463317ead7743f98349cbdc6d11f37722b83f3c7dccfdfb1b198cfde2a4cc984826aaba3784,0x5c6865728762081e71dd40d8390f0b456d3c4e71d1a2098254b2c44659f7a343da12cc36723d0bcf87,0x5dca0f402f8b5e9408c842cb1959d5815e2ab8fde2fc3f7e752b2b4d44a889acf349565c8a,0x5e4f3b1d54ddaaf14cbf2d231acd59865600aabd9bea7106e84bf1d3f8c281c2d0e5571ddb77e1c0d9e3e159a47621e7b824b8843b5d88,0x113220809818b35571f77d8316f0ef51e47ae28d33e074937094b7c3d99b89ef07888c2d76eee118cfe866bfd73086,0x162e0c0577536191e72187aafb113c584086,0x66e39dfd0ebc36f9400084,0xa3be9a1ec08d3bbb94bb04ec349443db6510aed961531ea20d60861f27553a9d6347beb0fe085,0xe6ae3bf1a592e6f8dbc63651785,0x300f47169b42ef97df8fa083,0x10b23843cb7f6a70790416d5e73160ab8f9cf994c21e2298750e333eb296367a3c887577cb3d2c6ca7f9ecb63bc2f2ad0c1aad7f50694dcc2dc0b18105c860a102480f086,0xcad4628524550d3968f8eb02cd43a5e7713d79394a2febc5c1929149c241d01e1f8b,0xcd12300,0x2c7e02ed4400,0x4dbeda8a5c02f355083,0xb22f196bf037b8a882,0x22e3fd3a213532620085,0xd92218bd4ff681,0x7cbd33b1f81,0x19d5ad4705cbe083,0x12d2a4cf7c8fc83,0x8385fa2181,0x2158522cfdfc6482,0x30e52cb8f661d8cfc83,0xeef719943d03ccfc83] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x1344 : RangeOK 15 data15 1716 data16 1344 1392 :=
  rows [0x1ed21f99a557460fc83,0xa0da8a1015e7a18f7e083,0x430334a19f14efa882,0x19f02c0a614acb60b63360af38f594087,0xca7999b1b839d0979ad448cf9535f384,0x2893db70f7a2bec521a4aeba11b6c2083,0x1e225c89a35a39bdb8936dd7390c1d90a7de6084,0x8e23f2d9985cce9c3ae6f7eecfbc2affa9a42ca108755883bd84,0x563605114eec5da5f516b735cd183,0x11b8a843dfe4443c613d51d1700412d797f964084,0xceef8893b6b16266f98b421eff8e92a507a882,0xa99221413d1a3826e017df3e690c73485b7abd99d09a56f8d7214415c1bb09eb73cd183,0x90558e47be0d1ed5bf8a709f1730b2dfb15345f005cd56905ea0083737f1d01c4e01c18084,0x3b442f464e09d774770050c083,0x80b752c63136a191f7cc267353ec8bcd0aa15605a4e1026847a87e484,0x4b09361dba838018062d98a0819cabc83,0x6bdd4fd114b8e65936482,0x6c21bb358ad7a920ba28a8a7a06d7085,0x25d913b80418acdaf99d5de95b32b2509f84aea357428100086,0x1006e85943d89bdfae83384,0x10a13328ce5f9845d7ceccb2cbaa0b4028983c0de8b084,0xb910a1a7bfdbaacfc83,0x3141748926e2a79dd161d84,0x342fe634bd3e23949d31adf70d083,0x63b7bf1ff19ab5ae4598116226482,0x1f870caf94a5c456f3183,0x2d27bc3c59b181c202092a1d73d04daf701ff08e06a418bca62db84,0x239ad3236383633d57a5f263104ca3d184,0x189bb0b7801bb97e91b929391a317084,0x14539a36543cff14d153dcd90f6080bfb760defe27d3ccde59c84,0x13ac50c96c298de09834ab955a4ad0a8e04c139ccc98f327fc84cc83,0xc8a6c401b288b8a882,0x8caca8a2cf547e7078621336fb0d1538720e722d7e8f13bcea67a525590dea19149587ecc9dcaade1d9ba56de5c23f3084,0x6535f02b40aa0d75bff9449cd7e083,0x327870d5b4500dd1085dfef33b084,0xb64d23d9ebb14383,0x187855822dd681,0x10f72c6257730387c5583,0x4d905b462e7308a607c05384,0x7f28011816d8d5de1883c83,0x1fd0a35305e743ab385aafbf83,0x22db527df882,0x130de5bc36c002dd083,0xc304384340998dd083,0xca406310ec9a81,0x5100be1d7e1e81,0x998889491750581,0x182f48eebf4383f0c6482] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x1392 : RangeOK 15 data15 1716 data16 1392 1440 :=
  rows [0x458c3767f736c649efa7d78da68c384,0xc42b94b5310c149487bf41c7ddcf1ee731295bf21e022ebd44fd47ed706ea391db1dbd2b07f98acdd57aa4374eb1920403ec745322eb0eda185,0x47aa33615da3818b2017e2a6341f485727defa5b7087,0x44e93596ca568ded8ab9c8e91f90e2be5bf3588f51ac8804a39fcb8899183,0x3ce283b8384b6ad08a37b3098ed8d6ba8229d4cc84,0x33713e7745ce14716bcb681,0xda02bc4c25f4d568fbd33ba199b34f06c083,0x17bbab154b0953f2556e06debc83,0x1aa365457cc3483593bddd8d8631e05054e145904d98e7a5969d01448f67892c1dcaf52c48e01c84,0x7ac462368bce7bd87ff593b9b0f56beed0344b934503e9196a0486,0xaabc312dba112578431164ee0fe29d84099049a8af2fe42320901f714a736f0bd3fb58398d444235c94107ea3f2a063c2904a387e0f9cc7c87,0xa65b3348627f3f9e9f405f4e9315173632dc86,0x1b1a63dd9c5f38a5d083,0x40ebf626e114659795a084,0x284a98f8afe66b148529d083,0x41efca5bf2993d38d4fca8a1541a1c88,0x17b98f376d81ca161fc1312337c69f9cadb2588,0xd24e0f2f9424a65734b324fb21bd50227b9a2873e1c8a,0x7fabade593e71ef1083,0x4b28feffdf15172f14f589ca23b3bbf911c85,0xa7833a71187aaffa999327d0624b09ef237fbaf2759eb901f746cc4e4291935cab3a95ad111e4201c1f87,0x2f83e9388cbd105c56d6ee3fe5b4d11ac3a69325629b668b178e77cab0d5537e23251a2a5190f9d2215a3510ddc87,0x120a4901f4128a5d5414bc5275083,0xb95764a6948cf04daf861acc56b3e52a44a1b7056bde0b93ce397a03585f5a27f460961d9b7011f56ca16522cb122502375d094a185af95cb087,0x335e7b513352d05428e2a40c51d2f084,0x9b0f41d0f43cee01776c071c6e0f88347a247187979c5c9d3c623decf5d0b086,0x21d99f1cf2c2ec49a582a61971e931517987b028883c56c3d3ebb41cf734b18d4dd01bbd5ca0f0ace241dbb643475bfb31779d547f8cb1d8d231c8a,0x1f33a8ed58d1a43751608c85,0xd908f5b022369c14d5dc84,0x73c382d780e276c14fddcd9c84,0x1583bb6c2b185b1a45784f084,0x1cce7ad9040437212b8fded76bc83,0x1afa92fdc24760d1ede78f762316dfa904adb23a7ac2788,0x3fec9b18d0599772282e4fe7f3085,0x428869e0b2d8cea0c6f77834ef5cb96348d848c87,0x2ac7a163c18edb44898df63a9c84,0x325550f9a1c5196f1083,0x5eaccb1153a1349e5748de23f0d6ecdc84,0x1b13d3554a7a499ceeb771d79988f9b4c4741a5a109163c14976c5e086,0x133c0f893041311a9307df84,0xdb85be624fbbdddcd9c84,0x2a19e863957abdafeba00029ca75f4d55c1a366ea7e660497b16da55aebc962ff7d3ad376ffcafa67087,0x137e28c3c20bba6e3e8581adb15337a442afb1ad1c85,0x529db133ccbf0189b94271083,0x6205fde453642f32ce90038a1437b39985dd89e6737c06dd2cbded704d7873f1c85,0x18335bc80ae5afb880e7adc95a31eec6abad17c7f1c89,0x1e1bd405307a2ab9727a83f0dc94ad88ee36efb08e38a,0x2079a681b6421f7d999878682ff5df01dfb21c8a] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r15x1440 : RangeOK 15 data15 1716 data16 1440 1461 :=
  rows [0xc177a5c2c34349af655b33085,0x65cae5afd5a022f6ef9ee19a8135a1c86,0x4e1eba4d3d1b30ab53d586d3088,0x5e0bb082fcae78d0f22a0776c04c35989,0x145f408b99725f4eb2c50d5c85,0x449f586bc0f4de4482,0x4459b7406745a4f6bc3084,0x15bb3e6bd0b0f42a354385,0x2bd62c7f2478be75c75546ce185,0x16ab6a46e466237af96dfcd2f33087,0xea545501f1cd772b085,0x30fcc05059344446f50541c84,0x1dc6c6267516fb8453b084,0x1af9bb623081719eca68e2e67085,0xe1a300,0xf8232ac4760e6bafdc2585,0x22da015aae14212ef7fff6169f09b1aded968aaa519c15740614238a16fb578f38a,0x12cc825ea667fb886bcb81220386,0x17fe5662d440927c5679936e5555e6fbb5270c9836f08a,0xa5bb13d7ce76fd834736f9e16d4b02d39a05b98001cc76042adb5f4644eee0478255b05280f5f29c68b021bc308a,0x5667d89f4cdc2e8b799d80203ac80e151a6124a3896e53cca8300a6d72bf8f99867ccfc708d] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x0 : RangeOK 16 data16 487 data17 0 48 :=
  rows [0xb9d6d3e298522e282,0x902687fa2fd4ef2f167f84c706a483,0x1600794abfb1494938d45d170be0e7ec85,0x4638900,0x8b39e628fe14182,0x54afe60cfc95e7e07fa80,0x5b638e2d423eca183,0x21a88cb8937901e0b5dd0ec02db40d57a90105611121a64d975353a13eaa6bd78ddf51d549adc7729b447be9bad00b09e69652b0d3b3a547686ebf800,0x4101a1f88015dc4bfc3600,0x1db7610d9b500850181,0xedea4815515420fafaa198a1ca48ee8f24652e3583,0xf57e390d6a3f1e00,0xcf6c3453c9eba340fdfe3100,0x1bbed57afe0c93cecb19d05c086dcba2a12f32d39eca6caa2422f2f0d45aaf99dc8e46be0525d382,0x9b7b6ba722111cc26cbfcb2447fc2c6a18692782,0x6f032a6026e268f51467f982,0x9714028b3922131e781,0x14e1935514ddd9a2781,0x29868372e61bd21d4f334581,0x144f8053e279e6000,0x4335cbf4302581,0x4e0e8a0ebac87a5d66b6ea994181,0xb4b16fc879e5a4e722041cdeae6169fbc1cd49432dfd5f560382,0x3ff229cdde8aaa1050d7a9e1b35365067ced995bd7a6d956d127b4435a830cc60a1c76d83,0xb80cda2e8d8b81,0x12e1f22091434575b843eb1f0bd4cce829c3e14d1f591c6ea9fb6526d8490385,0x1857b5f404a094b282139828ed134ad0382,0x275f6ce5d01437c3e88d9d76a4c9b4a564f36787,0x1af6f827b40e1d8481,0x620fc9013814d5b6db00,0xb9d2a63a4228c87fae33b102bc65d446fe26d382,0x59a36bf371e119752b2171c034227e429ceb49ccd50e61f1184,0x14858a6857ece29726d9258df2eb2db201c4aa709b5faab284a93d62dc41fe60a031181,0x22e3e96b326e297f006624fb2905181,0x95869782897c09e15d65ddd135e12f3f69b5b82441a53ffbf4dbe18b332e4b6ba4e33ea1801c23ea87b8558481,0x6798225a5ee3b17954bb67f47e2d8a62c7c5914000,0x1e89eda23cb339dbac9be411aad8481,0x27b23e1bab91eb5476588b400,0x9877dc5ec7e62ad2876c39839dd547389d6dc8e4f15d0d40cfe9ccbc310058481,0x4f754590700,0x96024ae61489a981,0xeebb746732a981,0x16f780c65200,0x243ef11d1ad3f500,0x191c87e7c55d800,0x2df3352bb04ec95e3780,0x28d9e5920f7c93e45e000,0x49dde312ec882d06fb649ff1a2ef00] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x48 : RangeOK 16 data16 487 data17 48 96 :=
  rows [0x106cf8dfa989bc51c0200,0x2152c4e6f956a300,0xcc38812cf34181,0x18b625f110a782,0x127ef5a727000,0x12f53673d8e094f1d41ec9b84def4d5281,0x1eac9f6d9d296b96d3d2ea663ed1e7a1e0f5cab633a07c34cae880,0x6a9215ad8a6f327e7e971fe5f44f625dd07493fb54740e2d456412722f26e82d8771bb32b0ac8b925a5b00,0x98c5ea76334de800,0x945ef11e6cf658c673782,0x48214aad0576df7381,0x4ae7bd0a6770cf00,0x18fd2050f9ae0a00,0x1c3a35644f0d81,0x20929d96717bc234f600,0x17440eace5001362982,0x6617e7fb897ff4b6f6ecc2fc27a5d899281,0xd3b463320b7181,0xa6ecf1bfaf605fae11c646d9281,0x803aa8739f2f2e8da100,0x80270cbf1a394bfed367b1f97181,0xded6fc96b86277d9132218ea0fd285fd3dd956ec83c9219fb9b4f938082b2c4391f36e2674f455ce4022187a616bab2900,0x254e3a32e0c61e520f1c17b570384,0x11b4093521cba39c2e280381,0xb5ae1a1f96b9e407701c1f83,0x62df0006796bcf3ebb292f70a1d6182,0x1208eae750a92adf2ce4f4c914a27c796785cb38f200386,0x7850f964fef182,0x358e140d4000,0xa3655ddb9c9d81,0x305ea73ebddb8db9182,0x178232966b81,0x52fd39899f14366a983,0x8e95f801f3a6181,0x1bee6014ac2936188381,0x22b8d337fde38bde6ba00,0xca9dc989d6990d0a181,0x5eb2f30c0fdc1900,0x72cd035622647fc27e00,0x18cb3b15217426100,0x1e80bbd9a148581,0x1d0b6bd88aeb582,0x1656596961e9c843ea3ee62781,0x3207a827dd50c17e79f818a7ab31f04c890c77ed353da54adea50383,0x1693ef197790e81,0x3836341850cb9c985888713baebd44900,0x6ffed116f060643aa482,0x6fb9bd00d32c38eed5498f259ee627200] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x96 : RangeOK 16 data16 487 data17 96 144 :=
  rows [0x3a9956442b748cd5ba00,0xe7622f5693e13b00,0x11d621c89e915c00,0x2e2d7a189b0b52262181,0x99325163addd8eb8290e7b155abcc4e5ef7896387270235514f2fc47e6e0dc1fbdf84b42fc1800,0x2934cc334b9cabf9b6edb3d1bf1f63b8b75aa6ddddd7281,0x1505a39f030cff611a097938335f3f41393d264e1f90e375c3c10f1924182,0x16c288ac3dd27ec726446183,0x209dcd9c824dd3b7ab06615ca6082,0x45acc67eb73a5cd4fe46081,0x17dee1199a3dc6124258b1dab9b54cf215be212ce3d98220dee88c54e9e7131cd6759ca5414d7eb6600,0x17733e012b4f3800,0x34ff6a6a48f7eac04e6d7e1b8dd50e81,0x842df47f78c516e2c35941b8313e8997b6c78ab8dac587e06dd71da1f5455844c83ac91b06ca84,0x317fe928dc3e237d482782,0x9001ff83fe6c2a78c739737a845bdc5d372d0d0f699ebf539c902e31988f02c042361d2f4e64b0ca5385,0x5db5ae509364acef21b2a6083,0x14703410757d9d06bd2cde583b4306dea61164cf4cef0413b79c90e81,0xa978bbd6e00,0x27a61c4530f1f0182,0x1ef7c00,0x4d278bc59099b7de182,0x10be83f761580289f82,0xe3efb438d3e5e3c508b32a781,0x503c1f70d0d78c8df5bbd7700,0x194e04bc273494d777b00,0x2a1a2fa42fcaa0dad8b84dc3c6ae782,0x1844c31630e7288652b262050381,0x126ac2031f846a12321b76968e781,0x84e1d837f4acfb00,0x61a8e435dcc2181,0x9b524d70d00581,0x2243244ad7069cbf87c21046620d0a48e0534e20d9aae2cc64185,0x164faaf2d4db67fe2cd7b40383,0x4a422d08285ff7656844a367a7551c73521ef950fb885,0x1ff67daefa70ba0ef277b81,0x6e14b4342f94281,0xb49e66551dbf94ef7705ea1af31f1400,0x4546fe87b733f9b1731cbc5d110c078d9281,0x2559972706d2781,0x7d236d94f0b363b03300,0x1822c111b404b09e014281,0x3001282865bb56373cc5f078a77a18ef06900,0x40906a23fb8febccf04b8b8c67900,0x2008524aa00,0x605cbd4aa00,0x3d77d7411b12d00,0xe7050c18100] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x144 : RangeOK 16 data16 487 data17 144 192 :=
  rows [0xaff8d6079b00,0x9418d6a971b04a1489f1fd4281,0x3cf700,0x34a63155f589a00,0x3d592657f2261ebc1af584b303b3233208572f9c94f02a08e340ee5cc9c2914281,0x3e85f02954a0381,0x3fce23503e7fd5507f6740a9a60a9d3be7e58bea783010e14962f060ce361b86a4382,0xb74bde709cd89bf444a3258b1d1e9640511e7e3079e47d9de1d8c771262c185b383,0x18a4c002766d377ab14903655830a911e9ddba3c6ff5ed8575fba00,0x722980790395b1d108f06e4e9158036f433a35d1134181,0x2f2b0b1bad9fd5d7b01d2181,0x37767ced0eea1c2572ac8f9ea9c781,0x4b54b7b66744667c31b1240292217a1728da7ad1ef8d179b170e5b76db4181,0xfe0936489876ec259c0d1e49ae6e0a81f9219837285,0xea38391f610016744700,0x9ccb101d69ebbdf6b780166700,0x9c85af5ce5fc13a91a00,0x78b721f98caa781,0xf83628fd793aa1642a2364ebf8fda77a00,0x868c97ea5b103c32594fb1d715500,0x11f6d05219f29cd0c58b6c1ca32dfb0381,0x5cf15ac4134f7956f2aea0712782,0x75cb80b5628089fea5700,0x6d9f4092c054b2d81,0x3cb517edda243300,0xd419ffa3d5081bc2d81,0x18252481aaf2be58bc7622805da5f8a84f3990b81ea5ec1156ea194d930fab71b5f29e05118ea7423275d8e2581,0x195c96b3a26766e803a1ac6252c96db70678a708182,0x416d0731286e04c074c448ec1d41df6a93728b8d1b95b86,0x1bc71620c07ef9f00,0x286680be00,0x14b5e056cc00,0x7c48b04e3c5210f00,0x7fe44d9500,0x1865a728d6cabe56040b8ff30974794281,0x4a5c5fdc140bb00,0x50ce7f6aa00,0x6de87f6dd5a8f00,0x316f1419deaca700,0x849aeb3007a15c514a481,0x2e83eca192dfdbc2f0888b7fef05922fd5e7306c926184,0x147113681286d05097ab9a8c321ecb9efa6a3e7b39cd11e033bafe7b83,0x3504f4f6406c120ca81,0x170d6669aaf21900,0xbf56e1626871d200,0x407351ea75bd2b6cc75970900,0x19edeb27b53fda64f82,0x48953fb1202af30f3a00] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x192 : RangeOK 16 data16 487 data17 192 240 :=
  rows [0x33e32a2e38b0994c91aedd0fcfa7a12c9999778f0996f8266788e959b85,0x460d78f99190f600,0x13504549ee00,0x2f217d7f900,0x32bb524e32c22baaf00,0x4bd55469d01eca620cdbfc694281,0x2764eab5f08aee5a7e54281,0xc2ff39d03c069e00,0xff4eb2db7e0e169c18311a20ddfe178664c68ef4181,0x3a137b32bc684a23201200,0x63da8bb6d5c9808d1a1d435ea6c183,0x2c375eeb0dceff546437aa0fd0b6ce580e6084,0xedbac64678b8d29f9fe6459281,0x1d234bffab2f929e2546008c7141d0a6083,0x8c19129546be953f0239ac743b9682,0x55c49e3c4bdf864a0f0e82,0x2ca7c7d96e83aff78cbd265672172967c3b4283,0xe021d9b24feab376a05e3d43f9cc4372359af85,0x5d77dc4005ada84885ddab2b429830ee5b7287,0x148f30ec158e18bafe37b89f6adec6dbed60383,0x48b42d2074bc44711ec57b3accebbccc4775de7ce186,0x447632e715f3584601db079682,0x15ffe18be6f5d5906132b4282,0xf53457013f1412504fa059f2edda4847c67e778342c3aca84,0x1e0fc0b25a3ed3eda167acb422848e34352266d003b2a6088,0xb161356b0105b23ac81910f449b310182,0x2d0612b74b53f4cd2af835b3d82,0x27a5faff919f81,0xd1d1ff11dafa46081,0x282a220d07b7d022ac692ca82,0xa38028b99c3f44db8ef6dd9d9a3ef72f892c2509d69d8d988c55c715f87,0xad1533b97a6f86884b5dd4ae285083ea77fafaf001b971ab2f066c020ab8588,0x20e78b439c2a500,0xdcad85f53f93f1fd381,0x1a96e61701827381,0x145c859ab4d8020a74282,0x9142da5984d0900,0xd37369d57a6eb00,0xeff217fab2bad00,0xc2fa97bbd92e5d2c8fe327a185,0x539f3afec92a63c4981,0xbb99d53b7ac00,0x21e233839789778bd69e77282,0x43af2972df3dd19964c8ec3b4282,0x486c7fad21213ef2982,0x58f04eee0b199900,0xb801d67d2277a45f2200,0x580cd1852b46181] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x240 : RangeOK 16 data16 487 data17 240 288 :=
  rows [0x1c0d4950782e9f8f8effcaa4567421bbd507907301080e9ef88,0x1abedde72db0edd88f1b434c73c440f79dc838297b83,0x1f30e087affa5008d81ee8b0f5e4cce44a982,0x1a5e2498e40460ae4ccac906bb71f7cc78edac838297b83,0x6c27f515150d03664f8e00fc43cb92984,0x2101085a06ae0531bd46016da32b5f9b81,0x7efc5097400,0x7e578b4b63eb6ba993a98266ca3d935e861f3ca41e51b60b0181,0x1a8e482ab1c1d1a17e3536a68ef300,0x436b1640bf43f1319f33da9b60e8231f8dd71f1adb9956c7a8d57b1d4d221ff00,0x4d575ebf3f2da33c2ba58b70acbbaa7febec80f6ff270852071d8c59250e81,0x1a8c77fd45c05e5721d250f906c86caa9322df564a0b129e7bc4a043aca82,0x110adcf0fcbb1cc83db91572786a72b506db81,0x579b91b64cefeb8e0fa4ca81,0x697a9328e110ce3f01bdcf500,0x151a392c28c3dcdcb62324f9735cb6472dd15bb81,0x45f21bfffcf628001627538ddc4aab400,0x185316751de78d3732a04a100,0xb7e309b80f3fc481524ca81,0x890d215411188494c4532b8682,0x13af07e970695961b4b3a8739c6f84c6216c04f4ebceea8132b0e82,0xe8248ce13b468b8280e4b3bdbb79b44c5d0130accf1f1d8bb4843aca82,0x19ad053a9e893c13ed4b5b6363fa4ad4af2560715694cb250fc9f58e067a2e47210e81,0xe0fdd90bffcb3927f47d28e519c38310b79641f355c1d63921c84549b00,0x230c96ea31bf3c23268702f3f65684b128e937402dcabf39387078682,0xda3b6a307ea16f7ea62121fb52fe8967b43a6c83ea562dd05ac36a55037e6ae40155e751e92550f89d82f0ccf26d48100,0xbbdd46dc4a0656c6e781bfa3d90cfa94df6829e71f9735e4d2c4add2058681,0x3daaffa2a998395c1f564fa2ef455d4505cca0deb775f26d8681,0xab429eeb49bf0bd6eb008f4ca81,0x3dc0424722c8970813c8bef10ed0aca83,0x29b9996e4f3d6353d05a54a621a4586d0aca83,0x140e780f8d2a1af3df944c95cb6acc8fb4d25317fe18681,0x463fd2bdbd4972b9765c9f7a7452142e1aca83,0x184c2b587952e4a9f7b8e8c3aa4b2bda85,0x1ee63883f48063afaf45d20e772bacca84bfbc61aca82,0x4cfe044667fb1f25d9b50aa4b2b0e84,0x449def03115f2a8fb021cc16d0e81,0x8064c5be99de586f85b78f0ca81,0x13d236328e0c1ae74a543aca82,0x8615f1bcc93ef38e482f182bf9b21965bc9a28fc7baf314b9c508569423659ff3972b3cfae9db0432b0e82,0x81f03f08000cc77f99c1cef1734976ca83,0xa7415abbe8f7c1425dc3aca83,0x42b81b45e4fc6979ba1fc19969910dff301e807e31673238ae7729cb265f689e165d83,0x15d7091ae3c876083f47de705d82,0x8a301d467a446a110f1226a9a0590668d7a001b3b596f674f9770e83,0xc82b63f7d7fe565f22512c11f84f13d80ad63a137879d373d507964db64e3eca0924f4a1eedb9c6b138d0044032b0e82,0xd04c6bbbf74cd23ccd0a7018fb4bd8b33ba2c0b3735ccae1b0e83,0xb41dc9563274c78b82aa2db3facfb6b5a9b148d86f6ca84] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x288 : RangeOK 16 data16 487 data17 288 336 :=
  rows [0x103ba29a92d6f8b6bf1d4a76dcf019b4769886517d86,0x363332714cf1ef312c095f3355ed06ee04cf576e72211dc7f427bd7d0e81,0x5eb2fb1145a774a65b8d75dbd4acb6b4bb34efefe8d678df61b0e82,0x5efc1a8591c24985f368b5a2be4f368f404da985,0x9634808668815c942f8386ba30e85,0x321d9b799e9e841f915933f83,0x1df29fc3ea9ea7c29fc8f4ff9b84,0x8eca757c0fa7baf0ac5a227901c05e1b0e84,0x3e01b8bf02243824fb0986c3ae883,0x4e9ce17cd811f63cd4d416cc5cbfcc3b4284,0x100e1288511c2c57926ae3d5e9efa701dcb4283,0x12a1f52875cf8e77b59f6ff12eeba81dcb4283,0x1ac62e424784a1071167d2f860f6b0edcb9685,0x16e2a0d7622c0d7d583977d07fea044256d167dcbb0d0ae885,0x446fbe2c96f47e6c78572b2b42ff386ec2e887,0x28530c15ffe0c566abfc99ee2c7efd4281,0xc53dfbd6fda3fcb45606313acce8f8d46a81d0b8683,0x265daa1bb29d5243d8c488c4045a06e885,0x4b163eb1a779fa615a17b7d80e9518b1d24386,0x657bed679d8ceda771db3cf3913c8520f8684,0x44a36785ec5780a6c7b0aceac27685d2764da2aa8387,0x6c5100,0x4ab80fa2ca310c3cad6620383,0x1fe6263bd0953a8ff0d10982dcce0382,0x2b691b48b0adf6f0caa930eba26085,0x6f15e9188c3d244dcf15577884caa93b0e1a6085,0x9d1e73c9824dad260eb01667db61a329003c09808988,0x151381c5df285bd3a33789a6bfae07207d1943c1a988,0x957b17304e82e10eb2b72e1bd685,0x183d70b605d8a9c3bb4d0aca85,0x17f5ef4f6c4831d3169670f85,0x735bf3e79512eb0eba8c984,0x173c61f72b3e098ca81,0x28341e269b0828ccb483c72a33b900,0x272d73e7de1766f29ca12d00,0x436cde16dfe6c9260a3834749a10dd386dd24f4df786b000,0x6219a95f7cacab2efd454d659178b6f1c6ca82,0xee321806ea14e7eca47bfd31d8481,0xa194cc15856e724504ca81,0x20af9bdeb2f8bec110245ed86e854d4df603bdab5b4fa8179a2d1ec1e00,0x66a412e3ec59e840f944381,0x50e482fc5563c1a1fafdd7164b3bfe3360697bd03b09350039c2a79247bd01991bdf112b50c381,0x19d303f223678d23cae463471ba4d4028fee92ea80800,0xeef01dd18fad11620a67effd14c09cda354d6620100,0x33f93ebfbcb6dad7c7b19fc7582d5c5de856a9865f55074db6ca6f73436828f2d994342f212732202581b21a09800,0x1d3565cc4cba101dd6ff98daefc17af30b10beca82,0xbeb571d796ec920240ef6c0d1f9b05c6db4f3cf06f39fa517e3c9c37a3b16f09b279936a94ed867b51085526caa89f8d8a5aba269107e87f23211bfecbbbbd165fcca81,0x7bab0cc319a9fc6fd6d89827869b50a818aa30467227896191bb7cbfc4a7825dd78294f251505f43547874fb0f5a97ec0c84e650e81] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x336 : RangeOK 16 data16 487 data17 336 384 :=
  rows [0xb299cc14654e31e5fcb4071d7ad6438b55fac3a2b4c182168e59e551b700,0xf9b05914d84353160a83bc4b49ad9dd8e8f81,0xacc4e15f7d9d9750cf05982,0x1635f5ff9899b67d88aa4b3d60381,0x5b9a160a08c34885fcc3dedae1000,0x18357db9db324ae1a43141bb89ce8c17c753f44649db76c9273b0063b0cfd2412b739d9b1181,0x5ebf810547687980f438f69d8ead5779ca1b85db87213fa110ac8969866ec4cf8c781,0x1b506e447b94ee6b77b44e52100aadf9cbb6e3280,0x31880bf3f81743f6e7246db5c186a4554466554f86d0caab97c3865f3762eb3f9b1a85b12dde4b300,0x2ef85b9777bc446d3a88e9161a3bbcccb29333c133900f21d819d9d5f91c577ad00d49fc0473cc52c6c8c6cf40019448afe2196c7b80,0x1d4c55eddc4b94893dc306825b8defe65e8bc64768295d39585d27c24f1fa7e77bd6e02a12eee972bfd7906b9c0e4c6d5b2ab7255d700,0x181db4898e7ef0f87ddbc6a6591c4ba1d980,0x3468536a89e8ece3bb6193802d7000,0xff877b93bc75451e359bc58622a0d00,0x11fa1ba892465a37ac96cb27c358969346e94665bf28e040b0e98a3ee61d4692ab366b92a4da35979300,0x1371decba3f386704cb7e06ddc062143d56fc3f519282c198d81,0x1fa9c83c06b2a24ac93a2a7836d705359f49878700,0x4ad907422ba8c16827496f81,0x974cda47d5f8cd54da8118a7e8dac4b60d1bc3e7db24bc9dd206533084388b9a70801e08dca5eeec00,0x9ec4fc6e2fdef48a9beb8096deb920024f8b648c78b176ba5a12d4281,0x7b27446f9b1ca0b799cf454b612557bf200970557a451d44619edc4015182,0x2d4af9c5de6fdba3f1519445efb8d8de892cbb5609650749ee0ccf3b5e6922d4d65181,0x31b13ad533fdebe0ee9d2619e0c2690756bb7a3330e12d9e9782e72ebb12832c0dbc61ac26227cf5b9c3c6af8218f81,0xb08fc6ca0cae6d36576540e5bd73ea0293f1d67f3762a949cf145445cac943700,0xc8d1ecf9d3f2e27f12ac251d7e5b90ddbb4791d392227bb812e88e84f0e233960bce8ea00,0x44cabf3200,0x969c7213c487600,0x4b21214b2b844800,0x7813434ba8512600,0xc7e75dc7086d2b06be0f7da8b237053943f5a00,0x218bacca309ebe427da332c45ebc45ff25c47725d32326ecca04d36e9998e4a0de11658f753db6d9ef7b81,0x8bd2a868f218e2e70bfcc395eaa6e9681ab2cab6c19583dc4f82ca83,0xc2972e344a4ac29ba8a95a047de2e77bfc7b4ea330ca81,0x1a521129a7228a92ce8393c4586f83,0x1d6bfbb29481d061684275fcca79cd690f712ca82,0x288c08abcfaab623cd943bc882,0xf83f300,0x142ed0d6bf197ea4dabf58f23f577aa1e5972ca81,0x287aa9815500,0x37a5107eef14f2b821c3ecb81160c0fa8fd581058c6081,0xf906d04debab307b4adb6a628869a3802a38e1096994d5ac2970956b4879e182,0xe86f56519e221cb3f8531d6eef35fd3705e4efed35abb255b7213e2ba788b98743e70654280f15157c02a780,0xec3ea044a00af030a70808b35b1805de129712d6b5901696bab88fb669d37580,0x4f13e2acb8d6837e1975b1ba44efe544d7c13cb80,0x2cf468cfe6be3e9ad69f9c8b7ba27e803c9d79575d7f0410d3ddc8d3ab7d08e716267d9283ae097dc3dfc128c895f9d0b31b7c2a7400,0x48a9be6500824dda1c132b1fb4f2de6aa841d6783,0x9f70af2437786e1630107879b782,0x1dcc08517880d895bd26e94ce5ff7a93b5c42c77f1fb77c37f57b9df0e5f22678bc8fc0323be338734b055e4cdc7b7658e2ceb37e63fd3817918c7f5f7c619a6801c2d54e3cddf2c097d5c10180db5e5379e49afaeb2146e300] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x384 : RangeOK 16 data16 487 data17 384 432 :=
  rows [0xa9c0d5a9a8e6083e9139d2a5b8ac923fcc82,0x128fe0509d9c8f0319107e8f92bab0e8f8a3a6e2f03981,0x17a79a7d7500,0x3087feb928a848f52aba073dfc4b745be450e491c8512eecccc335e73e50f14813052c4310f1aa00,0x1751126c971aaddc5f204c0edcb97618245cb93af3a142b6ed5de35b8ffe0f57e2c7d36a0a131f3e3c82e8bafdf79310199f475407d19f2ea457951c65598228a15bb6ae5748374fc50c95e105ceb5127b81,0x6a9e4cffeeb12aeb653524bbe88afb68a93d0f43b5685ee5a4dbb2391db3aaec38337c79346223014cc409efc40649c1528db2bcd35a782,0xe3f2c9e2a947e3b7d88a110714e2c8b7da9ae3787c84a5058c3dc3666480,0x1e24486bc71749ffcb610f3dbe8b781,0x1202c5b9f1c8bbde8db00,0x3f6756bf44069505236036f704602400c313c3eaade02e1abbccac6521531c500,0x1d534dc6b2cc3659760bfab00,0x294bae3faaa3e60d58400,0x9583fdd06d2c193acf4b0d3fd309c84cc9b571dac0a24edc80b7b00,0x6fbb591656adc200,0x2a5e23929d962e42f6400,0x68911cb0549fb00,0x2ca65d99b021a309ebb526b00,0xe0fc67ed69b9c3bd119db23d78d81,0x30ef94b8701ed2fccbd4be047b9c6ed88eeccba8fd21c1814b6f2e25ed4bc600,0x6ca0141e02be271584262545d2d6db8585dd783e626cde2eed4532ada1242d00,0x84b841da0d8943e661eb16209434891d0e581,0x527866e038911c758a0b29ea354ca3782,0x18d25cb305d527482f250da487c6e1420825140ab74fe07f3fc143b207626c6b09d3b7480,0x142a954bdc683c5a98bde7d0b4b90c3f1659f61a9022e19cbfb4fb273f2e15ed8ceb9d65385ddb813717c8008e32eb80,0x698a86ef34c8c74f218a15e8ac717c9a9e4e211f73bfb945a6496cbc80,0x1cc1dc558efdf74842a163faae3d58c278f22475b82777b9a2c16de1557e80,0x3154cd818d719d5015536a470533c541e2a3b1a5a53ed180,0x1973bd06c8adc4f11e1a0d31eb2dbba317c915baaf4a4596da2b245bd2d59bd09c70570fa76c9961a512848f46e06ac9c9a6b1dc0713b80,0x5445664d73dbcf0a7a4cef423c13381a581,0x9f07c690fed3a546c84f4da6259e6982,0x77ba4b8d4641fba1e56a78da50ed8d48a61dc42e4ec4382,0x8405d717dfa4950490e491600,0x5833ef87fe45835663628dc91a06631d9a396624274f3787c600,0x246de9beabb7aa1d54bbcbc5f31c24ed93a3566ca400,0x19fa6ab51508d200,0x9a0bdaa053bf166c0bd92c00,0x12690781ab92e86e239b636671c0cf78a73f2e490ce8d6eecd100,0x5b367f38cb3e2bfd76a41b00,0x24515c535d9ccc736083ca64060a45622efa71bbc391df820a007fff60afb00,0x5f924b791b17bd2be0150b61a9ed54ca1855eba805c51eedee04e500,0x2990276c1858009f300,0x51b40cf4206bb9b0849790eff75b4ab21486c6480,0x37fb7a17f23f5ce290d93b064f0cf015bef1bfb05f44c2b01e3d60659dcc3a4f91a00,0x14820736f5556e7b316e650abbe8e6ef134141080ea2f779de805494e70a71e48a3bd5c4c807c200,0x79664f3288073658b0be68eaceaa220cc58df11bc847c8381,0x75c1a5ad3da0efb7a3ece5b2ccae76c1148108280,0x3d949dab0219fd62b6198d58549e888ba9ea8784e9b5a3836c77245e6b148f07209581dada1200,0xaf9487751f5f75035b1d9cad44983d915c472d948381] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x432 : RangeOK 16 data16 487 data17 432 480 :=
  rows [0x313e9a9f6c508cc8cb76f714be53e2759cae181,0x274a72fbf31dd4bb89bea7bfd6e6d84155d880e840cb42760cf7a5516ffbeda1ff23d6b80,0xea5d28405119e8ce3566a6ca3dd821e20380,0x1b2018cc82a39a5bd4fab7d96bc94f97a00,0x280d0b6fe5b114901c43e7ca238a037c8382,0x372a323a15670307b2c22e7f6edb0db641c0ea094adf403cc5260005dcc81,0x196de9c99d459aab94a582,0x20545ec1893b0067173293924d3aeacf686000,0x8967871c3a1170df883b81,0x69b7feb17100ebbdad2fc2f3622401b5fdac4d740a3cbb188f2ad4fd524973b5100,0xa6dda6c8a6988802783bdb94e9af0e4600,0x36ed4889fcf6660e4530e264a789b15a1e0ae1bcc0fc2d13af56cb84b8a64c6081,0xd3c544e71caafc6e7d6134741fae65176c6081,0xa5d5defe009815ee68eca4500,0x974ad964c53a27869e25048b9470e63200,0x167bf66377f9b321476432db9fa8463d6599e539b2b94bda482e2350f8161db65b8ec128a1c101c2372181,0x1878203ecfb3c6f26af8dbbe05a5fdbe6f796aa107c1b8f4a982,0xc13c86d5c11d686ec613e971c3fab967f097ba184,0x152b1eab86e910df92c440cd56734e262eb9e46081,0x1a8014542dea331a2234c4747ec7a07955ec1b6b6adac0d06e7c54dc526081,0xb541d4f45135a7b7d6a776e800396465e2305352fe00b65cd7f3412221fcc46081,0x374a7f321d757474a665fb7c3500daa414b311e70a2c1a1f29cfbdee3cd00,0x85f9d3802fc80e6237a3480aad5ed0f5e55603153a5985400,0x10ea8a02d5ab7fc0981f4ba6a6aeeafac6081,0x2bf6e62bb9c6229def12f2765a82954ab57c4ccdcda0700,0xaa70470c3c7e3da6a6a8e0876aefaf51807723d486848d954934278e72d23b47ea378b394d89a9fb6b3c6081,0x6f4514cf2e39921018b93b468aec23e567ae8057f22ff1a4818bf8c8c05bc02e5f275370ed4ad72b75f7956362962de52c9cf66a00,0xfaf8c4343395fb9edcbfe31ea7b47e7db5659ed4003c15408ed35553d3ce97c41e50aca82,0x5855c236e5224dc0e994f039ad7e7f0d3844c1d165fff5df049ac07e4cdc407f39cbcb15ca6082,0x61213532f402ea219f93f0f21fd1375ef8edfa731b55b88921837282,0x16b8ddfc1300,0xf84b67e4900,0x28365d97ac98b6c9a7ad7dbb675cb4b03f6f92956182,0x9b7907b90268a86aee0efc972dee19c30aa3aaaf1f5a169d29340ba194be81f4c896636a96f15b61108e4ce5a962106dc15489226dbeb1946984e9d8aa0ecf2a6ca83,0x3fee051773f8630667743b1ad0ea3239341e17165c599785ae0e4a53dca09f214ce38b472312ca185cf2cdbc6f7e3bbc4010048532c1eef060dde88a376632e0f71de4b983,0x3eaf898a60adc82730940c38e2bd8187819300,0x1fa2ae0378f08cf50cad8c0e85b24e2181,0x8e3c783c8112f02b5829e11a00,0x3aa942e94ceaee4b30a245e2f69c059e0b387800cae4f00,0x95e511dbc821735b79d3a200,0x133b6b747eeeb9d31f81,0x867d4a0f78a681c1adcbd327d807d9397faf0f83bee5c700,0x3f77ce962e4422e9800981c00,0x348d16e997310c9b1c0bbd81,0x4c19e5eb29ddc72fe85e93366e3b87949c49e096a96d000,0xb792db15456a19cca1e7c2800,0x37d7b90e039ca808cd95a2e55390f7837b9f9ed07692f65190a50cd6f41d17af3e3c5acedb7ce4a90400,0x65b089fe8fd997db61e21c1740e586d26479e13a18487a74be23f5c72200] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x480 : RangeOK 16 data16 487 data17 480 528 :=
  rows [0x207109a3159354e955e86a2f9f81,0x29b794405018d26b0f308f8ff90aceff49825501fbcdfc81,0xc5b6b140867aa435e554f99e95182ca82,0x2d18515353591be1dce93829480d5c7ef1c8982ca83,0x15297d714e562e8e5cb6a78fcf779acdbeff40caf226083,0x22ce8353fbd5b4cec7fd8a9f16853c1c67e5b9f491d2158738ca81,0x8fb03d71931c1ce9523ff9bd099f0ca81,0x1639e5120832758d47521e7ff5f5f82d37e1cca81,0x16ca5c59f41ee627d917337b445ce32a6082,0x62c4f5e0c74f5b0b4fce595669cc161b890a77604f8c33982ca82,0x990d070f337fb4f2fc76a58035047830fb5623334567ffa5602d353178f60a7134a1dd64643fda21cec1dba85d03e43299995800,0x316782ef5cc0e2af70e7b8414b99ca3d4cdecf55f5be2f03bc72ee75a4cbf3f4200,0x5d3285029650f7aa119aee8badfc92c773abdfe868636c437cca81,0x54dbe847fac30ba7c648947de38a3f92e68cb80cfd7281,0x374f70f67f91b5b95c6c90a92e64dfe1894200,0x44b2446fb94b7094f173a66926ccbe999cf3d0bc2ac9e163b02ca81,0x569535aff9e7d5c9c9ef82ded2e146ee44ca81,0x166913e0c3f6f13acdac63f9b9fa7767ef0ec900,0x398f50c12c7cc2bc1c2bed7fe749039dc13ac0964ba091546abe3e86f182,0x8a38c4d4a042212a0bf17cf01e9f1ea2d987e1cc0b01a740faf95d6416a85c39b27759f1f84,0x551c147a232053b55286081,0xd4249ce06f25d81bcc93ccec84142c758cd332a6082,0x15deec0045642c1e52a00,0x4f891062e00e0019897cd91c69e8e1d3711d000,0xbfc866fdb280064ae41a7cc2bde7981,0x24bceaae02671cb038338d553655f92cb3a9269cfd1287e9891b1eab81057281,0xb4cabbf0b0880c6844f3cc10f33709514c478482,0x73891ac3d594f8c5480daf8b74bc854769a77c8924830a571d26c59a52325d4ffc7cac801c1eb2766e7c2d94c254d00,0x24dde0b8cce3661011c57df6b78d1046a3b5df5a66f4fd9b69acd81303688a22694b183,0xc2bff7ce0eb00ae0dbddf14b2921ecef832e5d5df26973c7f3a03c785ddb22111debb00995ac491b18b7c182,0x3dfdf8005314865b90318ceb50170636182,0x3f639fb44c77c20fdfbdd0a8b119c608090112d12e5caca82,0x1bababa31fa8c4a6df08086aa7d1b74633b34acc69891f000,0x3b4a8d5f21d29e2b33a4f813aad06736bff4edd11c857d75d9079608af78ca9cc7b42fc9849d984100,0xa06aea868305cbac7255d777958360467631196633e22a2bc8990951c74456ae181,0x161d30dad8d9dc81d105fa79dd5f972a77b43a78821e8037f20340ee7182ca82,0x59a4f46a3e5c1d7d80f641dbe982983,0xe7a727e5be77b830209c0bfeee4f6a3cc4617ba5c45c09f33818681,0x1dadfa98ade85a295eedac5779d40705c0841f48fb2b9abdbbcb09aca6ec9ca192ac42b80,0x3ee931814945028227c6592d90e81,0x2878a80a907d57853d7e69cffc9260e364ec2b989f0434a1f16e46e6006784aa1bd00,0x115c5d79c40838796f17aea4d3d72982ca83,0xf815e03a6df814cf9e43b4282,0xf918bed6319aacca832cd8e6e7aeb5caca82,0xdddfedd56a1435908b42144c8da0f269d6b3a4997caf5e4e6f7d506f884ea57a8a34d57281,0x3055f1b26b53b6bde3e426dbe362530b8ef98448ca9b55500,0x7ead5918f15e4d3249e1e741f0ce6f835f52d7f7ab234126ff161638a186aab53bf4c3a03491b872ab697de07cf88c2e6963866701280,0x6fdcbdac4d1e9d98169e676c421221ca94c829b42666f1df8af4a8dbe78f4fcf95a61e0d8c030ee09fa742955e28386081] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x528 : RangeOK 16 data16 487 data17 528 576 :=
  rows [0x2da1d6a487481200ab55f9ab8819cb3293eb0dd9e6efaad1ab63351b6183,0xda68a43e900,0xa1937817ab2100,0x1e954f500ae4348233b00,0x714000e3ac9b0dc5a45b95327eeafefdbc9d100,0x10a4bf61226ad0dc8436871da481,0x9bb06ed669455d148352e43d8f81,0x58c439206ee29300,0xfaf9ff9fa2913a36a088681,0x1e2d0518981,0x25b1a0095be4a139d4e619b2d2c10f208f848681,0x20e1675f5f722976ced5b837b08681,0xbbf7437a9f7192c90ee53043f40e23a34381,0x1344b00a1068c6e6293810672dbd5cca0aab09d71515344432f1ab83,0x2aaf1ea81056094b2dc499c0279581adf47e63977084c5e4c9d6fdd6777e036a3ba5fa3f8151ab983,0x6dbd5535436c38880713d1e4712779ad87e9f4a7cbdd30700381,0x27f95d6972645f75bce605ebbf0467db862d9929fa56d3b0b7582561498553544209fea648ff114fe609ca6628c5db172239871cab5faa99152c2b1a23f94248c60eb6d320a90370e06de448460a29b063ae85b7c3381,0x2529e4d39a72749e89f328ee7e34215455933536b7342ca81,0xef82723581,0xb64f854b65b81,0xf0907d0cf257200,0x122637159e472f5bc4978052f77500,0x8d79df403f188d182527a581,0x158e885eabede6d8030334c659b7200,0x432fff16b7bb9500,0x99d7a05f4e2f6ccb83900,0x1a0c5a02d72692940e79b024a83e00,0x1b1b8fc518333000,0x2f33558d429b3760e776fd84d830734684c17533a4ca81,0xb7ccd25791b63ae613c899b56280,0x6e49e9f0f63aaba3ef5739484bd66541000,0x5573401be778a12b3eeee636441f01e36def2ded8b7737fca500,0x2b84259d02dfbd9580028b0800,0x16d06d19a5747e5e61b984400,0x1221e5a7339701ed1b1fe47df16e616ec9e06c06081,0x2ca34072a14c5df58cdbc1db321abcec6c5406081,0x5856522d585f7af53661f3965b001a1c350e13f552d81ee91341e762427f1ccdddadd2704276f1837282,0x156d2472e72a2af4f8888dc01755bb892830d586181,0x113c9f655161f6a7ec5401a58fdf74ff6ca2ee90b80befe5781c34d73d3ccb8b1c4b23dfa29e44a7f2a8663c9c081,0x358d4ce4cddf09bf2dea09fe00,0x97f2cc0d703395ffcb00,0x222e931072cbf2d7abc5c58a2beedb17d13830e4fd971bce1ea5180,0x1b25a59d19d809b6858b66935aa2ba62d5744a7983be2e80,0x8ba9328e97dad4536e09db84e8c77623d80f79d741a1b421e86abee8c8498da6783dca80,0xf15f0d4fe3e7153d3bdaa7207ae1e00,0x2b87428a245dadbd3a8d06b85a6cf037a074bc7538f83b3ddd895db9aeaa400c7b7000,0x20b34b521907668bbb4e226551700dc9bfce6f113c02efeec79181013eb6525748f0730f59cb9f8c3b19040bb33ad42e1d52c7070f8080a70572dc826cfaef3d8b2843a68f3cabc3b703200,0xd1bb449392416334cebe569f5623c178d8600a8bac5d7b3a98a910af83b261fa309c8783a9101f835e1bec5599cbd8e6e643b211691cc431d21627534d7f99c0b6256f46781] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x576 : RangeOK 16 data16 487 data17 576 624 :=
  rows [0x3690b95dfd9bf6ea99448ffc767b4ab52c8892594467385692865da77a3d8812dde59ceef2d6ebc13c216a5499281,0xc8bb61e0caad1464ff99bddc9f10356e13508beb8d7d621a46dd19513b4c3038a27fbe18f1cbdfaf0a0513640c39b9251d4d92fc441c8a5a79dc62b0282ff81,0x35e4608d3d4e826e8e90e875b8dc06581,0x6b9160f1a24d3c6518614fb36659f30a8345c1d9a9315308afdf02d694a4fe94fa2ad641a146cce4b591a33f7e310b6bdc205c9fab0d9047200,0xca39c43d63460eba400dddd1c05fc0a3ff97f78908f5c73e4f5738b7bf267ae900,0x25116cc28f0c60aeb92700,0xa0238bc63d9cf1abee00,0x1ec022f304b00600,0x169df03308f94c21899200,0xc9e9f3a9d00,0x1077236408618000,0xcb408c2a59d8600,0x25b70144f9cc9c6b2e500,0xbd5ca45b66d81,0x1ce753116507eebdfa886d36b29bfe2e500,0x2f47ed401256cc533d000,0x1abf3b36f550d0afe82819fe4232c1a900,0x7cc480097b2ee7190a00,0x13648b0e365f100,0x8bbac39e6fa185e3b1466a3a9c45666708d492d2dc53aca81,0xe64f9dcd8300,0x175851a0482fd07da3700,0x595abe70418ca921c35d1e8c60181,0x443fc30490a82528e96c813d863bd2a26b6a8ca81,0x111cfea8a0acc0ca81,0x18f2335c111171589e13a7de3d172e181,0x250d9834d7762cbc10ad22c00,0x1639935ec9f5f100,0x2b444bc11b56b69a181,0x237453ebe8e0382,0x32fedbd4e2b7a1900,0x8db43c27b3782f00,0x622be6801da181,0x306859c7dc743aa3b30625070ce281ff81,0x74973946abf8176a781,0x172408909b99ce5685200,0xa24bd8981aeacc036181,0x53c1d7e630752c02181,0x4f63538e57d62e00,0x314e9dc657f0b495b0f07f81,0x564dedc944cbfe65da033de33a3908a5eb10e44ca81,0x147abfbd932d1687101b3646501b6c3a26c1400,0x53bebbe963f39cbd07e6ff3efd782858ff31c8108793a38bf480,0x99b498463c74dff9ca5c3b00,0xcaf7066cca81,0x100d8ad3f67386dc2f6bfa5fec00,0x141777ffe897e4097e28bd1799fdba9a7d80,0xfa177eadde1a9955f49da3f1fcad00] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x624 : RangeOK 16 data16 487 data17 624 672 :=
  rows [0x171effb1d192592bd978abbd00,0x1da033ded660974c86659143332b2d1f37f973bc450edeab864031955b181,0x980e622300,0x20dee3c2dbd60da877dab8735359e1d81b76f8654a3136c68900,0x6bb756c47b065a2905d18481,0x143192a9fb71e600,0x3d3924c40834cb035cf9c9532ca81,0xb980baa2700,0x47e2ae14300,0x7afae43e418c62cd5a0eca83,0xd69811faba26919db00,0x2fcc62e2fbb071d21c89c33983,0x9e3c58ba974885d17e62bab210200e03e53fd410b6a483,0x10dfe5c02da91f84d2f8f323ada3fceadc156f5185,0x284c258ad729d52670cfab5a190f7aadc2d82,0x189f57770f5389e59ecbd059a2774f14614f6c1183eeb2b72d0ba486,0x966b95d275e0345c7963c22054751769abc642f6f0187,0x5edfa94be0f95249c05230d5830da8b400,0x4fc2c3cec00,0x22cda8b527cc3e574696cb7dd7c6af61c8cc8582120784544bc4f0f7f7f878d82,0x8bf00a1b38145adf57bab8fe102701b27c7249820d9f81,0x15614e59f9acd44a08200,0x83c08aed00,0x16062cb86b7f10def8ba00,0x287cbf075af22b58489341d4f878d82,0x1e9f0dd04a6e23b50e00,0x8bb8dd9c99d78a66e9c7c38bb8c75f49f8e71f4f1e97c7d54e79780,0x58f0d8aa7a3ad8238c00,0x3b5de85ebd0c88e1b52206d0bdf31825e00,0xb171ef3495b900248d9aafdf33d9c9de8682,0x123c935409f56fbcdee8866e58dc1485bc585db113e0d120a8368130a03982,0x19eac45f413d4200,0x713e1e923a726aef8a1510931b0e81,0x9189babe41166531866baabe2c3bb8d20c7d4281,0x7007eba6f48fc700,0x7218df782d72300,0x14025b8a09aaebc78df1419fb0eceeea54589699281,0xcae7c6a9c39e7e16242f6238b3b8cfb5a03a04231880,0x6913dbcef4e5e88101a3c80b358481,0x172f5adbe00,0x1dd14efb46680e00,0x4942beaa5a831200,0x20dcd022cc04b80cdfda8261cb400785,0x29f98413d5628381,0x9e1822da8a99780382,0x851ecefbcea9b08eacd653cd909a92ca85,0xb213a6cfc359600,0x159f77f5ca2bb85e207000] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x672 : RangeOK 16 data16 487 data17 672 720 :=
  rows [0x28638c99ee6d15c7738d8ec024739a439eb3652d00,0x119c8429acbd0bab6a04db264e7d183,0xe09c511af8e7e00,0x1c34b6b4a00,0x34c60fb2a98bf5e0181,0xb2df0c497dc3b6e403ca2e5302059d381,0x1c19880cc1181bbddee8e8326d474983,0x70029fbe3b86d61c074b222c3e80ee51874e928984,0x1096a176ee8deb3adbe6064a2d234183,0x583bcbe3ed7f6ed8dfcfa2397687a5586081,0x2576eb4ab63920c025bf1f45c904db55162d69ff8c00,0x3a557ac620ba300,0x86342fe8de75d08d78177e2e435540b200,0x1f180c8a31bd7522b6b00,0x1d0f39790cfe93a28200,0x47be62aed12dc0a00,0x26eea2e155e81cf5fa00,0x40fd6d4262088bd9456eb00,0x709ca29a71c36100,0xb2d3358e9f811d48dd0044954e519048c12f3217f9e266c108181afdd300f586dda982,0x46b8a5a1a4e0d8d4a58c930403e6a359f3b02bc182,0x861116b11c18e03119b83ab510e81,0x12a0f37f0822c3d400,0x32ad7052da600,0x29b6bfa9610f1a00,0x1342a7d3e13ea78913c993db0e9026dee7700,0x448b141000,0x4c08816d7e647fc791a1ced9984d088f5fcfd80,0x1bbdc9bebae26dc324e8be2600,0xd24b07b3d605cb202cedb80,0x9e81aeb59e369335e9d600,0x15799aefc1ecd7df190ea6f4433f4381,0x6904d50cdb52701010ccc90b4e9e45f7e0f5893b25b4d00be9338298c7497357df8466a1a88053903d1182d81,0x214eed5c1696fe56789405ec557d86775ec1f0c40f4c78b2380,0x7a428d0d421d681459383a1ef069ac500,0x133a67e1f3f4111db5500,0xda71060e8a25e5c1f38e3ef8e5900,0x6a3a660de1838973a6cae68664c2bd23f94a47336540f583f4bd00,0x2df70162cc3e552e4b704acade200,0xba579fd794aab65581,0x53e1e74043f4a200,0x3b94d2a266387cf824550181,0x15d0d1413e444738ad947d1e6603238200,0x26dbd81685f6ac2b9ca000,0x86f6a7d71bca5a82ee77e4b00,0x21ae1a60f1c5dc777e200,0x10d5d926be65b978181,0xc5c344fc30eab878098ca95b089f9500] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x720 : RangeOK 16 data16 487 data17 720 768 :=
  rows [0x5e70b87695e500,0x235b6a963d582,0x89c63846095d76f7fe314381,0x5b9ab2c25f46f1166b00,0x41b01804b722d00,0x467ebf40734157f994381,0x127ebc2f23a8b4d7f0c3f38b5d34d7163a68650839abff9458071ed728e86f400,0x47366336de28cb31e4b0f01d00,0x22e73c244fb46c6245b98707319cfee8196c5bedfec9e3500,0xad4dad9839d3bf88d1ba58995c9181,0x31c209d0637ec748f0e00,0x77d15f274e54c18182,0x5a0da394d742c5e181,0xbd9d10c39152e20e63545b700,0x204701ebda4dadb8af81,0xdc60f24650bef00,0x16cfb57ce29cc88b20ffb7c00,0x9826627bb5826854181,0x302f2480722b22cbc90b74f00,0x189180e2e127f53e2bacb4d900,0x77536547670f80154bb38a165ad78d21e2ff0898024280,0xaf4470c6807593af7176e8cc638ef141a9aeb39e668deecde9ad1325e7b283927abc106d401c381,0x2415abf95bc2981,0xf05a4de721213900,0x1f23e8a4c7ec0ba9efbf8181,0x2363b1acbd07bea299c5d68d3f70a2381,0x504b82752c464181,0x13c5dd1ca400,0xb19c9629df9b80bceaf4a0e0e7641ed8b984,0x1a6614c093699415c4321058f1f8b30403210b7482,0x248d9ba673c4f00cb87859d66549c5cbbfa07d6b43d21f22898491a3c4181,0x254fd44a02d60252de4e6f6abfb144615cd2c182,0x4edf5b8757fa8cec0ba92d06df02172dccca472182,0x67e902f991a09800,0x49291150d996f9a26723e6bab4b60d0d628030f99080,0x182ac47859d79b182305246bf9aa45a1929e6e05adb98ae00,0xf2cac80aa7418797c518af8e2dc4af4bf7bc1b0358182,0x3fc913afc3755b00,0xbc353b716c5a95ff804194ac8def1996429e5843001e4f33000,0x9d09ae539522903452cf8bed4de474a667361b700,0x158db0ea3f8680dbbb50cb8f9e2d172db4d0c381,0x5e188ae79b4fe1624c488adcff7a85abc68b61a3ca500,0x18d7f9b6c3f00fd44c571aae65d4aa5081bf500800,0x142881f9f3da56133b65d2923039e7cdcaf24ca81,0x55a894ead4ffa515a68b77017925c0918c045433ba41e75a60f0181,0x165725adeb65eba09eee6b96e3c8abba7500,0xa7e8a41974522730e1197508986581,0xf86b6d5f42fc41a4950cf225d82b0eca877a9f0f6b3281369ff00] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x768 : RangeOK 16 data16 487 data17 768 816 :=
  rows [0x2b5a46f3088b94894dfe7b4f9f800,0x2e89a541e788df43be238b34582619e1f39716012cc1ab9646781,0x8c3fa22a5cebe0c60e125e9d3c28295d383c380,0x69c7d648c9d3f76255ac90760303be9659ff81f0a296dd5e6c9f9faa26e16b0adc23925beff149000,0x5e4871885c1d1633b615c369385babe79949afeba806aa99827e50fe2babee58e81a288bad4d9f36316ca69367818583255378bafffff4ce39ca1ecf41932a00,0x2f8729649bf84a8f155ec9fdb504faaf496f6781,0x3243430dd522aba7d581,0x4b9fbcdc896a60419e55cb419b095c4c4c14927a469a43b2c34fe3078182a7f441b96d78ca400,0x4c8254fa1100,0x91427035c903482b34b0b8eed40f33fa065dce14b480,0x49e3e1e271c7326c006abadb627dedca7f930be4893ce524f0c7eb80618facbc2f6f5917a168f1f368ce9cd07ee55cc28382ff772b2d5bea3f00,0x5c086e5dc60b1ca69f8561bbc61b5dcb7c6456ceb9500,0x652763f659144e62255a7799d481f5688f08986eaa8347ab9cdf48f2e01ba6794f5bbff51800,0x43fa01daff05f709bbe269eef845131d4eb558a0bca6ad4fc29d68596a08c488a0420ecb0d68a504181,0x14cebfeb5bc92ffd61c6d5426e0301e1adc065579a861621ea3ced644b300,0x8c491ee13fa4ffd2fc0e35df8a6df0b4f938d301df2ba666c6acb00,0x21d5d9d8900,0x7a04aab2848b961ae9730f89602f7e4349ae62d039f69abf7bff00,0x32ba71be82f2eb174a9f95af4381,0x1a59b2cb21684e7e4dba83f1ffe41018400,0x1acccd5b629fde80b0c225b1704070385cb00,0x3a2f7dc902d03189fb598dc28374458d0de2e0a74e0f7197ea93fed5ec34c2e363a6c184,0x4f8b2d4c40ca37bc7584ac407a99a89714e885a602e78bcb4a8182,0xac8831d0483d4cb6a0184a882d1bd90f5b4b42fc698602183,0x48520dec6a7f099580cf2eb87c367e51e556fe182,0x227cde42ba3d6a9afcdb486952a946897d47eee0182,0xb9788e9039f716d20b989279d42b1af8982,0x170d3b2221bcdb594649cee72c6285dbf9f23a7aa00,0x492b292177e4d10d536beeeae18e33c911fa732cea6236553fc8cf9a3862758d707200,0x4f149e304378a4d03761aab13ab529f5c9ec12f8d78656b64650c91390523c5c6359ff87e00,0x29f90985be81e095ec6af9d51343b6ea15a4ddfa81f2b8c192181,0x2b19389efae6c54c965298b6065793706d016e7dd4d80181,0x24dfdb93107c700d5cf552c40282700,0xeed8e2b88cfc644710a181,0x60104da52fbc7efa22db2250e62f506b5d30dc7911035d28c9d592c43d3f1ab8da100,0x3894364ef5b00,0x3889600,0xa0ff079007c4412b7a6fcf803469542755d93e70859b5600742a9568eaff8187ac19aad7497b482b07f6183d68f1db182,0x5d9a569cf2600,0x7a1d213bb900,0xf68f7d1fad2910c4be00,0xa506880fc9dc600,0x24ab488b8464e293ef26e3d2beca82,0x1c3b55ce005902f4f4e467883b7780b05bd54193f8ea965e9fe575cabaf4e4c384,0x54d8e021300,0x999a01d6ab6ebdf0b9f548461000,0xbddca6a2410f3edf01f1f56a22c36621a5cede72580,0x34a77a6ef7e040a96e068eb597f00] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x816 : RangeOK 16 data16 487 data17 816 864 :=
  rows [0x3bf23b89a6e94a0a352ff6b6f207fe88a4597170c0cdddcaf316021684aeb24308a0ea8d11fbdebea4f731fb048d93a8f376719dc9e8a7df2a6d61cdfc88706e76b637c399974be7c71cb6c5a4c9e4700,0x14a26c9cfbc8681,0xef997f74900,0xbdff33cc24abe1953733a18381,0x249cb91f6d37040f1e7b902300,0x1ad5a97f69f9700,0x360ccf675bcd6daf3b00,0x2ec22cb2bf1991badb11f1ca0c4c4900f2bc865c80,0x4f9c58632e077a1bf10a83d660bf2e480,0xe51df00388786cf5179070759c812e861c2c051588fa9485400,0x132e7eaf28c1d5b184db79fecd8de2aa75d1c382,0x1653fd644114e803df522d1c853b98182,0xfb74716c10fd29954def19921adc300,0x172692325b9d0de82181,0x85400,0x2e8a8cb0d5313e0fc59be2900,0x10064feae5a53a4c10c74d2c2cdfae3cc5b76882c9da37d51fe2ab2d4df338cb4187bd600,0x422abacaaa45a10be3a4b9673cf00,0x4311ccf0a0cd980cc079ccd2cb7fe8a7f5ff5239e614a99a00,0x2cf40845572ce3c1fcba00,0x15aab524c206b8875f1113f57e1df2e804bf980,0x1beb7e5a084759ef3d7bddaace3a0b8ac0e51a79d1d06f766f553a7da0353d5548a52ecb81,0x290b9daae2f152c00,0x5a56ad006516f44f10f5f7c628785382b543f1faaf5d8b81,0x292ba043a06f8b8665be855c1acb800,0x12c80ccb49fa48a0ad8c6593164b80,0xc0e586bb75ae5a00,0x8a05ee7c60a270f69642f65a45480,0x14817761f1656e00,0x775a52ff800,0x942b21067ae01a00,0x12add27c7e77a0522164b30e82,0x38ded17a3c6cc559256d61700,0x37042cbbbce10051bd1a83fd5552f14181,0x13e8634788a1051834d7f7d00,0x8bebc173841e2e5e996c181,0x1240be8e8568d7773320a0c00,0x3da4c5b1f63af300,0x1a063a4dddf16300,0x311433196e1961a2300,0x1538316e55970d64c056dea3a00,0x20527aa212545a7736edcce0bcda8da4303c1622fb81,0x6f331d2718c389c6e71cebb788931e2b109d8a8880,0x457898f4e7e8a700,0x67c3126aeec8de00,0x98dd339176baa2ee509f01e4f00,0x86d3de2d8378ce4066082,0x289b3efb3eadb76e764efcf88d36fb6c64e8e7380] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x864 : RangeOK 16 data16 487 data17 864 912 :=
  rows [0x49f50678b18cfcdced0736900,0xa28897a7fd2d7ae83100,0x19356a637a7009da0a9887a6fcd400,0xc82186e6607b9d4769a05e70181,0x14bda2b295782584b2e320e00,0x1becb42e22b8fbc9c9178aa5e1800,0x33cc50b3b5ea139218300,0x6b133f4e59f3bf7fc5719842d0944e38181,0x912891c7b48cb1dd00,0x3adffa58afcc5804065f75fc60eba4c9ef2d5b99110a286d472c81,0x6081de00e13f138df64ba316703286c6b24d586bf9fbab563d291b9229ee800,0xabc2a653ebb32a205c4336f70a46b3917b81,0x68679cb4069fe5e7ea909fa2992ea8967600,0x4c4d7c585af0b226e4492d40df79e8d8e9a4e00,0x149730d98dd260750cea655db962d0dff19248ab64e75070ae5d49abeaf70eb84,0x4df85bedb3a308810ae2673da17a9e8e611497d64c69f78f422181,0x8bc0da482b861a17bbcd35f0e0f14f957973481c8e8fa55cf50c00,0x49161d713d451f7a64131687e7afb48ab1c7753cca7af8df2f4221ce540fee00,0x60cc9a99ee5a47f5f5828b0f434c9c8510f5dd51fdbf82b2791efadeba805331b441ef7750595879e7c463723e123c81ac94181,0x1763466865e07b23c2ac3f2ed7b977172311f357d11f7a693d596812477be9e728e3600,0x8b8e2bd1ccbee578f9dc1ee5375b99994181,0xd18df74fed2c12dd310d434e36edfc77fe975d6d750443205382982306154ca181,0xdd03ff0274eb7a0698182,0x23f3572c1e87eea182,0x3be09b358ce1065e3ab98286d2fdc9c25600,0x4be0d0896a804ec5a1fe00,0xfcba55b61992bb4e114357c7969d6526981,0xb3fbf58581,0x4bdbcc9d77ed92ce112cb9f74fba5eaba0042dee99a8b4a71d0cce27dccb44c26600,0x4dda562b77feab6acc3e1dfe9dd6fdc6a00,0x184bcc2df120a616bb0d534b0cf6768564ea5b08eb00cc84f660662b5d93ec606367fa68b2ab3262c4629fe9308afd331af569fffa0bee4ff4efd2a3212d770cf00,0x135b686c3464d1ba219d83ed7d5947e71b8b1b7e71a37fc2299b397d84263800860445826c1c423ee8f191223140b2facc282f374b8db2e0cd6643300037ae53df4e652b18ffb4da67783,0x12d36225768e93a68b6973c01fdac65385fa5600ccff16597b7f6805589181,0x8273203e662aaa900a1450edaf0053bcfe774276b5232017e0d1bf3963ce08ccdb1d155deccd0ca32eea21766021880d133f5864889f75407bbaddd87c518451f95aebff3547dcc9400,0x1825e5e02f58fb32fb3f39d10770531a1b81,0x3b60ba7474269a564fbca36ec0d903d9024ec080,0x1e5d1a2b181afdeaee9a2c4c4ac9f280,0x2fc6c806f876c7ad4be12a6addbbfc6debcd691335b33782116dc8aa8300,0x17dc665972252903e86e553749f384fec48151027a2b5a6a01576f373828ae233248580,0x6975c34fdd518c1e2a1018f5064b66aab9b550cfddb7715a1586fed99dcf93713fcde05dd9f2a145a940da981,0x2db3d5ecd27b6592d68e4f4d3fbe5468d4a73ba3583,0x2ec3614a7ee0fa5815d9cef5c48986c305868a7dff932891b919463875000,0x4f289c642a297bcaa4efbbc5b1400,0x162abbef8677e5c3637a81590f0af669e100,0x454851787100,0x103881eecb3e181,0x1c17d070f13581,0xc002a4a5d672400] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x912 : RangeOK 16 data16 487 data17 912 960 :=
  rows [0x7d7532f2dd0f9f45f0f9aa0ce12f70e14f01a93979498d9d267a9ef6de279ab00,0x419ab7e4395ee17bb7290d83d78309c1e6ed48782,0x689669b454a139e686b222dfd573239bfcffecd498f4e3340e782,0x1dd114adef99e06494638a820920d3e8a71e65a67b3281638c59dde8684,0x23dd882f0ad9cc8d407911e887befc4270ca754e026ab4246a8e79f9b473cbf5ff8490a81a783,0x209e3c83da604eff410da2e2bd01bbfd80e70f65e1774d4098702c315e40a6e6640e1bd7b00,0x35b3ab8cc357eb843792a06cd4e3c1ad26c120f49580,0x3ebb794dbd8faaca9159663e315b81,0xff325ecccb6d6272181,0x3a6776b4e091e1bd4bd7387f6de6d83e29731288a4900,0xdd4773b89efad2c5f80aff39b7bda900,0x1aa172687fe2a0839e4aaa0237287560c0c980,0xba1966e2ae6d00,0x53d5ad350c6e74ea1a6868d6f1288cf5e137030687bb1087e74abc15a842d4381,0x118f2c3caaed7f418caa685267667346160df7f00,0x442b9e5e43db133b198c283e60b6400,0x6796e4c445e33000,0x14182fa0f3e3859fe3b67613600,0x14bbc4099aaab27309ed417da52b5fbd300a840e00,0x1df3945cb6ab437043e11f845b44d44dd2ade37517b0d285700,0x5aadcc49531a55d976d27e95828fe924fa98b9406c381,0x11d49d6a54e37a6136e331fa00,0x3aa4d2871d0079777a3d21039855876569a817a580f2080,0x70e5d85c92eb08132b9f3edd793ad7f2233209035ea49d715e2cb8b432f82,0x8943d8cac7b77db74f9fe770d0c594b2860487241aee52c731c81be826c75722dcc4182,0x711984d13b2bbf0d3fb9d141b9a64b81b91ce27bc786f99c0e889468175fa0c5a2e4738c42182,0xf7a0702b9c467d92fe800,0x66e7283baabc46df3a34c48c1b66061500,0xf339b4bb9d89982b12256400bb4800,0x12ec2dea411b543af2051a20545ed00cb380,0x4029d87449c89aeb0df2f410b80,0x1be8a8836de39e6422c6d30306d86f045dfaefc3e63b390b5b9170dd74658405a1c87e676a140830c09559c5814f4184fe9ce96572671bfa55ee9e22d14db266b7221f0aff9d643463939e100,0x564f22ffdfb2aed2a79347ee8562f70562e00f4b5d03f9be580825cee4f09e8c3981,0xb630d1549b4797f4be92d79b6b7cafb0b76b9502211dd91c065d12df83185d8481,0xa00d4c64600,0x121ff4e4c310a67d3b555b34474b9d465880,0x25ef099339dcf6c00,0x1e9d20a25f00,0x2f2d613a67eda53719908f9a34382,0x1840bcd5be95937c20f9cc94c2d3e7a843f6300,0xe15e17b07a124d408711263780,0xc44dda1398ea4daddaf6b7ca93b726e36cda8f6bbeb20fd7ba4d034f802e28352fa2b86,0x258d36e7943e59e2c920341a09bc23e574cc1ccca32ec881eaf5845e5c829cfb835293de31f732624d582bd8b5b55c65a510f3323947b50392b3b3efe7a9eced81,0xc63940f9c088ba9fcaa80c24c8f76781,0x2d36448042ec4cfc8e759e647179d4b82,0x49cfe63adbad1b33196f151eb152422c3e953f549ed8024addfe26221ebe4770b7f9cd756781,0x4ca10705adc7a3665339715ddd24e7f8cb1b0fb5bb29dae00,0x184c7b3a39b914af2e9b22e34a1b882a5022d1f00] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x960 : RangeOK 16 data16 487 data17 960 1008 :=
  rows [0x19ca2d1e96fbad3b1a2da64af2eaeba00,0x5a041ef98ed5f8cd2f00,0xfffe54512f5189fd7882763d0cef0058db5f531a2ae9b1ad49095dcbbf9a0d41a9583,0x10d12f5a935caaefbbc051d0ac4da5fbc015dc3ae0d9016432d77a185,0x4b49c4cf3d5b1a8dcbc80,0x302f3e5a1a8ebeebae00f6f566111ad1e5066bd621a99660e7bb1a8385,0x1d2aebe70b88d7db173967409c4996ee4ac9052409b83,0x1d497ed67cf1968293d4bcdd130804a52e981,0x36e8586eceba5470a2988d505d714af2c88bbb8f00e868380,0x472c789e8a787d2ba8c39c77ee49057b12c8a705a10aef0123ba2063a75a9dd3e1d9e6a3a4560d4ff6e0a176f50602aab04384a8adcf128114e9a01f00,0x2cd650a9af60cb8f7c53829b08b12c465bdac0ef16438f61ea177c11096328dd2cb1a3689bee908e19439968217a0609c958bd0d790c50295f5cd8a797d00,0x4008c0f3b1bde93c75e601a5419276009a5e941b9300533cc8a01bbe53d08690521af2d0d1d9ada18223a59583a6b3de073c90bffd8c000,0x1ab9dc5dacffd257166bf1f04a1cd4762eca81,0x55ee0be5c3cd8d3bbfe156d34ca81,0x7caf7270ae7b7003761993ee4186d1159a94122b00,0x23b393b72660b9780849122a6fe91fb5f61f3fad847f12f81,0x364ec880dae5cc500fa3d7729b2f81,0xfeb0b559d68c69b573983948c7cdd2f81,0x4e52becf2e494117f08ecc26c0da9ca5c5f6ae07e0e1e1e8e1bf14258c183,0x124048bd05fd69e00,0xebdeb1bb1f8a5f90e81,0x18ed6e37fb5ba2a3d9d910e81,0x47f69739b0336d7e97426ae4d937d8a8c9273cbf983,0x23e1022fbad9d3094552c2ac7350b00fb9afafc5f36fe396aaa5d50432a0f53aafa7b2677aedbe4f4d07181631254e8136c65347fc3aca84,0x41a445b4388ef1576f000,0x10e8d685b37e540006b9929dc0f05ee34f84ecb8f81,0x2af36b17695ad7ca6d6addc181,0x346c2f409b03c3f1a09f8bf64bc9b2925a26322387cdd9fb882,0x9eee6238ea7c8770b083dd8e9dce6c139f5f21a69545e93a3a38954a4d21629186f878202d418f0edf519060183,0x4115f8c9d40bb714d217ac827caa9831f3cfa1ef9349a302412f3e60100,0x1aa9169aab51e003b81476b75e815673a73483d0efe982547723400,0x1395a43ee4099c4923b799e900,0x4e02801889f4d0e5f19ec85b180d7699421980c84361d1d0d02b157690c4564256093f264cb9a6573afa973cf29d1f457500,0x94a09a93081dc38e0c9d9097e187dac3a64383,0x1305492dc0615a46bc6984da94aaafa644a108a68282c27fffc1417af402fb6da35de91a7cca00,0x8684030cc00aa73491d8f2af9b9681,0x2fe6db54a57991cf84d54ce28960158a34cb636238c71f3cdb6505b23e92046c96bbc00178b5e62720729947ba0ca0f0f00,0x23bf3fc14cf4f411f7f95ca6082,0x69297e5d0daf3c040793531859681,0x6240b4da516ec09c205e18a2a6480e542d170720b7b0217a747f680efabe44281,0x1973cf88fc6aee097aaefd2821a4282,0x22ee6d1c6ae016f0c5fc35378b0d0cbc92c21cdbf82e4282,0x9cd3f1f2dd24ce32ead36994392bdd79ac8ef06a9ece4d04f901210a8682,0x4e15239460650fca5e5a2ef41068682,0x6d0bdb5ae04281,0x3ea9760750310108b45ce1cca0fe34218d25a96e3d55004281,0xf094f970da2bf3e692ca82,0x73a989863b8a8bcc01c0c9352a5d1f3673026354b85] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1008 : RangeOK 16 data16 487 data17 1008 1056 :=
  rows [0x473381cf0628e32161a24a0d2aa80bbde204bfdd8144b84,0x83c0dc5b3555d81e2cd097229635ec182,0x27d4044070c5deaa979603cf6bcb28683,0x24a61b3fa9977c74fa92b81,0x1935091d28aee1963f64665a6e49ea00e13f0b82,0x9d11f85ad306291d01a91ee9df7b7cf27098c5af2c82,0x2537e49fbd395329af2c83,0x992374ca993fc00bb9054be95a89765b2c82,0x2f6bfa5bd89fb8bce7094d9095632984fa5787e5af2c82,0x39d19ef4460608ec2004a19a3bd6184,0xec2a61f1fc8681,0x5c3771ff976e8fde60adeadd73b9f6cf33ce9b988c1fef494ef75af0e83,0x9c6d5419599ac3ed34f9c6ac52360cd2a10e81,0x2fa22859fd335d81ba372af3c7e56ece8d1bbd20773a4f816b0e81,0x2250177c16c4a35912e7a2611e989702827430dfe1894be054431e7cdd87bd684d221a2f8803150b94b80,0x2efc1cfe4d8d6000,0x6b33d5e8bff3a83a6d1383ed2fc600,0xcd08ee1943bb8fc2292579be2c3f980,0x12f0fd54c8180193f34a3c5fd6ab98c3fe479fce190c2b900,0xa6390f167dc5296420181,0x3be309e1a7f3408491db2ebd00,0x2e6106b6f3a8f67ea97d947bf1df74889422782,0x14113d29ccb566af3ea36e81,0x1392d4de616542e039e4982,0x5fb2f292a6686f6902300,0x8ff5213a90fd9900,0x4661294a4f9ca2975160181,0x186a3cf1c88b4732e6600,0x18724a6975a05c00,0x1b3f243a5f1827041d7125b00,0xd5e785c2832bd69cdf05bf00,0x6232e06db649a830996f02c00,0x1976c7747370e624effd77000,0xa32fac2814117415b00,0x78146cfb7ff8b00,0x39c240ee2e5dec850bb0166d00,0x6e47d7cafd3a7e73b4181,0x5e1946b37e669e00,0xc4cf2dd3a00,0xb4f89baf80182,0x6fb2da84bc2f6181,0x22c26b99391cff2d86ee9caab2a843b1b585,0x5028453adcd42505ca7cc463bd971ee8ab5ce143b4282,0x1fb0c96fb957a200,0x2230e262008bb5313672739510b94ff36084,0x2a57c8c7840ac5ad58c7ddda4affc2a103256480385,0x462a6057e203671af216160b1fb1aa1c04c3f77e50beadcb0e84,0x49ddeeddcfa95fdb50c3d5708f425b1fe0a6b626c59ec954b96081] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1056 : RangeOK 16 data16 487 data17 1056 1104 :=
  rows [0x5b93af58c7f87a4361d1732da9b940dd3c0a565d24282,0x2c3263a17c44feb0004d4d066945390a39dc071000919b512680,0x5abdd88bc4e9a22fc24cefe08ad45c5d87c9ae2455fd916efa42b952f55600,0xf92c499fbe74e5d65354efaeea4f043faa0ff04ff67f14300,0x107d21a6464d07e88bfeccd69fc39962d5aaaad29d9180,0x43cab6b300,0xa34d8ad53e714ea55877b810193b4bd6a14bce5ac795d4ddf80,0x287d7da9b37544f2f1b81fa6e0ff975cd251dc7a34f675636662400,0x1954ad8985711e95476119675ddfadc9dc92f231d0a50c3c0e3800,0x710521b6fb49192d82d2a26b86900,0xa0383f228fa035d528326f5a5bd8aa5a8ef81,0x9f53609eb5d5ddc4472aebefad66c29bb89c101d3c718f954aa4eef4270319d688800,0x242f643eb4df2d9b151ada8800,0x2ba99e1eced7aedfa5a818fe3ef8d4398bfce8bc6f0d6bf6e44c156300,0x7d579b0675a640e0f243442eca1763313d9d00,0x27bff9f8cfc93d6ad86a1326f358d840d70558e1717d68897327781,0x264d5f82f2e55cd54cbf41d1c87fa221d7a36a62e6ad180e36d8b782d47e4cb330fc432300,0xd4d33ccca00,0x47765e18b8619707370b9d71172954dda51000,0xd7320335918b2de08283c9ec09000,0x10d6c55f788e36eaade8448ff4b6e8c331f919bc4dc3e9dc90802bbc240500,0x22cd968930f612199bc80e4f2bb56ec75a1ada59fdefa946c9b1d00,0x40f873014cad27b09d36d379ecb3adbbc867b4b4dda5f6386a17c0705e00,0x15a9a9c34d05727b6abc2eeee924df88c3f331c65e00,0xbccc0356eedb485f4ac912e57d525765989eaff6752ecdc8113345ac0c57c43d291b290e84b00,0x406561520cc00352ea17d49785f723f4b6820bff6cee37dd3a800,0x3af1720619892500cd81c748a75b2bf387655848895f5bb6f9e3866bd76ec1e859cc81,0xe1f34cea0b4be0b2b17c9f90e81,0x2fd5d3e76cb7830da2de1116e70a891ed35461cea2164ce837af7217b090000,0x5ddd82a7a37124e16c6ed65f6db5a01cc8fa788d60e04f71010e81,0x970cc3f6a0ea705148a8defe43b68f89d9b9daeb3b4af5d4741324616500,0xaad5599fb3e621eeb19d3834370359139218316081,0xe124ea841efda3e03423f59ea4a4f77a107ecb43b6082,0x33da9bd2a2de4f3e9a25852e32ffa3bc518f5401acc4498e0cadcbc883,0x177dda95dd85f3b3dd486f76a01600,0x2a2c0b897f8476ecb0dab9000,0x132b32abf97514ca776c15901192840514c196081,0x1518a1eb3b8d6ebc4a6f6326dbf885603274befcb56f189f9d519d4d96081,0x9d38a2614a927714a007afcd6081,0x79c3fb35b45fd4b4045a0159ddac2711c3195827649cd39ee3870506ed9605a13f4c0abd70c67dbc00,0x23622d8342a043d303cf8067d197584f636945cca755c85814283263e0a718f3ddcd7a48487c871f900,0x4e163dbbc7f5b7310d589761334026ea6d05e25f4fba4df11d334f48804d21431cafb200,0x2d90da17654d68cb85001addd36f9463f56081,0xd8945f2a910d251ab8ee1d56459e67371d44fdfe582158b24f00,0x25be797815d08d8300ba945e8983d106bad62003d23b1ea02bb701057f5f350571bdd172c23187dfab9e5120fac531bc1cd795c93500,0x9c98431bfeb0a1793d8f4e1ba1e8bb92985314429050c7aa4dc9eaa076082,0x1264f2aeab051770c87e7a139c850f45b16081,0x63252f2d4bb30245e2a2cbedaf9295032980e345a33e70774b6b654f1837282] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1104 : RangeOK 16 data16 487 data17 1104 1152 :=
  rows [0x74db783e2f088fc6a50e81,0x2f062f65f288ac181719ada70a50ed0aca83,0x1cdd9331ee0c7a7c3993669fca6d85,0x4612c900999d031a74b96179e2ab36e3e4d830e84,0x71c29b6d72cd548211fdc588583b8c3b2c84,0xe898053b559a0152ef4a67c08ca81,0x1b680adc909cf3404322bb103d17854b9c59ec4c34866082,0x2f97b09a1cf91a589cd563c6081,0xbe36e9aa2ad0bdcfff00,0xb438c9279736d5cc4100,0x18f9b21e7cdf6a4f82,0x74c73500df43b6082,0x5644059eafce12769b3f901df5b00,0x6beae03ca742e65830e82,0x55e31a15d429560939a0166876625a3df00,0x2a60b51a19b99940570f82,0xb7ff2e2cc5a344ca81,0x2cab2a39db805deaeffd438743cf3021841dd7281,0x12550381e6316f0904384b46081,0x213698e734e067bb0984,0x332cac4e59b042d8f3a5aae00,0x150d6444622442b34cc6e520f27b2e30a5a31e0755d233a600,0xe0f215da5ca2c65a77c26299a19bafbe16081,0x8f914ebc3bcbb8f25a4f10a8682,0x291472b88d00,0x12899adc94b4692a4f1560a9c3aca83,0x362322610a93a43bcead2bca621fde15bf68d6c30ba969386e35159f0e82,0x2f7ad00207845476dd93c050af4e00fe2594104c578d7b09e54389e99be70ea981,0x7dd45fd421fa0a52ae41873b454801d650060649e667d63444656245c9637a982,0x7cfde1a1cee843da167093bee4d0d494ddb99a1a220fe70232c4005963f72601bc0ea92b62fae8185,0x722c8fa03482d6751c7fd1c9517c3d2588f92e25ca32b0e82,0x80976301e243807d4db81ec357c96ef744ed7d2fd6eb8dc972b885130cdd48ca81,0x42357574aae8501382196be53ba2aa9af5d3bd0de6206081,0x1373874dff8c290f87368653b26488d3aa687fa220975c9ef5e2e90cdc090e81,0x7fc89fc8a5739a7dd1a5c0e7aafc103bce0416efa420ec3b8682,0x56b52002cc359aedf0e462d7296140c8b15fc77d34fce344981,0x171ac6be686a97759ac958aec9af60a3ace47fa1951d4c1a028e850e81,0xce559867900,0xa265507897b884779350d10f28e10a657616b1e51c295e30ec68c46939b50562906be4c60500,0x5a1eaa34055a814f39851a089ad10c00,0x76d9e07b46da0176a5f62011bfd30ba69ca1defbf906030a6ff558181,0x28a015018683c41b9d9c0ed6aae432fe4d5998de83922af1f6bf8e29de7ae953c3b5060c3aca83,0xeaee68bdae1fa1fa2ed5169f04af37951c82701c1589a104999295b02d8002f7e7a374658dab96173182ca82,0xb466639128a8ea0e58c1ce5e962697629112a618f248e87332bc8dca6084,0xf777873ae163c9ee743b83,0x7455bef6aea0b6d4c7afbf68c49ecc182,0x97a82bcbe662bd1b437fe87f69461e781,0x1c44c45a15c4068c645563e21ef8d485ea080] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1152 : RangeOK 16 data16 487 data17 1152 1200 :=
  rows [0xd871f0c5e3d582ec77bca3da52a4de836098880,0x472c4fb217cf4f8702a9a0a998700,0x67c5bab009704e47c49c3b691c9f0969fc3fdf49a3d1972e092b920664dcb2de1b14733e319d9bb4ba6cadc4d5e9920da2d44afc578e03ae51e74838f8a20ceaf2438f2474e0a2e182,0x1cd07ca6d49b3875888f8ffda357356315281,0x1cf83bb2a836f74bd74bf01cc4793905ab4fae2043786900,0x4c0edcfbc580360ba181,0x56eb67a864b0fa1bd81,0x4a2c6f358bfb5d083b61517050ed4a4283,0x183d02fef6a6074a3fe8983d390e90b5283,0x8436f2aa27a2eb6555c6f90e70e83,0xb2e9a54fbe2eeea41e69008688b850029d7ba99d4102224f313c175c794d64112bf76a60cb7981,0x209766811ccefccc2d4ddc2af76df430793fb6d5f500,0x252e49d0216006860edc3bd95281,0x12f765ad1d355da1845805db3233861a324a02e15907d499eb5c7331de796e900,0xbdac76afb0c31606a8bafece4422046a79efd9deb7981,0x19035d99f966f0727800af886d4603cf5f658af2925ddc5e05578760395b7981,0x7d9cd05d907745274beb9fd08100c649799328d00,0xd8f5ed45c693627e16b728ab525253fe181,0x73060c257c5a236ddd66918e07a2865b6fb981,0x3210a0915ed38c0a39e038368103e250181,0x510b9f9b76266575981,0x1cc23e81ab32073a95bd7c91a2fe31c03d268b1382f4d8a00,0xa3028bb1a6e8bb1cd08be28874d98c4181,0xaf230b802b0c3bfb3b834b5b66b981,0xd4e0f2a1f0b61c78e73f16f938106419aec7eb77943ab981,0x266114b21f5a9d3a4daef44a8832b66d109ab4fd60575c7284b1675c569f7c34aa93526bc5b747785,0x9b3c8d07c9be43982,0x14c5fb5409a89e9111c8a481,0xcb30a4b0f25dc22411b10da7b34e4600,0x8142dcd7c26f93910181,0x18f84e391602aefeaec485c142bfb97176d7f745421df133f5dfe8ab355281,0x62da39b59b2788d34e368d7ba33695e8d35d6f81,0x662fd42f617c0adc218bcf6fc19bfde6be3f8e3be5c20646d51e01104a3900,0x186ea366b0277c4bbf9f867e67a1ce5024014500,0x8169eca630e2af6051d23bf376b8b8e6dd85fd800,0x3cc5df2e7257e408ab964f28c9e0f50f8d3abdcd7ae533deade543ef0eea3dd5932731b210ce02d28974313da51f984ba70340598031a0aae41a90cf76581,0x1e2bb20740a40be6040b60cabae42902fcf913204ce9d6781,0x77391e4c63bbfdb9e88a03b44cf0181,0xe454ad521d346b93e05b21e34cf4f30182,0xb534bf8cd2dac7ee4be9c4de4fe7d7288d5540dc20f80,0x904f500b300,0x50a9dcf4a37c4d472cc6c21abe300,0x1d1c5d526674ce00,0x4e351d2d40fba6ac8173e86433c600,0x969d3198d978676d73b56b13fea78d6781,0x9fca1437320b9575427ca468a21ff79af65d500,0x49bcb2eb818dacb1be7a57dd94181,0x1acca1842d0ed8908cc9199005eccade00] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1200 : RangeOK 16 data16 487 data17 1200 1248 :=
  rows [0x1a0d37f0db88b2c1b9c1b8cd0f3ff58a2703af1d7042ea2ab100,0x4686badf2591858a4fc36c550a71285117b3f9ac1dcd400,0x31d416da48b5860bb5ef4f0e7457c32a66dc0f0fe00,0x481213e7f0bdafc7dcf79aa4a4754312dca606690e84f2e041aa76a00,0x163b7b8ab25819cdbce0ded14d8b469098db990b3c00,0x90a4b026f307344281,0x1200c32205a642587cfbded8a4bb5726a7d2e9b00,0x61d16187fd1b112155ef803ade54aa482,0xab5339ca8dfed4fc133c715281,0x678f104808d7411189d315d80,0xdd20c979043689d5a504995281,0x40c4c2538c2b00b436ba80,0x4061cac5fc56bed1ded4080,0x48fbbdb3d978de51754beb2389b4f6aa49164baf603a4258ef5324d3729e9e09a472bacaa2ef83,0x28dec5290a3961566c74453f9e50e81,0x31eb79d533a8e761ba49a6b0996c3b5283,0x2847adccf509ac593a83d11596c3b5283,0x15fd721ec324eec20fe72f8a481,0x3637e2699b3edccf9892ac0e234643aa482,0x4130f83cc7f8b5d551e1bd05a09165211f1d20feac38996c3aa483,0x6a4aa0a4c6fb0af2152ad68f7f2a4e5b0e84,0xaf05d6890c0f5bd19f18877f06b1e9fe12804f6160aef66d9681,0xe501edc20a843dc5e1f1832b0722c25cac0e825e402c786aba0743e449629a63400,0x3d2bee3edccb6d68788a481,0xe3d0e362e81ad054aa490b0e84,0x203d16dbe006b92df68f9f813b58a69c13b2e935f854aa482,0x102df354904028eef9587a59a0588a481,0x105bff195a3fc51b457f324138949fa809784,0x1a2025a2bd5bb91bf126988f74390e81,0x3f9f3e9da2aa2e299b8cb3da7368d645c0c2fca59a988,0x351d23501e160748a76dabca4746da10ad786,0x63ce57c313c373f8bf766c9a5d3cbadd52e5ba083,0x21d0315941c721b696847dc8a35ff56ac9d7bd2f0b1eef42e93729830ef22ca87,0xf57bf33dce31c57387d1e150b86ba30e84,0x723060443f8afa7d33fb83,0xa12eb26632b2b3976000,0x2f4f41b289b74ebb7b838f6cf785,0x8ccbe59eff7c284fe5f65b0eff242a935286,0x240028cda8db6df215c0881a854a6d8bc7784,0x1c84cad9fd6dd4580eb7b69452997809ccec24d246a54186,0x5b465b9c50d3a70ef9b21b0e82,0x28201c37774792fab08bee5032d5b952cd4b96ba30ef6ba087,0x665d48094b4f8390ef6aa490b5285,0x4d626e5c275d675af8adc200,0x58eb1161ebe9d9968798d5b202bcbc2c00,0x141266f29c7562dcd4960dfe224181,0x3e3a52fe4f9fc800,0x1d9dd1f39aac474f36f70b6528f579968bdf962181] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1248 : RangeOK 16 data16 487 data17 1248 1296 :=
  rows [0x1a4b36b2d465d71c21b893e1de18879d59f42b4af3600,0x16a3072fc0c1aaf443c2ebff00,0x492680ef11417abb36a406900,0x8905e1f699bbfe5c4e00,0x15e7e787e69875289f9bbf71691ae716a54a064dbb62f81,0xb4b010c8bb0a4d9c0c420feba992e00,0x6ae4623fabaf55d7242486a00,0x328689d317fdbaeb71c155a49e4600,0x3d3e7b075a0b0cb90ba699e5d197bf4452c950a3f208800,0x539f3ec3a795d320059eaf81,0xe69c1cdf0dbe1fa5d3194a49e3ce8168b5910c4dc3d61f02982,0x2466fa471b2e981,0x9e610d7a2d2366d908365e000,0x27708d2d020186dc0801c181,0x87d35245d01c7085f0e00,0x4b9dab5ab00,0x33f6ea09b93e0d5e87e4c865d2e8cfd8eca25fca1daeebc183,0xe80013d3e0451d2a684ad4342c9b8382,0x2ae41039d7ad32ebcf3dd4c2146eee256a024c28981,0x3cf3b5e4a7dea8356a164f3d06270e82,0x7cf0fd6343a1781dbfaf080dfa9cd91410983,0x13c45fa1bb17d50b901cb3746ce63781,0x98b08362d61502e63bad1787157100,0x2459d5964fb83b6785c7e4acbebfb2c38969a43180,0xea67c8174d67443c91ec1c78034400,0x5526b5a831e1dbd169c6f82,0x17eac9375129a1e4dcfbf09dfcd92d036a372181,0x1801d593a200,0x6bd45ea7bee1a621e469301c3653b1f00,0x1d604a51d7c78d6a695ac2fcd98f5934aeecdcd7eeffce0a9c4bfc3143cfcf03ca9f3c960da01183,0x16c91483a3ac9237e4c983,0x1a24834063b7a6d4b11477152814181a100,0x1798a613ac3338493485af3faeffdc525fd3b7fb544281,0x1468e25c40de1cb5ff55c8e1d9681,0x3aba8ae73b257d00,0x27ea24e2514c4300,0x5095d0a139f4c223b1e8a1d44d11800,0x1dd3c212887cf84c7d3dc981,0x1c9c28c5d0c95c04a5d0b4b51dbd2cfcf1def81,0x15e062eaacb69fb4181,0x681d4fbfa36981,0x230de78d9b302f5d88c62f722d6c3dac45aa301d245180,0x724d9c1172c37b4f111643fbfabb169b0755281,0x7e0e500,0x24bd50a8367e46a225e968981,0x5cfb0099a0766fd484812fc4575464bc34fd0efcb1400,0x49acb2ae5e127d04af707a46934f904281,0xd485afa43502cdc1e3b0593de0dd183f09ce628f3506671c7629900] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1296 : RangeOK 16 data16 487 data17 1296 1344 :=
  rows [0xd3d6efed94c6045ec0f352780eb69e049d34f80e0aec0850d555bea7487edaaef0d80,0x4776f4b56011c7873f03a55482f85f43140797edf3e2a27a0b98aba5fb900,0x8fa86485211170b57a4524f6468c529543450c45400cce500,0xea7f24eab2faefa23d42e2ec3275b78b31fb69f19437a087ce672d9016cd0b91b755b2701f95655281,0x25ceec5339f3e3131a0882a38d5c7eb1457feee1fb8ecbf80,0x60ae7affd990df4bfad4ca81,0x65f5ca538343ad3cf89b66637a5f048e1a935283,0xffb196a57d49aca7f70eef11318bb5b90fa1bd8ca481,0x223e224b2bd2f8bc4efa922541b6ffe9b969798e782439758292d000,0x72394416a5fa19ca5cdb6a43a50900c53438cba1b52a4a8f86bd3110b50a481,0xea78882b29e698e2d0ef9ea310ceb6628fe3a804a481,0x4455520e15de0588bedd84443aa482,0xb2bbd92ce54dc087535a3f38ea25af23c7604a47e5025e53847484d00ae05af8b2a28461bf78e3a2fe6c80f75c0dc2b96f1b75c92bb882eacdc11217669bc82930e82,0xcf261e3ed60dbcaecc2197083f0e51b18066981,0x1afdfa99d10a04631a2671f8f3067ab03d5980,0x7ea1b09f65393fe0b3097a77cc1dda0f964e552181,0xc9b9bf4e4ae5d00,0x54ead2bfd1f4b5ff1781,0x3ea1dc3a7775986f9fc9df012181,0x2dcfdbce6059fa778d0998212f1c63783cc04281,0x50d207541b8fae9167b00,0x3c4178d5fd1c02782,0x1ea1debb5a02b5e8181,0x6e7ae4d9ccb43b0bed9db6bc55200,0x416e6c9713b34604ca42181,0x141fc33c289c34c9609c981,0x14c0290c98039cbf0f3bef4ef985e9f3e00,0x4fe0b1e187ec86c3677158ecb6600,0x2a336c5abd449bf3ed669f9cb6e300,0x2d6ad9f45261a7a182,0xa001e5effbcd3adb781,0xb09ccb2dcbb905acdd1cb16f64c8e506ce44b00,0x6aeaade071fa173e1aa5b981,0x582e8a5fab640fd6c2e2d52f70d7bb2400,0x9caf849af1a594dc32cfd0b6a09df583399f77781,0x1f949475855f331cbd911b77546f234ea41084a6639c314c469480,0x3b9ea3f8a6ffa6346f26d5c807accfe136480,0x3b0d542f0b86a4b17fcb08c784342a06b532d062a00062d900,0x249b296e7662dd5805e7c0c00,0x40fbed4b0f7dd21436db33ce96081,0x17d834eecfccacb286ee3fc85,0x154389eef19366913a93e0230f1a2ea4b32bb882,0x1ed56d30181a4f55281,0x27c193f4604cee0b4dc262c63b46375b640984940195b4600,0x141599af2c1241600,0x80247c1a9611ccc0fad02181,0x9363bb0b26975f65babd005083eedc53fd712d99b9d536d06a483,0x161be6c3363318938f3599c9378a4f6fcdf478e8168a48681] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1344 : RangeOK 16 data16 487 data17 1344 1392 :=
  rows [0x877f0ff06aad376505ded5347a0da7b79f2f270cf1b8e981c364e5094cb1427e0144a00,0x381b7e5a2d0ab0ed9837b24dc687748681,0xde7a8412c6ac595a0d65d60c8f6af82bd028f234b1c38d33cef6de1c5c28501d82f8649809165bc650e09d0b712ca82,0x23e3a3806125044a77d8b889684a0823148779eaeb4679796388781,0xfe80f8bee94e81f25e1f0e82,0xa7d4161e5743ae187fff00b1b74b86a95f15eeb80,0xc29b276807e33d60e03453d5253f3dc15e1a2ffdc0102ea893ad9e00,0x48f24b1c638505c640a223024f1ede5b5253d038662f2b1b3250181,0x5a7eeee5f22ca93429282700,0x1cf5840cc659d242de0e4b548d2e05c981,0x7097deb6eab2c0b2579044163dfda7fccb3e001a78bade782573582e8eeacb8180fde8781,0x12e9076efc528fcefb336083b8781,0xd452571ac8fc5762ecc3aef1c243c48636156536052ab800,0x18d9498c3a6a6ccf8884acf77768ec059dbfbc883570d72b00,0x3fca0e707bb7d320181,0x37043f4ca485f7bccf1e34b49541f6de85677ad5a784,0x18ff619e88bd7ae036fbda52f66b0aa041e183638e928983,0x1d385d78f3edab8170ebbcc8d7238c7de32e88e4181,0x41d79eea2dcfb277ef736def57096ac1df01ed49968481113ac6caa46c42ceedefb4057095cfb46ac9a1f607649b00,0x11069fe90873cc2bc9cd3457ba447e8b4786cf4a19184281,0x4111db62f7043d3af1f97b5b9179d593b37d86b121da90dbe99b42dafabc93bf85a60171c69856781,0x4b4295a004b1cbb185f7e1ec17fc0bb4df2637b5a1b3abc1b02183,0x83117523b5fd5e3ed71167e5fe86e5cb74b6f5be12e958c42182,0x36ab47503e1aa24cd037d4d601e50e7f7c1954914e21f6f9225bac6081,0x181ffcf194731b660d93704b10e7ee3257a5098603cb2bdc7d2d966149c9009e237d0846081,0x3169d2bd5a1e0f335504c4825cf1f00c75fb293252405e0a32bcf1cc21844181,0x6218df267a690e0c8866082,0x9aa48cd26f33c3f8bf51bd3a523f9f5d5cc40b19f38c42182,0x1d63e525b32312ed0d28174d93691cfa93cfd1bbb2c6081,0xd3f76ddb36d7875c2410be628bc2394c92969c81b5f65044258dc8139e6424f00,0x22e1a3fd65a28447d2ece2e2af6d97fe9cd590910770f85b62b700fc181,0x37b4137e4f16c4a77acc5106a66b14038bc7cab39ce714c8b1b7bc57e7821cd4b5570c1f62a0858ee05b800,0x17dcf25454de3449067f0fba2be0e35d7ef7799cfd8729783a8694182,0xa87d724c7800e4e54b097332a9caff3a17b14879683,0x771bc44844cfb603f9f33e0e3b3f05140ff60bbfbe499dadc182,0x73834346e4c6f44d7edfe0f0c0943b80808d06e05b93a55b790e96d718afa58ca81,0x20a4cabdd3ef3f9baf31ed605eacac38c257f71ef0d716ce995b7819a368be61724744dc173e2a0d30ca81,0x116b1d52f4a20c091a4e86df205e518d62ee30f93749c62c8956e800,0x1c24b9f6703c944edd272ba4d2e3cb95815b9b33f7523631c83c39699e6181,0x68161e41a4c7a35b9bb4b120b97aa72181,0x2ae83cb37b78279521e954b306aa656782efc5731de91c60dcaca83,0x1f91930bcc053e46cc981,0x503c55873a4c5557367af2ecdbe183152d2c81,0x1f1946d2b1313152f3982ee3a90629b1e5670a8ead1b84a900cb00,0x163b72f153d30da7a2668a6663d4ece2003a86081,0x1e3f7fe9d65dde3faaacbb70755252197e15789bc550e81,0x25caaeb6f600586b217b448f5c181,0x7444c80de19a29beba1ca62ae2bb68b0686d9e2c1a0b383] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1392 : RangeOK 16 data16 487 data17 1392 1440 :=
  rows [0x59403a9c6726a7a0182,0x5f8c1e74350293c421fba2253e50f51b77d5c0133c8e3bd48844b34e8720182d76b00ba2ffc60e5db327f8636683182,0x2394e3acf1363bdc881,0x200b93ce0398cf5191c12d419b99b977dfde8d85,0x2e0f2b968fefe0293d482,0x4c479f0dbb785d82711a5a800,0xf841c3994799616b16376b27b70df9004653373807569784281,0x4f2da836654bf2745d3512bd9791806ab856251b59681,0x3d668007e747f84d35e3dc6f580fa7692199681,0x24dc101c3425c9c0b3578eb7043799064282,0xd4fc11728aaa1039a62322c19cba7eff2fff816fca9cf46789da6d594b827f25d7b7b8a00,0x365c6dd8b6c0b17328a2e6bae7947e3ce8869d5fc3a50bb524169d620f81,0x6f9c420c230e626496e911bee7c432ad9cf81,0x5d56bd5f5337700,0x29585c44ff0e7a811f847d76bbd5064282,0x54876629c37136a818e57106c4d577add38bfa67486afcd4c5cd8a734709482c8285c182,0xb453dc8602bc2194bb1a55945eddc3d50ccff3ccf0e71bc57d7ba4925277613b482,0xdc158a52e3b7017c5b8d9cb2b5cf6400475f94d66a00166fdf423ba4425da39c8952f81,0x8c349ca05b05a491ac8872a81035349e450a23cecae5933a1c5d5cc81,0x1ed919f4def140ae80e55923db04139a00,0x7b36617c3ef794cc16052bc6d06e6983,0x1ef4983a8a05fd2cd73cb11d95ca0b8882dcf43b8782,0x10788995e1e8781,0xc6b92767057115a8d300,0xf84030bd5ff309126928d994637644024adfdf46270e82,0xe70d346889e68ad86844fd043b5282,0x1eb115e1cb846a032181,0x3c4883bcc16397159ecb8781,0xdda834b4d0396fcf8781,0x7051349152b13ecf7a600,0x17f6f5f15c7fb7bb782,0x43b8b1f8d2efd981,0x3372298cfc22fd2dc900,0x43ddb325f84d014631609c629b0bc98602ac2935282,0xae7cda965a1dd0e12e00,0x4ee05c2ab04a14c48100,0xd65fe18b0ace741c2619164ef1468bc4d645b63010e81,0xfda76f86e385600,0xb1805fefe770836d7b00,0x2daa3585ae3d89d0df0d90e00,0x11856defb617724af22b75cec2e00,0x38c81bcc2fbcc9d4280bfc2c555572fa6981,0x21f15ae2ae88065e1bd83c301c466f3ab164183,0x13df825bb01f5e23fe968abdcf38341876f08dda288be24183,0xbaac91ffb996abbdad03cd9b50e81,0xca8017bc647c6495e6b92ae6f81,0x28e480901700,0x1c4d294ae6f989d1d146c8cc783] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1440 : RangeOK 16 data16 487 data17 1440 1488 :=
  rows [0x3ec38aab1418d93383b07612938874181,0x32cef5e33455d4826d6a781,0x8cd4cafb1ce781,0x1ce0341b51e73559a583b308333a782,0x6451e6b072971087827bee4c03131d6a068e5de9d1a569e8818459532677fe9c5ca4ec186,0x8b209cf819f76be18ff882ca810bd5aaa476781,0x11d91ab0cb2d81f7f6534a083c0335c38f8f79c57b627a19ac80,0x1b6b647ddb36fa7dafbb83bfccbe14eaa3131fd9e4282,0xdae36261d93f340c64202b2091c182,0x71517622db17d4c2a5dcc1553764d8f82,0x7e7cb42ed531cccb1b6198a6e2704fb69895a7400,0x10616c0ed21a9b7559f16e7077482,0x9cad04087b60a5f5e6780182,0x29d5d02a10a0181,0x3cd47f0675368211ee9ff406994b0222d367ef41eb27fcc3a2216c64bcbdc25c02e14e2328de21e480a6cdd5bbb93b8a97e7fe6f85,0x46370f8a3be9a5fbf19c0870e82,0x1fc81efa904e69c8c5a1a1a15a286d3c70f82,0x393e680485a8753c2181,0x1e803bb0a7ad5c50dfd13b981,0x9951fac5b78205b2352e6ccc171d856af4968f0e2181,0x312f2f01cbf2bbdd98f53fdefb84e12489c38521e2181,0xb24093514ccd593b5e7aa27e45e782,0x19eaeb7a53afe0bb2920d35a646c7cb6956db4b1e432562dc519f0e82,0x61bab6b3fd77a32abf9d1fda9f5e62c76b3ceb574cd3dfdd986a6ee0a07f5aa8dc870e83,0x19a7b300b1eac2ac6b40c47868d8d9b1f718eb7557a12e4d5b1d1d1a7b3788902770e87,0x2ddf8ba68983feb0547ba30e85,0x11a0e6f85190fd891790e81,0x29c79b64c5b8b9755db700,0x19ea8ec14e8d673a7aec74015ccb2ced3660b90cf272a0e781,0x2b7642c9f2a394fc47f240b827b5b264b0dc1bf8fae781,0x29cc315719f50634a19aa16b930b0cad9da7649b8b8f700,0x83fabb29f7739554ca0635b6982,0x3e23b64853bec296a53867d7d8c182,0x9ccd1cf085000725bc1c6e91c918e42dc442783,0x3af7fa6051c0d209f2f6a1c5e3a62bf5aa7c3e4762442183d31ca1dfe2ba145a7e0355972424f0149619f0e83,0x3d40b42ba99c1cf4f63febe39b433afebd9086335e3443b5282,0x15ba8d1c8dbac379a8c1e129e0fad0343f53c5aa4c8e5c5e58dc164d745c8482205a4b21fce52d8e3b23e58d9db1d4738baaddbad9187fe9c834524a0dee34c984,0x5d1682f70d695173909ec53217c0bb80181,0xf588d610618f6615d7644f445221b3282182,0x29c7e31d4ebd78f7446f1895eca138d07ebcb7aa72ca930e86,0x153d95e6e3c25f27249ec254f685863e7c37dc973ade61a52d785944c26ad9f7483,0xd4aa48a851074342ac7598c8ab2e244ef628d410387,0x875c0f5658377615a34c6e5e9c9d63361832c82,0x1565a11eb6902c00d8721677a0538861ab232de7ef78ee0185a383,0x35a4d431db36d1b27a037dc183,0xde84566531c8181,0x7caf32d2db0b111859763926d0f5282,0xf46057174bc61b6b8f9ccff4eebc1e3de3bf33b622b8c8161b00b3877285] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1488 : RangeOK 16 data16 487 data17 1488 1536 :=
  rows [0x22917c0cb240f462cd1244efed841515eec1399ff8a414f35db3ecdb02f0c185,0x11dab00,0x2af9051b6963f921fbbdf420c1084382,0x28d5e1deb63de1b6b4181,0x619f6e7cc000,0x6069319be27487122bbe25f0131845a0387660d075283,0x10d28a4b9fb2253fb082a494d4ca1ad6c2d943aa482,0xa9e0a5be6f1b95b4181,0x1f2199f5fdf382ff1ccc7df877776c04152d77698936f4454c19db8b4181,0x7b45f30bc756748a0381,0x2c0fd751c97bc544c799dd6260b2101073fb08c561e1ef9cbe90ef60b4f6967449abad62f5e8b547731514366cee1700,0x3a0600ed7aa98c9639478c32c61b1e539f1f281a8b78c26b8134182,0x11f1a4f8b0e93c3db3be4041d4382,0x1fc3619b080d96e488c5d7bcd9e9c0cca9ea7563766c2fd68e4300,0x2cabbca3615b026548f542012480f5282,0x260208d6fc670e6bda7cb46b7df1c74ea622a3fc88ed2b41dc35283,0xae1c095f28ad5c4dbfba8ee34996b9f14544b00,0x556027a3f7c10aafa3f26bc1e33b313747bcae715d9a287721994de8edaf1c709c0311aa919ebbd6b9b15af24ab366112b8372e00,0x77baeebfa96fd83d9a0398ba560c4a35a29214f9978a76a0da3215fac800,0xa75ef834de8b0e4e682871c858a3929c49ca5a1206ab80b70c7c456506e00b04d4eea08ad3250f98168782267af5219fd0ea939683,0x2339b20df92c6ea4334e79512f718f1dd7081,0xc22e900439fbe2eb70716001f09854b7082,0xf0fd35ec495281,0xbe2b83da81f29dceddaab85657081,0x3caf76ea2daed5aa73ae311d6b160566ff3bf28f4381,0x757cd4bff15900837f81a9bf03f910b5282,0x4e04e7fe1703217597d712181,0x1b28630d006e8c3719ebfad3d858781,0x85bd1bec3c87c1ac46b0bf1c669d6b9997081,0x8f091f223c73aea6c5f12181,0x17501efad688b3617e26ff945c376b1455281,0x24c8289c16325b8f756d5a2ca481,0x610abdbf622ded6d7b8437b94382,0x12d1e6afdc5e39d0e55e795858ef2f8f70e5c352b2a6084,0x1c5812be6f1ca30ad560118d4ca4832b52fa30edc26086,0x49f3a29da5f5891318a97fbde5e5cef5f21132b5282,0x50382bb2248c04d02ee1c10f54b7082,0xf5cc926ab68df18cdad2470c058dfae97342e01016de545ff4c6081,0xad838d96bdc422c23a08d4ebbb415ad914382,0xa5633101b1bee9168bee51176ec0990377fd16b453815281,0x1d4cc7c166311cee801013fefac828c3c95a8449394bdb4f36b3cf6f2cd734a0ca81,0x34a3b31b6000e5c14d1ea8249426ef6147d6d51bb7ddb01ba0c900f5283,0x149189d71bb16c6141e4b4006b1bc294c10b7082,0x18dda4972052f66149b443ab90aac711d7919f01061e2c20d3b81f6d16734086cdc00,0x87af301932be8ad99b28196bf39c7785dc6081,0x29c3f863c9f725c8f9b44abc4bedecec8ab5898c19182a636a7b77374e80,0x5cbc433bc3dbb0ff5316e7ec4281,0x5f45fb2d904e9c8e3ccb84eb2c6af22db8fa97e615a488f6183] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1536 : RangeOK 16 data16 487 data17 1536 1584 :=
  rows [0x311e2f015a75bbd7780f58dca0f9c65aec4281,0x3d4e0895c29dc7818e168867c794a300e8a41dcf25810d9bd6407756b1d0eb2a4283,0x3b77996d15dcc08fe4e91ea50096e615c599bcd2341830e82,0x2142f3119a377137e2d1fa32432afc81702c4d32441830e82,0x18a3bea3523f5c563c4ab9376ddd2ce4498def950be16eef85,0x7aecbe817f3248f8c69c00148424017bd04245974651499d57dd8131d6b85,0x38a62df647585b50b027cd75b066be4e34af0cfe5e1d5ab47defe03a4eca4d4a8683,0xf05270a9d606410d00b00,0x3ea1db4bd7f1eaceb26b413d9c004c64d5decec9af29849343e79ab7e57b181,0xfc0c3f19216d4d7d391ac100e24c77561ab182,0x29a67a53efd49c4c3e6f1968b1ab65d84b1443838fd5ea6613c53c8ca98352ff37085,0x5f172860af47536356671c18e50ad529837083,0x3569fc45c5a70cb502663e1ea59181d18b75fee5c260d4aca84,0x38a788071775e4fd8ba2bdc462adfd70d4aca83,0x1877402488fd2b69f65847f30eba286e82a490b74d4b2c8a,0x205854b9d94b3be1162174d4b0eba286a924287,0x34e3a984de1f7e5d4daf7cd36830eba3d8cb37486,0x704ee213ba7a38387f174a93d8c3ae885,0x49ebc0926fc0ebd88c93441f85,0x43a126a9c24009345fcfdd4299f9847ca0e979bc5e0c82438b,0x11fb8ad78dff0dbf9c3ae884,0x9781100d60aa020de3d3e04c5806639c3ae884,0x4261201883299bddbc7c43187e576fa4b7984,0x232c16d2cb56f615ff57cf31eed55f8f5cbf174c3ae883,0x638e1ba7729a91a12247b5e71466043ae8dd2a484,0x67a17e42a4ce9d6a3dcf805ee86c3ae884,0x6269e2376a61fae2eab4f96b91a577e6a485,0x28c7cdd849c6a9cdd277d61e3405ee8685,0x210b21e03dbf9b6ba781f8fa8444c3c6501985,0x78443fea364a104629c2f8e6cf5d352ff286ba30e86,0xc9dc4908a086ba30e83,0x55cf4c1df4ec98260642ebc757c1d13c932c95231ae7c9b80967d8147f310e90b7483,0x61d73c137e6562eef52f1e6ce93244d74e830e83,0x94ae84ea96628cce38701d4b7484,0x1e4988a2e50e81,0x8b68111c634fd132b1e7925ccd406751136830e82,0x2b0a426e72c3d2c078ce42ed7081,0x1882538f66f97c09bfa945b03607fad74c3ba083,0xf84fef897987942558efd9610b74e830e84,0x3c5fa1b063c1f3f0649e6767443ae882,0x2c79c2942f375ab9d9c08567ba30e85,0xd25ba67a9cea88ff5b1d657902a93bfae10ed4aa483,0x2393559a54daad1e4f82d6a1801e5d909a887d4346a9cfe0fcd0f643b7482,0x4f480111be8d7fc7ece0e176fbceb206296f264a001ac0f943b7482,0x1d332a612400,0x8696ccf1c08a0655b80c28f4a72a626b1c821cb374e830e85,0xe993b5642f510a3b950f643991038a47ec97537c12166d52e63621e830e83,0x9f076f6959170ef5573451b97fef762b9d6052741f261f76beb39c43b2c82] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1584 : RangeOK 16 data16 487 data17 1584 1632 :=
  rows [0xe51801be23debb1b6ca5d3fca93a0ba30e86,0x7b51c5e02648bb5f9eaec126a6f611380c87bdb48bf4ea3087663ae5c910ecb2a483,0x3f68ff4d45093a57a20f0b43ce6afa15370c03de0d4985,0x72109ebbccb22b413c2d25405f9766010385,0x4de1c700bb334ef2067859f0e82,0x758ba7267266be397eb40b1972d87f74d84,0x9cf78d9dc4281,0x3a177a975532c6cf0d10e81,0x1fd266d3c67153dfefb757317081,0x111921bff7df2807c82b4d084382,0x1d8c7cdf259f91054cab0430e9d9e50181,0x110f6f39a033d6e09d8aa76dafa8984bdcf5f2181,0x7b29f4c0a6c50a8775912aa9e50bdf18e0360b5b100,0x1ac39e82509678279cf8127b00309bb4ca2f66368010182,0xc4607f13276fe342c17e2b76b33dcbb5483895b83,0x7ade4ae74d92f370688a499249b4eb724ea79183,0x8a279cadc3dfa0fc034660ed76dc4b82,0xb4dfc79184b8e86827c6c164a71e48af005bb62fac0183,0x6f765358a6c4ce98a902b8bf6951cb62fca4b85,0x4fce2c4f2bfc79d5281,0x51b53b0e049d249df821e3bfe15cf98ca2d00,0x55ee4cf4544997957a08b937b07c85573ffdb392384,0x1ea0c7cf4a1452cd80dae2c50e81,0x33945591ad9f1f6db27afc4343b5282,0x2e3a4504b464699e58c27202e3481a87401dbf2c83,0x38857f0abbb2d1e40efc80bdbcaa9a07a810a8682,0x53e99fdb1e7a493da80d2907d85b548b6c59400ecbab237332b529837084,0x33dbad2564e88bd4a8d7b59e150f4383,0xc81c1eb9f65d460bad43a1b5285,0x18021e3ef735485208c39138a3865397dd452021b5282,0x5b04a680f72b7b56f87e7653b10e1b29baeb6a0efb0ced95e9e8acd2f84,0x3e7c0423341a2303c715ccadbbb78e571ddc7f9db84,0x70e79d34a55c46a18fd6bd7c810a90ff9c039421aa4d4bf884,0xb7c7650d9656a1c30d5fbfc5650f5282,0x2c62e54bc2a8f80e000bdc0b54cd7fd3a4d4384,0xcb7d04640e35c47e9c677a182,0xe7dc14458fe740be4e5114e654e7d709835283,0x39a0ec8213db67f54c75a953242bb3e84d94d42298dbf984,0x62d5c0d99d62bfc67442d2880796482183,0xd9572af84d6c0778a32978024e2889147d64f9185,0x1fdf60075387b9c56e6db40157469a28f0ee6917941d4388,0x1ab22c2a83e18a6a28a8643e570cd699ba021e1befdbf87,0x15a536f67628d2b849129530a3c3ce0d9adc158152449db2186,0x8d442db6a1372b19fdcfcdefdc281c16534095476faa1d4b2c84,0x89d7606d3f1b55c4b124ecbb8447041a9d47dc11ce38a4d4b7083,0x497686ecfdffe807e421b0ecb352dc3c086,0x2c07515619687ca760d0736602f630989d0ea1b5283,0x34097884e9a54b2cb2b96dc30ea1a6088] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1632 : RangeOK 16 data16 487 data17 1632 1680 :=
  rows [0xa04ec31c4a32e88cad4b2c83,0x12c42d1f99ab493d2aa77821d4b2c83,0x10221f1c27364fa463cb553ef79a1cb35283,0x2d9183e25554b2c82,0x1186994bf11141d4b2c83,0x2d9181cdcc8821d4b2c83,0x1c2bf26af015ddb5db84235e2467cb35284,0xb119fcd1ec84e537184431f8ef76da85f02184,0x3f478aed466d562591bb6c602184,0x5097ed341db4ce5b1d21eb26354ca3e24d50b16a6f9d139029c6ebce3985,0x78cf578e94bcb205eec54f99108660d4b2c85,0x2d9181d366e821d4b2c83,0x10e8494b3633149e6ee1dc396cb35285,0x660a5882b48445de86cf328ab08d3a0db297105b021d4b2c85,0x530142fdf79842388fcb35283,0x1e7b06a938bccfdacd58f6c32cfded5cfa09de06435fba71baf0612b785,0x8f6cae9c78761ccd463cd55708e4d52cb30ee5a8685,0xce4ddfc57f53bc9f4694221596d4b2c83,0xdf9a3414ef0af803e14f21ec830dd52cb28683,0x51beb6924374425f192796f621b0ed4b2c84,0x373aafaa7569f62f69b50ea1a60d4b2c85,0x5e0b13635c2644232b2cd4b9684,0x59a571ea08c07f6977e6e52f18286f6acad4b2c86,0x37767c6caf5095676b5d296fdf112670a95a9718edd85,0xc973920dd638c21bdb07ea86e5b70c3bc2a9352cb2ca8a,0x3424f7213c860bdf9ea901775445497a444446c387,0x34f9208106635316492d96dc30eb2b52cb3c287,0x8a652fe53db54f505bee905a1044754b2ca1b0edc39686,0x9ac25378f01fd8fb00ecd4eda3d8a9210f53b74d187,0x15a173ec7d75efeaa285270acad4b2c84,0x334cb04a8b70b52cb2cae5b7086,0x5bcb1a605b99e0a50b12ff90996dc2a4cb35285,0xb73d05fde8aa51137ecd4a14996f0acad4b2c85,0x1daa3a4608ef21fa284232b52cb286e5b7086,0x15f33a273e921a60e5b7084,0x778c4daca92627b8af695c396cb260a1b5286,0xa338192419b8bbaa57b165b70f0bfca92cad4b2c88,0x1a9e785223a32fc34d209faa4962a0e392185,0x1c087b32508bff1081972ef2abf8354b70ba26084,0x18d739eac54e504757d87d575be68437d952cb396c3a6085,0x61bab8a2cd3215e8bf05d179c7a0879683,0x4485301d0c3db0c7beccd496b89afa021e5aca83,0xe068c41b6dc50a25a5b8f843a8682,0x1e48e7691a14f0167b5e9a7a6ed7abb6a790fea8cdfe28e3a1639189,0xbe3964c4727235dc401fc13a1aeb8808d96b3cea359c2ec2f87ee80ce9237dad5cd4c4991d45789,0x477c37b2add59682ce5339c48758db4aaa05f249056f711a27c5982f89,0x19ebffa3bf444d49ec27517b7c0f7d010388,0x24bb381a04fcbc78caed352cb26085] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r16x1680 : RangeOK 16 data16 487 data17 1680 1716 :=
  rows [0x97eac7d520954fcf359f721a25e8d46c387,0x53b13d79641b4d4b2c83,0xb88868b88bd7e8152f3287b9070ee5b7086,0x3198993b1a2ca2610ee5b7083,0x1418c4b25056f7686d91b12386,0x3aabd9dff4883e429d586d35290b0ee5b7086,0x157cd9b27a769ebdf979bd91ab4913eaf9ea09f3073dcc3a6fd276b88,0xefbc00,0xb0baae75d57333a87802785,0x1dab9c86ba30edc39685,0x9b77237edd10be695feb11382810386,0xee4fce188861051f96c3ae884,0x25f5e4e83f12cba30ed4b70e5bb487,0x728200610f570f14e0e73d23604b84,0x14ff28da3a0842b47f8611033b04786,0x1c384851ac8a4ed352cb2caa1a6087,0xe4d7ae44b32b2cd4bb484,0x39e839985114d805d97a6f56f6d4f412386,0x13dbf9f349a48021b2bb4d4b2c85,0x1812a95cd27e36c77202d96b2bb4d4b2c85,0x1b5c1d90df136021b2bb4d4b2c85,0xeccedce18b32b2cd4bb484,0x385518990e32bb4d4b2c84,0xcb2ff7bb145b6f0b805e4b2a4ed352dc39686,0xaa94b7760e9b233db39ac84908cc2c905bf84d1d30e3f388,0xb43ae413da4ae4ecc3650f7989e2a1a60e5b70c3aa4ed352cb2ca8b,0x347d868a53ba950388a77defd13a94b3034a6191e7409f8b,0x974e741880bfb96dc30eba286a9242cb3daed3528b,0x8ddeaefadb53cb5ab44822fe5b70c3ae890aa4cb352f6bb48a,0x1a070caab9eccaf6bb4d4b2c85,0x108e0f8ed8efb308e10acacb3daed35286,0xe91ad10aa4b2bfcf6bb4d4b2c88,0xb6001ce7522292caf6bb4d4b2c86,0x175ac831bd88a4ed352cb2ca85,0x644996daec054b2c82,0xe15d9b8a800661206fa66cb4dcac4fef63187fcfe41e815c0d04c7fb8bb206a2d00038e] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r17x0 : RangeOK 17 data17 3 data18 0 48 :=
  rows [0x681e5dde4dcc6a760a1dc6de4ef45233a700,0x5d034a949d80b27471cbb3294aa43200a00,0x347c7ff61800,0x2cf554b9c522cae531c5f41055f97fc684bb905c70300,0x1d9c30207e84b387aa40685c755cd4e0a77d2915eba324e9fd95b81,0x94112d94ad5e775182,0x4cf8e43b2500,0xa3237f8f27be513a64272b82f6f43d0b00,0x2324e74c4e6120d9a9080cd8a3b539da3b2b7c8366100,0xe937dbd73f17c1232c23e8be22d47d219267c79491536b00,0x2ee666f0579f72b5ccb72a533fbf4ceb5f3100,0x2921524c78b4feb872a00,0x156aa7f88b70c3662a7d17aeb00,0xafe9862ed4a40cf896307102485f00,0x8f71e697856b3b81,0xfa01e370b31f476c29d718b37b184ba5930f44fb0d4d0209f82,0xf0527712c6e48ab65f92a13fc13d055dc03ca6d02ea781,0x9152f74b07d6d74dda5fee4800,0x3864ca8a250e935cad84a2600,0x289a5db1f984a475bf100b81,0x12febeb06f0683ad6123fe4c34b5a00,0x23aa50cca0079317b72cfdb800,0xb91a105236248c7a5808e913195b30350900,0x462c4f320af37fea15335297cf30f346d50e6e2ba55800,0x1cf1b00,0xcbc07738c2ad2d459729853581,0x218780471d90d8e5b8a8496bae981,0x2f8ddae80ede08c41d1517a5d1eb03f71e66b7ae708342b5c99eb1e3d84,0x180ddc1341ecb7141bacf5543b42e00,0x290000,0xe21f9e274b65c6732d99eddea981,0x261fc53f4f0b5e010e6d9381,0x8ee67e020675435310244138ca4bc7928141300,0x135170f3201016414c8068e1cfb82,0x8ab1719d782e6ed0bbb2456583381,0x754f8eebc8fd640380f31ffe9ed93493500,0xd2651715f2f68b5abc983,0x23e7a727200,0x36f8e78aa6bde581,0x17444fee169c181,0x98374a2cf98ce00e80a94a6edaec183,0x177286cb402c7916b181,0x10a2d2e59ce41053ad453482,0xa8e6bbb7cce35fca70a4ebcf371542b82,0x2677c3752a0d3aeb4eb0c10bb68b83,0x69f0ed45b63c43e7a3a309545f82,0x10e8f4efb29fe05e9ff81,0xadf752253e582cd3bc8fc384] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r17x48 : RangeOK 17 data17 3 data18 48 96 :=
  rows [0x1e404185ce57cc22b365b16d3954385,0x224f3ae111754c7276c00,0xd9491b71030e2f8eaf00,0x68669bda3c003d00,0x5c81b291c021a40f0ad7f81b49b500,0x2ed19f94aedfffcc34aff2700,0xa771327ccc732b3b87c76d9779df684200,0x1489f0c5832abfae036a1073062d00,0x245223915642ee074069db512083e8b2db8837e00,0x195ff65adadaeac8df1c992794400,0xf7c402b908d421740cdd28a311b11512c0d3a0200,0xfe9df4e31d17b28e3a65a3c56fd81,0x835d62d8bac5673f760b3b2d2d560771ec25d44d82,0x55206b625ae457e56000,0x675961751df92643ea4b8f08a00,0x5d7056691cd7a898d8373cc9d2eee00,0x45e61c3e6ff235824f43d8a13b5e00,0x12f5bfbfe4fabc7d09e9621af00a4dce876e51c5da2e388,0xf2ff1f8c370e8dc9b82,0x27c47d5157fad181,0x2bf3b80bd3c61934cad16dd0eb2c5ccdda836a00,0x24dc8344b58cfee431ab6e8dafb63c7c3bf3900,0x34cc9ab3b790359d5cc2570586fa800,0x65204ba974274e19e1500,0x676687a8a2666b2ce1796c37fbeec90800,0x194a5c127d8218bf30fa6f7d70ed2fc708f2ecc09e4891c8a00,0x31471d7dbcac8c59ee43b1949a52000,0x35443370b13ac2368d634765e027fc1500,0x6486f3b892bfdfe33ba38092d404bedf8c00,0xa5a904ce47f205bae7300323bab500,0x47a6575f64a7b8d0e50419c0a3fb500e6300,0x34cdd59df1ed50d57d9ae86805d9800,0x196b0c1ff884759358a46d5c1d000,0x7379b272a952700,0x1962d67e2ec7344f5693c226b4581,0x141432a57ecbd663cfad08fca77e100,0xf8a9ab5b2bbcd96625ae59e97f9500,0x1467f1da4a705b4b3986a0900,0x219d50df8aeaf95d9374274e0b54897509953e980bf66925b15f700,0x29d46c8f9593994344e2f016495bedf32320e7000,0x14f6f2d5eab76dbaa6443d3eaf35e69f81221e6ea00,0x63db4c4275a27a3dc4dfdbab494151bcde5192907c2732a3071e1fb4b16d00,0x6ef167d01ac001cbfc868d000,0x69aeb4b000f23ab4b652a32dd88800,0x1ca6e7c7360d0582e7c3cea10f0139c381,0x2dab34ec28cbd2247ec5d94200,0x3b127bc0c3d4d266156c8e180b82,0x82ec3e4a5ebfd47b51026b6300] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r17x96 : RangeOK 17 data17 3 data18 96 144 :=
  rows [0x1bc78664b9913900,0x5fc086939b6dc0c0511ac06c00,0x532ab94a74b87a70f3bbc289de0b00,0x636eb09bae9f88d777e1f56612fec6228da71cce5b200,0x9074e3a115444b5f5b7ec5c1c8c08054db3c2800,0x1ecb5870722b59e21ce1a2d00,0x13f91ae27ce9b4a5c8d3cfdb7c722d587f9ec0ccacbf8ab81,0x151aca904d96ea07768602e9ec56c791c388afe6f381,0x278dc11b89cef43731b93ec567eff6cf81,0xbdbea182695b08af0c5b395e4aa3acc300,0x26aad0c6f5d4d5971a5910994568572d3b94ae92507be8c00,0x3211f4622a9e6a2df2051f9f8b81,0x1fa84a2fff0b1f3be55a427aab03502d00,0xa88a882dea3d9f62102750200,0x32b123e506a1bcb5b8a902296a1b200,0x12355919d7ae8209ed24c4a1b21dc456100,0x5cb38d20e0784ddb1fc0a85d10300,0x2f2b806e8a8bdd78ee79d980fe594621f81,0x141b04103816d80afc818dc5e56a16dc824ffea9b83,0xb64ab3f7e4192eea4e08146fd6781,0x145b3c0b3de76ee72f608b6bd582deb81,0x1f19135131172c85d03ea1bed4781,0xcf0200,0x867e6eba9ea5e54900fb0131f1ce00,0x5044db10db952f366470888aeb0b00,0x17c7a78dd701f3ecb3c41afc16dd00,0x30e3c601521b2a484ee82ba5561f4e5d81,0xecb9fe87e179f629f733c381,0x20f8e83d693c76a615baa1925e581,0x1bda6a821e5472da91c4bba7c1cdd2dc834a5588404e00,0x36ab301405b890e262bca9541c15e11b2e88fd5db82,0xa66e048a30eaa70caf9f8200,0x51bb21752befb3886ae31b859c0629a7f8bdf89945f00,0x2053411c1b9bea74ba4140691d98c6177007581,0x2a26f2bde7d0c830eeca60e2b00,0x22d023fca578d4da9c7f17a60587c28a10219f22a3a00,0xfe9a33611cc9603df4c1d26f67df09dc911a5c85acb0645081d7f67300,0x2268b71e2b696f9b653c4a90328d521364217d5f3800,0xd01b966af880c4fefb8879733f0808c400,0x1649980b486604f6b1b9f412466fef4af1c87ceeb2581,0x10e92c21aabe43b0c8ff28bf94d8be85d862cb24747400,0x224a4315a4d2536e69d52dff7f9ba57353c234d1a243e6c18927da0181,0x6377c0b689e86e863d086d0c00,0x235131053971915739ab0c4fc3c39a4d35b91fc4b54b16d629a00,0x1f7d43ba2b267b78316e166a253da00,0x4b17b12c88783d7029a00,0x1492533cd27181,0x1b6c01fb3cf4331b2781] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r17x144 : RangeOK 17 data17 3 data18 144 192 :=
  rows [0xf3115dfdb682c3cb94c559fdef674e8500,0x1008d9e2ae4e08a97b559a599e59c00,0xdc43408023efa9c245da4168aee8781,0x789c94836760015332298ebeb55981,0x146157d3a351f9bb15ffce6aeada4e575181,0xfbd14c1a5aaff40aa80925145400,0xb0779ab1ecdfb419aab4be900,0xc7374d2f74da4d7006719cb6115855666400,0x24472b8ed1d5459bca2204d81,0x9ac389fed08a650ceede386c4bc97782,0x1243a136a29f744511b4ded381,0x4b64566a6800,0xf5a32c6d276230900,0x239f5f728d150906048fc5b62c13a300,0x48606fb048c9b7dc1d400,0x1bfaf02d78ec61a52c0fdfeaa20d7f181,0x197a988977b2bc1eb87b7ad172c8e00,0x3d5357653e7c7c1676bbd2309d3198f81,0x150944e6de16565f89b24ca86f2000,0x7b43f38cf8985b81,0x2718c23c3a1ab44052903bbd9582,0x429c94059b9e00e78216db2c8181,0x23927cbec3f365e1b44c82617ea3000,0xed9a62001db56a150a9abe0c00,0xec7149884ed2ac0decf8d5ca8cee788ae2482,0x33f737d1aeb4fc03cd318adc00,0xad1f468223a6d304e74cd91200,0x49d23a7c3538478c0d3b29100,0xbbe062d96c56c4278840251fd5c100,0x322d84b65fc4c4a9c07ae6145f0075f7000,0x13e921cbd102d00,0x2850247e25c0bb8e98eb94c0fdf93c00,0x2aa4137f75c089819793ad58889c00,0x4ed26be50d9e5c1460900,0x922928fc8ae3ab21a1c085c00,0x187b8c7ecc1bb3fcda5edc097a3ece00,0x40a851d40609f60beb5d2a7c00,0x2c6f7c47f014b9e3a96c0da700,0x449a6f43ce057e4cb1ee3c417fd100,0x12835af21f6d0ca5e30a29e6e95468981,0x2b33061d754209f05c74c2a93c9ef9a779917502c00,0x337bc82817046268896951f63a217e32a49d539e0e181,0x3a440580200,0x39ae8e49002a9677a8c8badfd88bb80e7b5560c66f00,0xbce4ff03480fcf919f6a66bbeb468766b6b9a41bb7315ec08ee00,0x1ca7d7fb681c800,0x19457fe72900,0x74f91e1fdd27bfb7d94f05e500] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r17x192 : RangeOK 17 data17 3 data18 192 240 :=
  rows [0x1a1feb911463e25d90fe2441caadc00,0x342a46b5479189ef2e85d27b712e85fc4345cb2c00,0x1844108f512abc0cc1b855b513f88cfdee000,0x5e07687211e75666c97a1d22328fe067d9409040ad34a8c0aa900,0x2c5be627502abc7f920d3601a67200,0x7074fb0e070c03684600,0x4ff08d5a5661b3be06f72039ef24048d51961057bf00,0x3215c94e3f0fbd8908d8ad698bdcac381,0x174f79ea0865d18006de7578adceecaa37b8f300,0x2612da69aa40f7cfcfdfd78c7a879c462d621c697e05526b2048500,0xd3e5600b77154b7a374db81,0x1727deb0033eda7ebbc29e310581,0x2db47a9101c09054893276a9d39689b322d9559a532119300,0x4263cf325f641df11ce499d00,0x9284fe228c8aef3b12ccc877000aa8c5d00,0xa7b4631b6fb0c78b6640a3dde8600,0x4b2888a4bc26c4c9a78974967ca1d719700,0x1da2f264d03cdcd227299aec78b8699e00,0x76120cbda7a959e0c6572fc716e94331700,0x9e15525f897ae698e83f4815df600,0xa9a0ef3fa062e8691517b1dde63e05d3a00,0x3d31783252289d7cc83341f933ef97b4dba8c00,0x37a44387e49090f181,0x436e0546ce0d9b7cc000,0x3fec3698f8ea98cf09dcc795c59044f540cccfb89273cfe00c67cdc42a9df46b2ef42d00,0xaf88ba35d55ac3952157e1509d38d0da6a7bc427381,0xf419ed1d218ba72478b6ec5f5cb001f076ca1c2f82c1c8481d82d4a83adc00,0x15ee163adaf216fbe927332783c34e381,0x7dbd22548382bda4f5059b85ca4c91c049efab737cb2b00,0x2d252aecefd48a70673501ac44540d4814e97b5a328d781,0x210c8610f2010122ec9c54ab1ff4fb89200,0x57d3fd6febfa2a37459df9ba6581,0x540b050750cb2af531e157988781,0xcc8e159451b43a1ab83e8641507db9bd8af225d11766f4e600,0x1383ff2bdc2844f82d9c53dc65d83,0x18ae703e0c00,0x22212acc3c1134785edae6fa52e12d981,0xca17c0f74c7f548781,0x51ec6037628ad21ecec79a24764a75d510d2aaab42e0ffe97c000,0x26a9055bc15bc17f981,0x94bdc6932ef2400,0xecc7190d331cf7352f6b81,0x1dda04adee8a038a149019b81,0x71a72a7552f6797da14269263fda2500,0x3b6db6ab30bc67cedb5d8600,0xd3ca0635253e34bb35ca38d4321810c7c6f0c075d8b1274ba05f81,0x128ec019efd0eee79f3aff3e7419f2cf74ea49a00,0xa882eb1254f9ee33f15d59cfd12f656672e14412b479c8e7a6c400] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r17x240 : RangeOK 17 data17 3 data18 240 288 :=
  rows [0x271d7584d347ba3aa0e8834a92070c200,0xb10780e32638f56f346a64a6d600,0x480c948dd23b81b23c7d381cf53f31bc25e775f4d81,0x39c585069fb6c372b3af6d50cb8d11ba00,0x53d262f164dc746c4100,0x1045c7f8765e4621edd1546084b234c9efee4e5c100,0xd98e2a43117f5bc487ba1bc6e65513e746cf87d92425800,0x1537eeebf916d23bce12939e93c07e985659a5f8145600,0x95bf130448a6ead9df880977031b787ffbb97514857a77000,0x6b8dc3c76f3d9d1b47f24e7e8a6719decaeb4ca59b10100,0xcc421725e2a3d02263f125510918fd81,0x1c22fe8319427e192238c00cc1af6bc0181,0x1414bbb76113e4e3e441538b9439a4036812059d00,0x3fda40de1d68823bdf086fcea718c9c410400,0x64b2613f07f89128cc6909f1eb82,0x3555dd76be80922c289c6850df63dc6300,0x3c67db4223a02a8f65f14e59c96aecdb300,0x2b408008ebfd255b2b41756d1dcbf983,0x5b393f0c52313b494c5aede30f6c7c00,0x1104d0dfeb34d945c0f84f02198d00,0x43d1877fc16eba3d08743cabf0c00,0x1238071007419465c85271085da7655cde4cf00,0x18b2540b2d4a53fe64a5aeadb2f82cabdee6495dd67981,0x80f2027d20c5e6dc0ac1a565d0181,0x6c75d80c103d81,0xa5aa758da09813200,0x650b2e712af2612e540a5f81,0x1f0e4627c06500,0x4171606a426d2c81a3d7ba43197cb82f433818f2da938ec900,0x1366b3c7b800,0xd33fad248102c224d9c71a921e9933f81,0x5c357c33356478fafdb78316f82,0x195978fcbc453101e82f064ba580783,0xad8b5d7bf21b26283baaa502c718bc9c00,0x10a0172b0bc1c15b793adef54bbdb2a9537e189140c00,0x1e7e0c57e2d7b2515c72a8f9d452a35c895fe7187253555900,0xdf9148286f4f413e51df314c77e1844381,0x3c22fb28521c55792704f43998de8cbf287381,0x318408bc77e05b14ca37a9a61d2fb542700,0x5d759f93cff4911d1e958c00c4a2059dac454b5c94800,0x6cf2318066552073f3dac100,0xfb94260f12fac99f0db0894100,0x109587ac9283b1fc2c119640fe74035e3800,0xdd5aa2155a2bb69895613de6dc100,0x468dc7f309452e409a0203e832443461ff09a00,0x1c5d6d80bb7b3c7cf1bfe9a00,0x1e769bbea08b6121671e966fe8181,0x2b808ba1d4c4e718894c86889fe844c67a14381] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r17x288 : RangeOK 17 data17 3 data18 288 336 :=
  rows [0x832e3c830963b19f35900b7400,0xcbf7c94f433f6153a0c1f6eb2361edd4ea7c5cb07fb00,0xb6e653f473b0381,0xde4ab1ca2e85c42fdec29d81,0xdc0fde06ce2435053b708581,0xf30ea8df4f9b3eae7d593ff3c6e68feb000,0x2068b74fc796a90d5e1582,0x25ac07ef79e1e8c8e3985663e40afac0f9c20e61dac51ff1aba704b261bd800,0x3d04a47a3a071900,0x5c057c60d27eb4a86bdc996780d5a97956981,0x5cabf3cab6a42bf07c0539d43f77fda805e266fb600be196a84a95721f9ebf6df0fa40614e3b71d800,0x2ed2b2aaa569c41e18e884df4d16f427f044f07151a34d82,0x32e3c4625e8059f57635d1e72809a912db42ae84586395cedaa700,0x54ccbc730137ae12d8c58867cbd2bb645ed910bb93f4b6fe9181,0x8a17699bf5494092475314da54141ba463b0a5afb9cd9ef72b500,0x714db481c7186ee292cb931f7aa35498bd4e8500,0x4338bf50406d008881237c1a732a713baf2a9aad9781,0x7b44353c7b0b65c10782921782c4af4900,0x61fd0d1d478bff0a4739c0d59ad86009600,0x3292d63ef9ab0da2c5e3280548efb7710ee9000,0x4a4a98c93a457942d03c2c57b42700,0x9d95a1791fbf2b7d800e051182,0x249dc1bc95b89559e87a66d0e38bf7273ec2ab921e789513abaa1a328f0637785e79cb00,0x26b9430bf02858b9f7a2198ff1e9c36da52276e4cd0bebd81,0x4679f3a8a962c70e047f126954b1806d00,0x40925633f0132102b6df7ed67bb907f559a78ee2bf81,0x1ee4a461704defb3f28f1fccd36cf5546241c53492efbf300,0x119c4d31f9d524de417bb781,0x9863c2267912c5cd877f8dbd8182,0x9162bf3ff7b981,0x45800b4a4bf9d81,0x824ae0273ebb6796bde53f4e083bbc581,0x1b93ab2a3e2e142cada8f0aa624cc7c9b603d81,0x3999addf17688310782,0x3dad18c30756d52f82,0x1462717348c0831a5c24bbb7dea4a100e35b72b0700,0xa0a5b2d4e3a37047dd1b67767f6e41fccd183,0x43d42ef443acad483209c624fd82,0x174fbccb04abb45d01f88158688900,0x4782ac58bffc0fe3f2e66ef100,0x112589f6c66a2352695ad62600,0x32a5e43827bd502aa8079d07c00,0xea7793149b192ba6ab16219a8dfb81,0x83083071e7dff81,0x949a4239414d0dcdc1e641db6a5f81,0x41b0cf95438c5367623205890fd138c69381,0x7f5c8f8ddea96eae88b5f7341981,0x56ae95ae15f3c5a51cdda5b00] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r17x336 : RangeOK 17 data17 3 data18 336 384 :=
  rows [0x3a90501745ccabbc861cb675329381,0x9993f7c160926d9e9ce9dd6a1ee7ec0ed5550f8482,0x28783a712fe2e44ed1a9081b00,0xc79504cb1da667039a4844efde0581,0xac57384ed3a57441c7ea0bd96bc700,0x10faea239f578a6fb9000,0x6cb4417c6441c317c5b00,0x53449b52ce00,0x10640d72120ef07c5670de68a76279c877b582,0x9c31ef4c309a9c16d1a2e56aebd56382,0x9593e1fef24e9c920a11db81,0x1f4b22ec418be6e26985fabca5b471ec6a8f2c24bad2c2650882,0x499bd4fa1132b78c45c82e7d8782,0x310529722216b81,0x176b4639f3276aadb1381,0x195a0e88c038acd3930313582,0x9750931451e998e9b79d6a5c33c381,0x1b4dc66ed885b41a4c26ab3381,0x3d450746c0df112606c500,0xf78b6d582c22204358b0d3ad7ee89a2b31f670df98cc9884d00,0xfd140bbb9a4c848474d3e644f244cbcff0385,0x28b8a926b7e96493229718def64af419ba42bb1fe784,0x5de8dfb0a369635e4de088e9cd700,0x97591fc5836919b5b539615542800,0x5404642ea280b5428bf00,0xfb279ce31ea23a48f9eccc83884b1d48382,0x8b668e3ad36a37245e7132794f800,0x1323e749615968ec4a5000,0x281739d6dc5e5e7bba93b49900,0x78f612c3dc558ab8bd9813329f1381ac048660edaf0e18581,0x92202530398222b326611de979d7b9a100,0x33943e972b824cc35d1eb09a700,0x7bfb10effc8878f82137c27c00,0x91b9b244210d75100e3fb8b00,0x3172593f1890ba38fb7e2d1ffe5846dbe4b1a7f81,0x486b9ba66fa47801afd8b16202df00,0x1b3126679ee61cedf175a4703f79700,0x5f50fa5b00,0x29ddda89e45a8e2b05900,0x2ed40a91141b6b8da5b19eddbe4910f82,0xa21d54ff3a185283be6e04581,0x63f87d30ef681dcceb0339500,0x23a75e087326cdad1542a6f500,0x21de901c7a4c545379f517981,0x79006733cd10a51ae4f41d200,0x63b7ff710133629d304517ae690d35f83,0xb615df83a118ec82f375a47c1c3200,0x5931dcbbe88250e9fd1e4135544907cc21a69746d4e700] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r17x384 : RangeOK 17 data17 3 data18 384 432 :=
  rows [0x460cf1517147f8704fe6a3c00,0x34ec22bdd3c1d674bef353597b71f0c8c6b52181,0xa249eefeb0e92aa63994f38cac398d531581,0x13860a703ec23ae09dedd5807d1fcdd83,0x9ea5e87a4be51821eed9fa296f623346000,0x10f0d5e05e8471c5385b26ac51a6522453cc326af82,0x1f04247d0a0669ddae0dcdf020e03251982,0xd811aeb2959572f1fbc711d335fe4fc968423c67c9a4300,0xd0194d99c9ef57297c20cbe600,0x488cebfcf19de19e0b132e90eebced4f2e89054d337db8310f7fde1fe94aa00,0x4646519a2eb5de6b8ab00,0x2332e3e6791b66017d5038d3be5ce69769d009e835d6d0f00,0x3af6395f196942eb6a7f2481891a035af0705066ab00,0xf79be67a5d1090b2566fa1089145f81,0xa25abf81443c59e4217eab818834b42e67fce00,0x178dfa81205c213af89044d24c3a24b3c491190c7f7e4788c8cb88,0x12433dbac8f382,0x4cb2b39ee9b327b7bb05b9c626982,0x3a16b5a27e8f9d91400,0x11200fe0009be8da181,0x7ec7d594dae52f05b1e6451a8506e0439b813dbe0d9f2fadc8bdc00,0xf1f1e1723b99a84cc81605b00,0xe89878f2fbba600,0x5e58ac66ff1edef2b000,0xcffbb955fa89d3bacbb064a00,0xd7d40ff4f6d226cedb00,0x131da4e8d3d27700,0x32927b16d6e38bf5cf700,0x17657967c0fd17643d4ed06100,0x13886f21f88dba559381,0x7c82608f59b2b0a89500,0x30e76bba78ca5600,0xdaa6692c4ff373780b7e96ee00,0x96814f64a87a6edd0344181,0x1657047972d462a63d712f5f7b38ed14453f2d00,0xb0f8a1b64f64d426dc44782d7b23c49e7dfe3fc7600,0x373fd9d8d3c5dc3323af26fe4da800,0x41b4753c3f8dcb62f371eb79441fb00,0x45a623767f267da34cf427653c08685370210fa200,0x2959d77fab1fd466a780f2ed4aaa8eb381,0x1357b39e628d74e157867757f05581,0x8709cb54d4b36ac189e1bb8de5000,0xf76c2bd4eda5cb4864f9bbaa3800,0x26baf0aae233eefd05c1f03100,0x1b4863fccd1c2ae5078b7d81,0x5f06ba8688f63265d154a15171342eb099c235b17b2100,0x66d3f92af54a885cd35ffe00,0x246c4917686353c59ec1873de470253980081] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r17x432 : RangeOK 17 data17 3 data18 432 480 :=
  rows [0x61e304f74e0d4d8c7177b381,0xdc7082cb235f120570daa49500,0xb002f5635735a4c937cd2156f74500,0x11a7c444b40ec7295113868c0f1315599b82,0x1b681aded93a841cce83b264214af400,0x74645875774c78b9ac1504f5981,0x4e8c205e56469fce9a103cf06e1fc56f2719905983,0x697e4405268f911f56c89daef64feb966b1ce6540fc298495582,0x335b8121f4924d1e2b77a9b81,0x239c6a2035d986f3440219a5e79582,0x111c473ab1bad9b4136c6699ce4a07a64d6f982,0xdf1d567a70e78115bb24a3656b05b54bcd89f82,0x594451ef15085216bb4e2c1503f0a99be5d8fb0784,0xa60fca52b5a6dee10c6c8b11b39f28e75090e62fecb381,0x1668262de9bd3d7b40ee888b4d25b43496b82,0x241bc0fbe25a5181ebab87fe5d9700f94541c937d614183,0x758f046465e2abc9ac5183,0x22609c917f8b2fc32bdb21b67acc478f33c2b5382,0xc923ed7e5b2808cd25822fff085d16fa8e02a6071c142015f785f84,0x5a846b223f108e50a5af568adee076a0318120b8c9ef84,0x14493acf6843ebd70adf8b84501382,0x40ad32fd85aebfceaf617582,0x2ab2bbeb255219fe8c92a0fc3c00,0x2541adc77ea8e47064f401e981,0xd5b29bc6959adbf5f97670ec00,0x19195e1253e428005bf0a964ed09afb32428349df69d582,0x6f2a5cd0cf300,0x798ac46d82eebb1e74491981,0xac337a067726aa1db4a5a37953f051427adcd81,0x30a1eaa43086f055381,0x703bf25ceb085f2a8b5973300,0x583d57079dfeaae3fc68441192f28eb674c1444d30d0141a678c,0x3ce546e6f141b443b828c28fc1f879a63ec60ff3254b81,0x8a4b541d3242bec625e08bd781,0xbd959da972a1d792da29a982,0x11928ffa54a27fd875b81,0x77c28e3a1d22bac07cfc51aabed82,0x66ac3b9c1e696cd0581,0x2b98837bb2c4a800581,0x4cf25e3a0af0f4603ad5087f8a35387dbd732ef20e3dc567f8b6084,0x244a0680e906e808bb86d19e03e514de67dd6884,0x162532aba2fdead998084291fc35a42a45768385,0x19ee343728fb1b72107f6dd9d5cf4ef7b00f85b86,0x1a0cff202841f2eee51db45256afa41136509d70f86,0x992f4f924c8a14ea23b91cfcde7b220f5dcfd919fac4420d032dad6f88,0x7c5fcd32b909fb5bb4533117d4a4b9a3c986f32c6f87,0x1c6fd7c68338f8edba12544dd3c794105f09c6662dd2119037522a994b89,0xbdf6a071e58aa98d80e8cb5e650dc23ac5521ad50591bf6fd578a] (by decide) (by decide +kernel)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 8192 in
theorem r17x480 : RangeOK 17 data17 3 data18 480 487 :=
  rows [0xebc04bbcc158fc622302444238aae7f0da1c3346b545358a,0xfa84e2f981bd46d885aa332a1af7a4d373e03de31afadad34ab81080e5208b,0xa6f54969d06dda6acd88884,0x2be47cb093ef163043bf1b3885,0xf14d9d90e453c15893ea64052086,0xa74d1802dd084dbc314a4f80d7ad1df22a98a,0xe9ede3aa4bc39bab9cd4f2f279dc54adcb8088] (by decide) (by decide +kernel)

theorem level2 : Covers 2 1 data2 :=
  extend (n := 1) (by decide) (by decide) (by decide) start
    r1x0

theorem level3 : Covers 3 1 data3 :=
  extend (n := 2) (by decide) (by decide) (by decide) level2
    r2x0

theorem level4 : Covers 4 2 data4 :=
  extend (n := 3) (by decide) (by decide) (by decide) level3
    r3x0

theorem level5 : Covers 5 3 data5 :=
  extend (n := 4) (by decide) (by decide) (by decide) level4
    r4x0

theorem level6 : Covers 6 4 data6 :=
  extend (n := 5) (by decide) (by decide) (by decide) level5
    r5x0

theorem level7 : Covers 7 6 data7 :=
  extend (n := 6) (by decide) (by decide) (by decide) level6
    r6x0

theorem level8 : Covers 8 10 data8 :=
  extend (n := 7) (by decide) (by decide) (by decide) level7
    r7x0

theorem level9 : Covers 9 16 data9 :=
  extend (n := 8) (by decide) (by decide) (by decide) level8
    r8x0

theorem level10 : Covers 10 31 data10 :=
  extend (n := 9) (by decide) (by decide) (by decide) level9
    r9x0

theorem level11 : Covers 11 60 data11 :=
  extend (n := 10) (by decide) (by decide) (by decide) level10
    r10x0

theorem level12 : Covers 12 138 data12 :=
  extend (n := 11) (by decide) (by decide) (by decide) level11
    (joinRows r11x0 r11x48)

theorem level13 : Covers 13 310 data13 :=
  extend (n := 12) (by decide) (by decide) (by decide) level12
    (joinRows r12x0 (joinRows r12x48 r12x96))

theorem level14 : Covers 14 728 data14 :=
  extend (n := 13) (by decide) (by decide) (by decide) level13
    (joinRows (joinRows r13x0 (joinRows r13x48 r13x96)) (joinRows (joinRows r13x144 r13x192) (joinRows r13x240 r13x288)))

theorem level15 : Covers 15 1461 data15 :=
  extend (n := 14) (by decide) (by decide) (by decide) level14
    (joinRows (joinRows (joinRows (joinRows r14x0 r14x48) (joinRows r14x96 r14x144)) (joinRows (joinRows r14x192 r14x240) (joinRows r14x288 r14x336))) (joinRows (joinRows (joinRows r14x384 r14x432) (joinRows r14x480 r14x528)) (joinRows (joinRows r14x576 r14x624) (joinRows r14x672 r14x720))))

theorem level16 : Covers 16 1716 data16 :=
  extend (n := 15) (by decide) (by decide) (by decide) level15
    (joinRows (joinRows (joinRows (joinRows r15x0 (joinRows r15x48 r15x96)) (joinRows (joinRows r15x144 r15x192) (joinRows r15x240 r15x288))) (joinRows (joinRows (joinRows r15x336 r15x384) (joinRows r15x432 r15x480)) (joinRows (joinRows r15x528 r15x576) (joinRows r15x624 r15x672)))) (joinRows (joinRows (joinRows (joinRows r15x720 r15x768) (joinRows r15x816 r15x864)) (joinRows (joinRows r15x912 r15x960) (joinRows r15x1008 r15x1056))) (joinRows (joinRows (joinRows r15x1104 r15x1152) (joinRows r15x1200 r15x1248)) (joinRows (joinRows r15x1296 r15x1344) (joinRows r15x1392 r15x1440)))))

theorem level17 : Covers 17 487 data17 :=
  extend (n := 16) (by decide) (by decide) (by decide) level16
    (joinRows (joinRows (joinRows (joinRows (joinRows r16x0 r16x48) (joinRows r16x96 r16x144)) (joinRows (joinRows r16x192 r16x240) (joinRows r16x288 (joinRows r16x336 r16x384)))) (joinRows (joinRows (joinRows r16x432 r16x480) (joinRows r16x528 r16x576)) (joinRows (joinRows r16x624 r16x672) (joinRows r16x720 (joinRows r16x768 r16x816))))) (joinRows (joinRows (joinRows (joinRows r16x864 r16x912) (joinRows r16x960 r16x1008)) (joinRows (joinRows r16x1056 r16x1104) (joinRows r16x1152 (joinRows r16x1200 r16x1248)))) (joinRows (joinRows (joinRows r16x1296 r16x1344) (joinRows r16x1392 r16x1440)) (joinRows (joinRows r16x1488 r16x1536) (joinRows r16x1584 (joinRows r16x1632 r16x1680))))))

theorem level18 : Covers 18 3 data18 :=
  extend (n := 17) (by decide) (by decide) (by decide) level17
    (joinRows (joinRows (joinRows r17x0 r17x48) (joinRows r17x96 (joinRows r17x144 r17x192))) (joinRows (joinRows r17x240 (joinRows r17x288 r17x336)) (joinRows r17x384 (joinRows r17x432 r17x480))))

end Mtf

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1.H3 := by
  exact Mtf.finish Mtf.level18
