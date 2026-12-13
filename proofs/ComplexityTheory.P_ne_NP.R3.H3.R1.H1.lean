import OMAReductions.R_ComplexityTheory_P_ne_NP_R3_H3_R1
import Mathlib

-- Credit: @Alexispap

namespace CircuitCount

abbrev Raw := (Bool → Bool → Bool) × ℕ × ℕ

/-- None is the zero wire. The other cases are a copy and a genuine binary
gate on an unordered pair of different wires. Signs travel separately. -/
abbrev Gate (r : ℕ) := Option (Fin r ⊕ (Σ i : Fin r, Fin i.val × Fin 5))

def binary (k : Fin 5) (a b : Bool) : Bool :=
  if k = 0 then a && b else
  if k = 1 then a && !b else
  if k = 2 then !a && b else
  if k = 3 then !a && !b else a ^^ b

def readGate {r : ℕ} (g : Gate r) (s : ℕ → Bool) : Bool :=
  match g with
  | none => false
  | some (.inl i) => s i
  | some (.inr ⟨i,j,k⟩) => binary k (s i) (s j)

/-- Up to a complemented output, the sixteen binary truth tables consist of
one constant, two projections, four minterms, and parity. -/
lemma classify (f : Bool → Bool → Bool) :
    ∃ b : Bool, (∀ x y, f x y = (false ^^ b)) ∨ (∀ x y, f x y = (x ^^ b)) ∨
    (∀ x y, f x y = (y ^^ b)) ∨ ∃ k : Fin 5, ∀ x y, f x y = (binary k x y ^^ b) := by
  have hh : ∀ a b c d : Bool,
      let g := fun x y : Bool => bif x then (bif y then d else c) else (bif y then b else a)
      ∃ s : Bool, (∀ x y, g x y = (false ^^ s)) ∨ (∀ x y, g x y = (x ^^ s)) ∨
      (∀ x y, g x y = (y ^^ s)) ∨ ∃ k : Fin 5, ∀ x y, g x y = (binary k x y ^^ s) := by
    decide
  have hf : (fun x y : Bool => bif x then
      (bif y then f true true else f true false)
      else (bif y then f false true else f false false)) = f := by
    funext x y
    cases x <;> cases y <;> rfl
  have h := hh (f false false) (f false true) (f true false) (f true true)
  dsimp only at h
  rw [← hf]
  exact h

lemma encode_ordered {r i j : ℕ} (hi : i < r) (hj : j ≤ i) (f : Bool → Bool → Bool) :
    ∃ g : Gate r, ∃ b : Bool, ∀ s : ℕ → Bool,
      f (s i) (s j) = (readGate g s ^^ b) := by
  by_cases he : j = i
  · subst j
    have hu : ∀ a b : Bool, ∃ v : Bool, (∀ x : Bool, (bif x then b else a) = (false ^^ v)) ∨
        (∀ x : Bool, (bif x then b else a) = (x ^^ v)) := by decide
    obtain ⟨v,h|h⟩ := hu (f false false) (f true true)
    · refine ⟨none,v,fun s => ?_⟩
      change f (s i) (s i) = (false ^^ v)
      cases s i
      · exact h false
      · exact h true
    · refine ⟨some (.inl ⟨i,hi⟩),v,fun s => ?_⟩
      change f (s i) (s i) = (s i ^^ v)
      cases s i
      · exact h false
      · exact h true
  obtain ⟨b,h|h|h|⟨k,h⟩⟩ := classify f
  · exact ⟨none,b,fun s => h (s i) (s j)⟩
  · exact ⟨some (.inl ⟨i,hi⟩),b,fun s => h (s i) (s j)⟩
  · exact ⟨some (.inl ⟨j,by omega⟩),b,fun s => h (s i) (s j)⟩
  · exact ⟨some (.inr ⟨⟨i,hi⟩,⟨j,by change j < i; omega⟩,k⟩),b,fun s => h (s i) (s j)⟩

lemma encode {r i j : ℕ} (hi : i < r) (hj : j < r) (f : Bool → Bool → Bool) :
    ∃ g : Gate r, ∃ b : Bool, ∀ s : ℕ → Bool,
      f (s i) (s j) = (readGate g s ^^ b) := by
  rcases le_total j i with h|h
  · exact encode_ordered hi h f
  · exact encode_ordered hj h (fun x y => f y x)

def step (w : List Bool) (g : Raw) : List Bool :=
  w ++ [g.1 (w[g.2.1]?.getD false) (w[g.2.2]?.getD false)]

def legal (n : ℕ) (l : List Raw) : Prop :=
  ∀ i (h : i < l.length), l[i].2.1 < n+i ∧ l[i].2.2 < n+i

lemma wires_length (l : List Raw) (x : List Bool) :
    (l.foldl step x).length = x.length + l.length := by
  induction l generalizing x with
  | nil => simp
  | cons g t ih =>
    rw [List.foldl_cons, ih]
    simp only [step, List.length_append, List.length_cons, List.length_nil]
    omega

abbrev Input (n : ℕ) := {x : List Bool // x.length = n}

abbrev Wire (n : ℕ) := Input n → Bool

def baseWire {n : ℕ} (j : Fin n) : Wire n := fun x => x.val[j.val]?.getD false

def Available {n g : ℕ} (w : Fin g → Wire n) (i : ℕ) (u : Wire n) : Prop :=
  ∃ b : Bool, (∃ j : Fin n, (fun x => baseWire j x ^^ b) = u) ∨
    ∃ j : Fin g, j.val < i ∧ (fun x => w j x ^^ b) = u

def Computes {n g : ℕ} (w : Fin g → Wire n) : Prop :=
  ∀ i : Fin g, ∃ (f : Bool → Bool → Bool) (a b : Wire n),
    Available w i.val a ∧ Available w i.val b ∧ w i = fun x => f (a x) (b x)

/-- Keep a new gate only when neither polarity is already available as a
function on the entire input cube. Old gates retain their earlier operands. -/
lemma append_fresh {n g : ℕ} (w : Fin g → Wire n)
    (hinj : (∀ i j : Fin g, ∀ b : Bool, (∀ x, (w i x ^^ b) = w j x) → i = j)) (hc : Computes w)
    (f : Bool → Bool → Bool) (a b : Wire n) (ha : Available w g a) (hb : Available w g b) :
    ∃ k : ℕ, k ≤ g+1 ∧ ∃ v : Fin k → Wire n,
      (∀ i j : Fin k, ∀ b : Bool, (∀ x, (v i x ^^ b) = v j x) → i = j) ∧ Computes v ∧
      (∀ u, Available w g u → Available v k u) ∧
      Available v k (fun x => f (a x) (b x)) := by
  let z : Wire n := fun x => f (a x) (b x)
  by_cases hz : Available w g z
  · exact ⟨g, Nat.le_succ _, w, hinj, hc, fun _ h => h, hz⟩
  let v : Fin (g+1) → Wire n := fun j =>
    if h : j.val < g then w ⟨j.val,h⟩ else z
  have fresh (i : Fin g) (b : Bool) : ¬ (∀ x, (w i x ^^ b) = z x) :=
    fun he => hz ⟨b,Or.inr ⟨i,i.isLt,funext he⟩⟩
  have carry (k : ℕ) (u : Wire n) (h : Available w k u) : Available v k u := by
    obtain ⟨b,h⟩ := h
    refine ⟨b,?_⟩
    rcases h with h | ⟨i,hi,he⟩
    · exact Or.inl h
    · refine Or.inr ⟨i.castSucc,hi,?_⟩
      change (fun x => (if h : i.val < g then w ⟨i.val,h⟩ else z) x ^^ b) = u
      rw [dif_pos i.isLt]
      exact he
  refine ⟨g+1,le_rfl,v,?_,?_,?_,?_⟩
  · intro i j bit he
    apply Fin.ext
    dsimp only [v] at he
    by_cases hi : i.val < g <;> by_cases hj : j.val < g
    · simp only [dif_pos hi,dif_pos hj] at he
      have eqv := congrArg Fin.val (hinj _ _ bit he)
      exact eqv
    · simp only [dif_pos hi,dif_neg hj] at he
      exact (fresh _ bit he).elim
    · simp only [dif_neg hi,dif_pos hj] at he
      exfalso
      apply fresh ⟨j.val,hj⟩ bit
      intro x
      rw [← he x]
      simp
    · omega
  · intro i
    by_cases hi : i.val < g
    · obtain ⟨F,u,t,hu,ht,he⟩ := hc ⟨i.val,hi⟩
      refine ⟨F,u,t,carry _ _ hu,carry _ _ ht,?_⟩
      dsimp only [v]
      rw [dif_pos hi]
      exact he
    · have hlast : i.val = g := by omega
      refine ⟨f,a,b,hlast.symm ▸ carry _ _ ha,hlast.symm ▸ carry _ _ hb,?_⟩
      dsimp only [v]
      rw [dif_neg hi]
  · intro u hu
    obtain ⟨b,h⟩ := carry g u hu
    refine ⟨b,?_⟩
    rcases h with h | ⟨i,hi,he⟩
    · exact Or.inl h
    · exact Or.inr ⟨i, i.isLt, he⟩
  · refine ⟨false, Or.inr ⟨⟨g, Nat.lt_succ_self _⟩, Nat.lt_succ_self _, ?_⟩⟩
    change (fun x => (if h : g < g then w ⟨g,h⟩ else z) x ^^ false) = z
    simp

/-- Compress modulo complementation. Every original wire is available with
a sign. Distinct retained wires are neither equal nor complementary. -/
lemma compress (n : ℕ) (l : List Raw) (hl : legal n l) :
    ∃ g : ℕ, g ≤ l.length ∧ ∃ w : Fin g → Wire n,
      (∀ i j : Fin g, ∀ b : Bool, (∀ x, (w i x ^^ b) = w j x) → i = j) ∧ Computes w ∧
      ∀ j < n + l.length, Available w g (fun x => ((l.foldl step x.val)[j]?).getD false) := by
  induction l using List.reverseRecOn with
  | nil =>
    refine ⟨0,le_rfl,Fin.elim0,?_,?_,?_⟩
    · intro i
      exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
    · intro j hj
      refine ⟨false, Or.inl ⟨⟨j,hj⟩, ?_⟩⟩
      simp [baseWire]
  | append_singleton t gate ih =>
    have ht : legal n t := by
      intro i hi
      have hh := hl i (by simp; omega)
      rw [List.getElem_append_left hi] at hh
      exact hh
    have hg : gate.2.1 < n+t.length ∧ gate.2.2 < n+t.length := by
      have hh := hl t.length (by simp)
      rw [List.getElem_append_right le_rfl] at hh
      simpa only [Nat.sub_self,List.getElem_cons_zero] using hh
    obtain ⟨g,hglen,w,hinj,hc,haveWire⟩ := ih ht
    obtain ⟨k,hk,v,hvinj,hvc,keep,new⟩ :=
      append_fresh w hinj hc gate.1 _ _ (haveWire _ hg.1) (haveWire _ hg.2)
    refine ⟨k,by simp; omega,v,hvinj,hvc,?_⟩
    intro j hj
    simp only [List.length_append,List.length_cons,List.length_nil] at hj
    by_cases h : j < n+t.length
    · have he : (fun x : Input n => (((t ++ [gate]).foldl step x.val)[j]?).getD false) =
          fun x : Input n => ((t.foldl step x.val)[j]?).getD false := by
        funext x
        rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
        simp only [step]
        rw [List.getElem?_append_left (by rw [wires_length,x.property]; exact h)]
      rw [he]
      exact keep _ (haveWire _ h)
    · have he : (fun x : Input n => (((t ++ [gate]).foldl step x.val)[j]?).getD false) =
          fun x : Input n => gate.1 (((t.foldl step x.val)[gate.2.1]?).getD false)
            (((t.foldl step x.val)[gate.2.2]?).getD false) := by
        funext x
        have hw : (t.foldl step x.val).length = j := by rw [wires_length,x.property]; omega
        rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
        simp only [step]
        rw [List.getElem?_append_right hw.le, hw, Nat.sub_self]
        rfl
      rw [he]
      exact new

/-- Every table position has an n-bit address, including leading zeroes. -/
lemma address (n i : ℕ) (hi : i < 2 ^ n) :
    ∃ x : List Bool, x.length = n ∧ x.foldl (fun a b => 2*a + cond b 1 0) 0 = i := by
  induction n generalizing i with
  | zero =>
    exact ⟨[],rfl,by simp at hi; simpa using hi.symm⟩
  | succ n ih =>
    rw [pow_succ] at hi
    obtain ⟨x, hx, hv⟩ := ih (i/2) ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hi)
    refine ⟨x ++ [decide (i%2=1)],by simp [hx],?_⟩
    rw [List.foldl_append,hv,List.foldl_cons,List.foldl_nil]
    by_cases h : i % 2 = 1 <;> simp [h] <;> omega

/-!
Number the distinct internal functions arbitrarily, forgetting their
topological order. Each table represented with g functions now has 2^g times g!
distinct descriptions. Dependencies have a rank witness, never stored
in the description. Uniqueness of evaluation allows recovery of every
labelled function and hence of the signs and numbering for a fixed representative.
-/

abbrev LabelCode (n g : ℕ) :=
  (Fin g → Gate (n+g) × Bool) × Fin (n+g) × Bool

def view {n g : ℕ} (u : Fin g → Wire n) (x : Input n) (i : ℕ) : Bool :=
  if i < n then x.val[i]?.getD false
  else if h : i - n < g then u ⟨i-n,h⟩ x else false

def value {n g : ℕ} (c : LabelCode n g) (u : Fin g → Wire n) (j : Fin g) : Wire n :=
  fun x => readGate (c.1 j).1 (view u x) ^^ (c.1 j).2

def sound {n g : ℕ} (c : LabelCode n g) (u : Fin g → Wire n) (out : Wire n) : Prop :=
  (∃ rank : Fin g → ℕ, ∀ j : Fin g, ∀ v : Fin g → Wire n,
    (∀ i, rank i < rank j → v i = u i) → value c v j = u j) ∧
  (fun x => view u x c.2.1.val ^^ c.2.2) = out

lemma unique_code {n g : ℕ} {c : LabelCode n g} {u v : Fin g → Wire n}
    {out out' : Wire n} (hu : sound c u out) (hv : sound c v out') :
    u = v ∧ out = out' := by
  obtain ⟨⟨r,h⟩,hu'⟩ := hu
  obtain ⟨⟨_,h'⟩,hv'⟩ := hv
  have eq (k : ℕ) (j : Fin g) (hj : r j < k) : v j = u j := by
    induction k generalizing j with
    | zero => omega
    | succ k ih =>
      exact (h' j v (fun _ _ => rfl)).symm.trans (h j v (fun i hi => ih i (by omega)))
  have he : v = u := funext (fun j => eq (r j + 1) j (by omega))
  subst v
  exact ⟨rfl,hu'.symm.trans hv'⟩


def relabel {n g : ℕ} (w : Fin g → Wire n) (σ : Equiv.Perm (Fin g))
    (s : Fin g → Bool) : Fin g → Wire n := fun j x => w (σ j) x ^^ s j

lemma locate {n g : ℕ} {w : Fin g → Wire n} {a : Wire n} {i : ℕ}
    (σ : Equiv.Perm (Fin g)) (s : Fin g → Bool) (ha : Available w i a) :
    ∃ (p : Fin (n+g)) (d : Bool), ∀ v : Fin g → Wire n,
      (∀ j, (σ j).val < i → v j = relabel w σ s j) →
      ∀ x : Input n, (view v x p.val ^^ d) = a x := by
  rcases ha with ⟨b,⟨j,rfl⟩ | ⟨j,hj,rfl⟩⟩
  · exact ⟨⟨j.val, by omega⟩,b,fun v _ x => by simp [view, j.isLt, baseWire]⟩
  · refine ⟨⟨n + (σ.symm j).val,by omega⟩,s (σ.symm j) ^^ b,fun v hv x => ?_⟩
    have h := hv (σ.symm j) (by simpa using hj)
    have hn : ¬ n + (σ.symm j).val < n := by omega
    simp only [view,if_neg hn,Nat.add_sub_cancel_left,dif_pos (σ.symm j).isLt,
      h,relabel,Equiv.apply_symm_apply]
    cases s (σ.symm j) <;> cases b <;> cases w j x <;> rfl

lemma label {n g : ℕ} (w : Fin g → Wire n) (hw : Computes w) (out : Wire n)
    (ho : Available w g out) (σ : Equiv.Perm (Fin g)) (s : Fin g → Bool) :
    ∃ c : LabelCode n g, sound c (relabel w σ s) out := by
  have h (j : Fin g) :
      ∃ e : Gate (n+g) × Bool, ∀ v : Fin g → Wire n,
        (∀ i, (σ i).val < (σ j).val → v i = relabel w σ s i) →
        (fun x => readGate e.1 (view v x) ^^ e.2) = relabel w σ s j := by
    obtain ⟨f,a,b,ha,hb,hf⟩ := hw (σ j)
    obtain ⟨p,m,hp⟩ := locate σ s ha
    obtain ⟨q,r,hq⟩ := locate σ s hb
    obtain ⟨e,d,he⟩ := encode p.isLt q.isLt (fun x y => f (x ^^ m) (y ^^ r) ^^ s j)
    refine ⟨(e,d),fun v hv => ?_⟩
    funext x
    unfold relabel
    rw [hf]
    simpa only [hp v hv x,hq v hv x] using (he (view v x)).symm
  choose e he using h
  obtain ⟨p,b,hp⟩ := locate σ s ho
  exact ⟨(e,p,b),⟨fun j => (σ j).val,he⟩,funext (hp _ (fun _ _ => rfl))⟩

def exactSize (n g : ℕ) (out : Wire n) : Prop :=
  ∃ w : Fin g → Wire n, (∀ i j : Fin g, ∀ b : Bool, (∀ x, (w i x ^^ b) = w j x) → i = j) ∧
    Computes w ∧ Available w g out

lemma count_exact (n g : ℕ) (B : Finset (Wire n))
    (hB : ∀ b ∈ B, exactSize n g b) :
    B.card ≤ ((n+g) + (∑ j : Fin (n+g), j.val*5) + 1)^g * ((n+g)*2) / g.factorial := by
  classical
  have hr (b : B) : ∃ w : Fin g → Wire n,
      (∀ i j : Fin g, ∀ b : Bool, (∀ x, (w i x ^^ b) = w j x) → i = j) ∧
      Computes w ∧ Available w g b.val := hB b.val b.property
  choose w hw using hr
  let X := ↥B × Equiv.Perm (Fin g) × (Fin g → Bool)
  have hc (z : X) : ∃ c : LabelCode n g, sound c (relabel (w z.1) z.2.1 z.2.2) z.1.val :=
    label (w z.1) (hw z.1).2.1 _ (hw z.1).2.2 z.2.1 z.2.2
  choose code good using hc
  have inj : Function.Injective code := by
    rintro ⟨b,σ,s⟩ ⟨b',τ,t⟩ he
    have h := good (b,σ,s)
    rw [he] at h
    obtain ⟨eq,hout⟩ := unique_code h (good (b',τ,t))
    have hb : b = b' := Subtype.ext hout
    subst b'
    change relabel (w b) σ s = relabel (w b) τ t at eq
    have hσ : σ = τ := by
      apply Equiv.ext
      intro j
      refine (hw b).1 _ _ (s j ^^ t j) (fun x => ?_)
      have ht := congrFun (congrFun eq j) x
      simp only [relabel] at ht
      rw [← Bool.xor_assoc,ht,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    subst τ
    have hs : s = t := by
      funext j
      let x : Input n := ⟨List.replicate n false,by simp⟩
      have ht := congrFun (congrFun eq j) x
      simp only [relabel] at ht
      cases hval : w b (σ j) x <;> simpa [hval] using ht
    rw [hs]
  have h := Fintype.card_le_of_injective code inj
  rw [Nat.le_div_iff_mul_le (Nat.factorial_pos g)]
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2 ^ g from Nat.pow_pos (by decide))
  simpa only [X,LabelCode,Gate,Fintype.card_prod,Fintype.card_sum,Fintype.card_option,
    Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe,Fintype.card_bool,
    Fintype.card_fun,Fintype.card_perm,mul_pow, mul_assoc, mul_comm, mul_left_comm] using h

lemma count_budget (n k : ℕ) (B : Finset (Wire n))
    (hB : ∀ b ∈ B, ∃ g ≤ k, exactSize n g b) :
    B.card ≤ ∑ g ∈ Finset.range (k+1),
      ((n+g) + (∑ j : Fin (n+g), j.val*5) + 1)^g * ((n+g)*2) / g.factorial := by
  classical
  let group := fun g => B.filter (exactSize n g)
  have hs : B ⊆ (Finset.range (k+1)).biUnion group := by
    intro b hb
    obtain ⟨g,hg,h⟩ := hB b hb
    exact Finset.mem_biUnion.mpr ⟨g,Finset.mem_range.mpr (by omega),Finset.mem_filter.mpr ⟨hb,h⟩⟩
  exact (Finset.card_le_card hs).trans (Finset.card_biUnion_le.trans
    (Finset.sum_le_sum (fun g _ => count_exact n g (group g) (fun _ h => (Finset.mem_filter.mp h).2))))

end CircuitCount

open CircuitCount

theorem CircuitCount.table_count : OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R1.H1 := by
  classical
  intro n k F hF
  let trace (t : List Bool) (x : Input n) :=
    (t[x.1.foldl (fun a b => 2*a + cond b 1 0) 0]?).getD false
  have fits (t : List Bool) (ht : t ∈ F) : ∃ g ≤ k, exactSize n g (trace t) := by
    obtain ⟨_,⟨⟨l,d⟩,⟨hd,hleg⟩,hl,hrun⟩⟩ := hF t ht
    obtain ⟨g,hg,w,hsep,hc,hout⟩ := compress n l hleg
    refine ⟨g,hg.trans hl,w,hsep,hc,?_⟩
    have eq : trace t = fun x : Input n => ((l.foldl step x.val)[d]?).getD false :=
      funext (fun x => (hrun x.1 x.2).symm)
    rw [eq]
    exact hout _ hd
  have uniq : Set.InjOn trace (↑F : Set (List Bool)) := by
    intro t ht u hu he
    have hlen := (hF t ht).1
    apply List.ext_getElem (hlen.trans (hF u hu).1.symm)
    intro i hi hj
    obtain ⟨x, hx, hv⟩ := address n i (hi.trans_eq hlen)
    have h := congrFun he (⟨x,hx⟩ : Input n)
    dsimp only [trace] at h
    rw [hv,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at h
    exact h
  rw [← Finset.card_image_of_injOn uniq]
  apply count_budget
  intro b hb
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
  exact fits t ht

namespace CircuitCount

/-!
The factorial improvement changes the leading constant. The following
estimates use only integers, including in the elementary replacement
for Stirling's bound. They are quantitative even at a fixed input length.
-/

lemma power_increment (x a : ℕ) :
    (x+1)^(a+1) ≤ x^(a+1) + (a+1)*(x+1)^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have h := Nat.mul_le_mul_right x ih
    have h' := Nat.mul_le_mul_left ((a+1)*(x+1)^a) (Nat.le_succ x)
    simp only [pow_succ] at *
    nlinarith only [h,h']

lemma power_ratio (a : ℕ) : (a+1)^a ≤ 4*a^a := by
  have hh : (2*a+1)^a ≤ 2*(2*a)^a := by
    cases a with
    | zero => decide
    | succ k =>
      have h := power_increment (2*(k+1)) k
      have h' := Nat.mul_le_mul_left ((2*(k+1)+1)^k)
        (Nat.le_succ (2*(k+1)))
      simp only [pow_succ] at *
      nlinarith only [h,h']
  by_cases ha : a = 0
  · simp [ha]
  have hpos : 0 < (4*a)^a := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_left (c := (4*a)^a) _ hpos
  calc
    (4*a)^a * (a+1)^a = (4*a*(a+1))^a := (mul_pow _ _ _).symm
    _ ≤ ((2*a+1)^2)^a := Nat.pow_le_pow_left (by nlinarith) _
    _ = ((2*a+1)^a)^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 2 a]
    _ ≤ (2*(2*a)^a)^2 := Nat.pow_le_pow_left hh _
    _ = (4*a)^a * (4*a^a) := by
      rw [mul_pow 2 a a,mul_pow 4 a a,show (4:ℕ)^a = (2^a)^2 by
        rw [← pow_mul,Nat.mul_comm a 2,pow_mul]; rfl]
      ring

lemma factorial_saving (k : ℕ) : k^k ≤ 4^k * k.factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ,pow_succ,Nat.factorial_succ]
    calc
      _ ≤ (4 * (4^k * k.factorial)) * (k+1) :=
        Nat.mul_le_mul_right _ ((power_ratio k).trans (Nat.mul_le_mul_left 4 ih))
      _ = _ := by ring

/-- At fixed base L ≥ k the quotient L^g/g! increases up to g = k. -/
lemma move_budget (L g k : ℕ) (hg : g ≤ k) (hL : k ≤ L) :
    L^g * k.factorial ≤ L^k * g.factorial := by
  induction k, hg using Nat.le_induction with
  | base => exact le_rfl
  | succ i _ ih =>
    calc
      L^g * (i+1).factorial = (L^g * i.factorial) * (i+1) := by
        rw [Nat.factorial_succ]; ring
      _ ≤ (L^i * g.factorial) * L := Nat.mul_le_mul (ih (by omega)) hL
      _ = L^(i+1) * g.factorial := by rw [pow_succ]; ring

lemma gate_options_le (r k : ℕ) (hr : r ≤ 2*k) (hk : 1 ≤ k) :
    r + (∑ j : Fin r, j.val*5) + 1 ≤ 16*k*k := by
  rw [Fin.sum_univ_eq_sum_range (fun j => j*5), ← Finset.sum_mul]
  have h := Finset.sum_range_id_mul_two r
  have h' := Nat.mul_le_mul hr (show r - 1 ≤ 2*k by omega)
  nlinarith

lemma overhead (k : ℕ) (hk : 10 ≤ k) : (k+1)*(4*k) < 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ i hi ih =>
    rw [pow_succ]
    nlinarith

lemma term_le (n g k : ℕ) (hn : n ≤ k) (hg : g ≤ k) (hk : 1 ≤ k) :
    ((n+g) + (∑ j : Fin (n+g), j.val*5) + 1)^g * ((n+g)*2) / g.factorial ≤
      (64*k)^k * (4*k) := by
  let L := 16*k*k
  have hL : k ≤ L := by dsimp [L]; nlinarith
  have hf : L^k ≤ (64*k)^k * k.factorial := by
    calc
      L^k = (16*k)^k * k^k := mul_pow (16*k) k k
      _ ≤ (16*k)^k * (4^k * k.factorial) :=
        Nat.mul_le_mul_left _ (factorial_saving k)
      _ = (64*k)^k * k.factorial := by
        rw [← mul_assoc, ← mul_pow, show 16*k*4 = 64*k by ring]
  have hmove : L^g ≤ (64*k)^k * g.factorial := by
    apply Nat.le_of_mul_le_mul_right (c := k.factorial) _ (Nat.factorial_pos k)
    calc
      _ ≤ L^k * g.factorial := move_budget L g k hg hL
      _ ≤ ((64*k)^k * k.factorial) * g.factorial := Nat.mul_le_mul_right _ hf
      _ = _ := by ring
  apply Nat.div_le_of_le_mul
  calc
    _ ≤ ((64*k)^k * g.factorial) * (4*k) :=
      Nat.mul_le_mul ((Nat.pow_le_pow_left (gate_options_le (n+g) k (by omega) hk) g).trans hmove)
        (by omega)
    _ = _ := by ring



lemma overhead_half (k : ℕ) (hk : 32 ≤ k) :
    (k+1)*(4*k)*2^(k/2) < 2^k := by
  have sq : ((k+1)*(4*k))^2 < 2^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      have h : (i+2)^2 ≤ 2*i^2 := by nlinarith
      have hh := Nat.mul_le_mul_left ((4*(i+1))^2) h
      rw [pow_succ 2 i]
      nlinarith only [ih,hh]
  have hs : ((k+1)*(4*k)*2^(k/2))^2 < (2^k)^2 := by
    rw [mul_pow,← pow_mul 2 (k/2) 2,pow_two (2^k)]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (by omega : k / 2 * 2 ≤ k))) (Nat.mul_lt_mul_of_pos_right sq (Nat.two_pow_pos k))
  by_contra hn
  exact Nat.not_le_of_lt hs (Nat.pow_le_pow_left (Nat.le_of_not_gt hn) _)

/-- At the Shannon threshold even the entire set of easy tables occupies
less than a 2^(-⌊k/2⌋) fraction of the cube. -/
lemma sparse_full (n : ℕ) (hn : 128 ≤ n) :
    let k := 2^n / n
    (∑ g ∈ Finset.range (k+1),
      ((n+g) + (∑ j : Fin (n+g), j.val*5) + 1)^g * ((n+g)*2) / g.factorial)
      * 2^(k/2) < 2 ^ (2 ^ n) := by
  let k := 2^n / n
  have hnk : n ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < n)).mpr
    (by have := overhead n (by omega); nlinarith)
  have hkn := Nat.div_mul_le_self (2^n) n
  have ht : k ≤ 2^(n-7) := by
    apply Nat.le_of_mul_le_mul_right (c := 2^7) _ (by decide)
    rw [← pow_add,Nat.sub_add_cancel (by omega : 7 ≤ n)]
    exact (Nat.mul_le_mul_left k (by exact hn : 2^7 ≤ n)).trans hkn
  calc
    _ ≤ (∑ _g ∈ Finset.range (k+1), (64*k)^k * (4*k)) * 2^(k/2) := by
      exact Nat.mul_le_mul_right _ (Finset.sum_le_sum (fun g hg => term_le n g k hnk
        (Nat.le_of_lt_succ (Finset.mem_range.mp hg)) (by omega)))
    _ = (64*k)^k * ((k+1)*(4*k)*2^(k/2)) := by
      rw [Finset.sum_const,Finset.card_range,smul_eq_mul]
      ring
    _ < (64*k)^k * 2^k :=
      Nat.mul_lt_mul_of_pos_left (overhead_half k (by omega)) (Nat.pow_pos (by omega))
    _ ≤ (64*2^(n-7))^k * 2^k :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht) _)
    _ = 2^(k*n) := by
      rw [← mul_pow,Nat.mul_comm k n,pow_mul,show 64*2^(n-7)*2 = 2^n by
        calc
          _ = 2^(n-7)*2^7 := by ring
          _ = 2^n := by rw [← pow_add,Nat.sub_add_cancel (by omega : 7 ≤ n)]]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hkn

end CircuitCount


namespace CircuitCount

def realized (n k : ℕ) (t : List Bool) : Prop :=
  ∃ (l : List Raw) (d : ℕ), (d < n + l.length ∧ legal n l) ∧ l.length ≤ k ∧
    ∀ x : List Bool, x.length = n →
      ((l.foldl step x)[d]?).getD false =
        (t[x.foldl (fun a b => 2*a + cond b 1 0) 0]?).getD false

/-- A finite density bound on *any* collection of easy tables. -/
theorem few_easy_tables (n : ℕ) (hn : 128 ≤ n) (F : Finset (List Bool))
    (hf : ∀ t ∈ F, t.length = 2^n ∧ realized n (2^n/n) t) :
    F.card * 2^((2^n/n)/2) < 2 ^ (2 ^ n) := by
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (table_count n (2^n/n) F ?_))
    (sparse_full n hn)
  intro t ht
  obtain ⟨hl,l,d,hv,hk,hr⟩ := hf t ht
  exact ⟨hl,(l,d),hv,hk,hr⟩

/-- Existence only. The argument does not construct an NP language. -/
theorem hard_table (n : ℕ) (hn : 128 ≤ n) :
    ∃ t : List Bool, t.length = 2^n ∧ ¬ realized n (2^n/n) t := by
  classical
  by_contra h
  let F := (Finset.univ : Finset (Fin (2^n) → Bool)).image List.ofFn
  have hc : F.card = 2^(2^n) := by
    unfold F
    rw [Finset.card_image_of_injective _ List.ofFn_injective]
    simp
  have bound := few_easy_tables n hn F (by
    intro t ht
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp ht
    refine ⟨List.length_ofFn, ?_⟩
    by_contra hno
    exact h ⟨List.ofFn f,List.length_ofFn,hno⟩)
  rw [hc] at bound
  exact (not_le_of_gt bound) (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

end CircuitCount

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R3_H3_R1.H1 := CircuitCount.table_count
