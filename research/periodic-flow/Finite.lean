import Consequences

/-!
# An exact finite-interval target for the first-record counterexample

Fix one datum and one finite time budget. Different levels may be reached
on different smooth solutions with those data. No uniform existence time,
compatibility information, singular solution, or pressure gauge is required
as input. The quantifier over levels is essential.
-/
namespace FiniteWitness
open Breakdown NavierStokes Restart Set Filter Topology LocalSlab
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
open scoped ContDiff

def Peaks : Prop :=
  ∃ a : Space → Space, InitialVelocityConditionPeriodic a ∧
  ∃ B > (0:ℝ), ∀ n : ℕ, ∃ S ∈ Ioc (0:ℝ) B, ∃ v p, Solves a (Ico 0 S) v p ∧
    (∃ K : ℝ, ∀ z, ∀ s ∈ Ico 0 S, ‖v z s‖ ≤ K) ∧ ∃ x, ∃ t ∈ Ico 0 S, (n : ℝ) < ‖v x t‖

/-- Only use bounded closed subintervals of the putative counterexample. -/
theorem finite_of_failure (h : ¬ H2) : Peaks := by
  obtain ⟨f⟩ := FirstRecord.not_h2_iff_unbounded.mp h
  refine ⟨f.u₀,f.init,f.T,f.pos,fun n => ?_⟩
  obtain ⟨x,t,ht,hx⟩ := f.unbounded n
  let S := (t+f.T)/2
  have hs : t < S := by unfold S; linarith [ht.2]
  have hS : S < f.T := by unfold S; linarith [ht.2]
  have hi : Ico (0:ℝ) S ⊆ Ico 0 f.T := Ico_subset_Ico_right hS.le
  obtain ⟨K,hK⟩ := Heat.bounded_slab (Slab.ofFlow f) (t := S) ⟨ht.1.trans hs.le,hS⟩
  refine ⟨S,⟨ht.1.trans_lt hs,hS.le⟩,f.v,f.p,?_,
    ⟨K,fun z s h => hK z s ⟨h.1,h.2.le⟩⟩,x,t,⟨ht.1,hs⟩,hx⟩
  exact ⟨fun z u hu => f.eqn.1 z u (hi hu), fun z u hu => f.eqn.2.1 z u (hi hu),
    f.eqn.2.2.1,f.eqn.2.2.2.1.mono (prod_mono_right hi),
    f.eqn.2.2.2.2.1.mono (prod_mono_right hi),
    fun u hu => f.eqn.2.2.2.2.2.1 u (hi hu),fun u hu => f.eqn.2.2.2.2.2.2 u (hi hu)⟩

private lemma regular {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T S : ℝ} {z : Space × ℝ} (hz : z ∈ univ ×ˢ Ico 0 T)
    (ht : z.2 < S) {g w : Space → ℝ → V}
    (hc : ContDiffOn ℝ ∞ (↿g) (univ ×ˢ Ico 0 S))
    (he : ∀ t ∈ Ico 0 S, t < T → (w · t) = (g · t)) :
    ContDiffWithinAt ℝ ∞ (↿w) (univ ×ˢ Ico 0 T) z := by
  have hz' : z ∈ univ ×ˢ Ico (0:ℝ) (min S T) := ⟨hz.1,hz.2.1,lt_min ht hz.2.2⟩
  have hf : ContDiffOn ℝ ∞ (↿g) (univ ×ˢ Ico (0:ℝ) (min S T)) :=
    hc.mono fun _ hy => ⟨hy.1,hy.2.1,lt_of_lt_of_le hy.2.2 (min_le_left _ _)⟩
  have h := (hf z hz').congr (f₁ := ↿w)
    (fun y hy => congrFun (he y.2 ⟨hy.2.1,(lt_min_iff.mp hy.2.2).1⟩ (lt_min_iff.mp hy.2.2).2) y.1)
    (congrFun (he z.2 ⟨hz.2.1,ht⟩ hz.2.2) z.1)
  apply h.mono_of_mem_nhdsWithin
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨{y : Space × ℝ | y.2 < S},(isOpen_lt continuous_snd continuous_const).mem_nhds ht,
      fun y hy => ⟨hy.2.1,hy.2.2.1,lt_min hy.1 hy.2.2.2⟩⟩

theorem failure_of_finite (h : Peaks) : ¬ H2 := by
  classical
  obtain ⟨a,ha,B,_,all⟩ := h
  choose S hs v p g _bounded x t ht hx using all
  let T := sSup (range S)
  have bd : BddAbove (range S) :=
    ⟨B,by rintro _ ⟨n,rfl⟩; exact (hs n).2⟩
  have upper (n : ℕ) : S n ≤ T := le_csSup bd (mem_range_self n)
  have pos : 0 < T := (hs 0).1.trans_le (upper 0)
  have cover (s : ℝ) (h : s < T) : ∃ n, s < S n := by
    obtain ⟨r,⟨n,rfl⟩,hr⟩ := exists_lt_of_lt_csSup (range_nonempty S) h
    exact ⟨n,hr⟩
  let pick (s : ℝ) := if h : s < T then (cover s h).choose else 0
  have hp (s : ℝ) (h : s < T) : s < S (pick s) := by
    simp only [pick,dif_pos h]
    exact (cover s h).choose_spec
  let q (n : ℕ) (z : Space) (s : ℝ) := p n z s - p n 0 s
  have gauge' (n : ℕ) : Gauged a (S n) (v n) (q n) := gauge (g n)
  let u (z : Space) (s : ℝ) := v (pick s) z s
  let w (z : Space) (s : ℝ) := q (pick s) z s
  have match' (n) (s) (h : s ∈ Ico 0 (S n)) :
      (u · s) = (v n · s) ∧ (w · s) = (q n · s) :=
    agree (v := v (pick s)) (p := q (pick s)) FirstRecord.unique_classical (gauge' (pick s)) (gauge' n)
      ⟨h.1,hp s (h.2.trans_le (upper n))⟩ h.2
  have sol : Solves a (Ico 0 T) u w := by
    constructor
    · intro z s hi
      let n := pick s
      have hh : s ∈ Ico 0 (S n) := ⟨hi.1,hp s hi.2⟩
      have he : u z =ᶠ[𝓝[Ici 0] s] v n z := by
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hh.2)]
          with r hr hlt
        exact congrFun (match' n r ⟨hr,hlt⟩).1 z
      rw [he.derivWithin_eq_of_mem hi.1]
      exact (gauge' n).1.mom z s hh
    · exact fun z s hi => (g (pick s)).div z s ⟨hi.1,hp s hi.2⟩
    · exact (g (pick 0)).init
    · exact fun z hz => regular hz (hp z.2 hz.2.2) (g (pick z.2)).vel
        (fun s hi _ => (match' _ s hi).1)
    · exact fun z hz => regular hz (hp z.2 hz.2.2) (gauge' (pick z.2)).1.pres
        (fun s hi _ => (match' _ s hi).2)
    · exact fun s hi => (g (pick s)).per s ⟨hi.1,hp s hi.2⟩
    · exact fun s hi => (gauge' (pick s)).1.pper s ⟨hi.1,hp s hi.2⟩
  apply FirstRecord.not_h2_iff_unbounded.mpr
  refine ⟨⟨a,ha,T,pos,u,w,⟨sol.mom,sol.div,sol.init,sol.vel,sol.pres,sol.per,sol.pper⟩,?_⟩⟩
  intro K
  obtain ⟨n,hn⟩ := exists_nat_gt K
  refine ⟨x n,t n,⟨(ht n).1,(ht n).2.trans_le (upper n)⟩,?_⟩
  rw [show u (x n) (t n) = v n (x n) (t n) from congrFun (match' n _ (ht n)).1 _]
  exact hn.trans (hx n)

theorem exact : ¬ H2 ↔ Peaks := ⟨finite_of_failure, failure_of_finite⟩
end FiniteWitness

#print FiniteWitness.Peaks
#check FiniteWitness.exact
#print axioms FiniteWitness.exact
#print axioms FiniteWitness.finite_of_failure
#print axioms FiniteWitness.failure_of_finite
