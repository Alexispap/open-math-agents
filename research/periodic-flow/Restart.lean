import Peak
import Bridge

/-!
# Local continuation data suffice

We glue a compatible family of finite classical solutions. At a finite endpoint,
a quantitative restart gives the lower blow-up rate on every late time slice.
This file proves the passage to the maximal interval. It does not construct
local solutions or assume a maximal one.
-/
namespace Restart

open Breakdown NavierStokes FirstRecordBridge InnerProductSpace ContDiff Set Filter Topology
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
open scoped Laplacian

structure Solves (a : Space → Space) (I : Set ℝ)
    (v : Space → ℝ → Space) (p : Space → ℝ → ℝ) : Prop where
  mom : ∀ x, ∀ t ∈ I, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
       Δ (v · t) x - gradient (p · t) x
  div : ∀ x, ∀ t ∈ I, ∇⬝ (v · t) x = 0
  init : ∀ x, v x 0 = a x
  vel : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ I)
  pres : ContDiffOn ℝ ∞ (↿p) (univ ×ˢ I)
  per : ∀ t ∈ I, IsOnePeriodic (v · t)
  pper : ∀ t ∈ I, IsOnePeriodic (p · t)

/-- The fields are indexed by their right endpoint. Values off the
corresponding slab are ignored. One can use zero-mean pressure on overlaps. -/
structure Family (a : Space → Space) where
  ends : Set ℝ
  start : ∃ T ∈ ends, 0 < T
  v : ℝ → Space → ℝ → Space
  p : ℝ → Space → ℝ → ℝ
  local_sol : ∀ T ∈ ends, Solves a (Ico 0 T) (v T) (p T)
  agree : ∀ S ∈ ends, ∀ T ∈ ends, ∀ t ∈ Ico 0 S, t < T →
    (v S · t) = (v T · t) ∧ (p S · t) = (p T · t)
  δ : ℝ
  pos : 0 < δ
  restart : ∀ S ∈ ends, ∀ t ∈ Ico 0 S, ∀ M : ℝ, 1 ≤ M → (∀ x, ‖v S x t‖ ≤ M) →
    ∃ U ∈ ends, t + δ/M^2 ≤ U

variable {a : Space → Space} (F : Family a)
namespace Family

noncomputable def pick (t : ℝ) : ℝ := by
  classical
  exact if h : ∃ S ∈ F.ends, t < S then h.choose else 0
noncomputable def u (x : Space) (t : ℝ) := F.v (F.pick t) x t
noncomputable def q (x : Space) (t : ℝ) := F.p (F.pick t) x t

lemma matches_on {T t : ℝ} (hT : T ∈ F.ends) (ht : t ∈ Ico 0 T) :
    (F.u · t) = (F.v T · t) ∧ (F.q · t) = (F.p T · t) := by
  have hex : ∃ S ∈ F.ends, t < S := ⟨T,hT,ht.2⟩
  have hs : F.pick t ∈ F.ends ∧ t < F.pick t := by
    unfold pick
    rw [dif_pos hex]
    exact hex.choose_spec
  exact F.agree _ hs.1 _ hT t ⟨ht.1, hs.2⟩ ht.2

private lemma regular {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {I : Set ℝ} (hI : I ⊆ Ici 0) {z : Space × ℝ} (hz : z ∈ univ ×ˢ I)
    {T : ℝ} (ht : z.2 < T) {g w : Space → ℝ → V}
    (hc : ContDiffOn ℝ ∞ (↿g) (univ ×ˢ Ico 0 T))
    (he : ∀ t ∈ Ico 0 T, (w · t) = (g · t)) :
    ContDiffWithinAt ℝ ∞ (↿w) (univ ×ˢ I) z := by
  have hmem : z ∈ univ ×ˢ Ico (0 : ℝ) T := ⟨hz.1,hI hz.2,ht⟩
  have hl := (hc z hmem).congr (f₁ := ↿w)
    (fun y hy => congrFun (he y.2 hy.2) y.1) (congrFun (he z.2 hmem.2) z.1)
  apply hl.mono_of_mem_nhdsWithin
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨{y : Space × ℝ | y.2 < T}, (isOpen_lt continuous_snd continuous_const).mem_nhds ht, ?_⟩
  exact fun _ hy => ⟨mem_univ _, hI hy.2.2, hy.1⟩

/-- Smoothness up to the initial time and the right derivative are preserved
on the union of the half-open slabs. -/
theorem glue {I : Set ℝ} (hI : I ⊆ Ici 0)
    (cover : ∀ t ∈ I, ∃ T ∈ F.ends, t < T) : Solves a I F.u F.q where
  mom x t ht := by
    obtain ⟨T,hT,lt⟩ := cover t ht
    have hu := F.matches_on hT (show t ∈ Ico 0 T from ⟨hI ht, lt⟩)
    have he : F.u x =ᶠ[𝓝[Ici 0] t] F.v T x := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds lt)]
        with s hs hlt
      exact congrFun (F.matches_on hT ⟨hs,hlt⟩).1 x
    have hx : F.u x t = F.v T x t := congrFun hu.1 x
    rw [he.derivWithin_eq_of_mem (hI ht), hu.1, hu.2, hx]
    exact (F.local_sol T hT).mom x t ⟨hI ht, lt⟩
  div x t ht := by
    obtain ⟨T,hT,lt⟩ := cover t ht
    have h : t ∈ Ico 0 T := ⟨hI ht, lt⟩
    rw [(F.matches_on hT h).1]
    exact (F.local_sol T hT).div x t h
  init x := by
    obtain ⟨T,hT,hpos⟩ := F.start
    exact (congrFun (F.matches_on hT ⟨le_rfl, hpos⟩).1 x).trans ((F.local_sol T hT).init x)
  vel z hz := by
    obtain ⟨T,hT,lt⟩ := cover z.2 hz.2
    exact regular hI hz lt (F.local_sol T hT).vel (fun _ ht => (F.matches_on hT ht).1)
  pres z hz := by
    obtain ⟨T,hT,lt⟩ := cover z.2 hz.2
    exact regular hI hz lt (F.local_sol T hT).pres (fun _ ht => (F.matches_on hT ht).2)
  per t ht := by
    obtain ⟨T,hT,lt⟩ := cover t ht
    have h : t ∈ Ico 0 T := ⟨hI ht, lt⟩
    rw [(F.matches_on hT h).1]
    exact (F.local_sol T hT).per t h
  pper t ht := by
    obtain ⟨T,hT,lt⟩ := cover t ht
    have h : t ∈ Ico 0 T := ⟨hI ht, lt⟩
    rw [(F.matches_on hT h).2]
    exact (F.local_sol T hT).pper t h

theorem global_of_unbounded_ends (h : ¬ BddAbove F.ends) :
    NavierStokesExistenceAndSmoothnessPeriodic 1 a 0 F.u F.q := by
  have g := F.glue (I := Ici 0) (Subset.refl _) (fun t _ => not_bddAbove_iff.mp h t)
  exact ⟨⟨fun x t ht => by simpa using g.mom x t ht, g.div, g.init, g.vel, g.pres⟩,
    g.per, g.pper⟩

theorem finite_end (h : BddAbove F.ends) :
    0 < sSup F.ends ∧ Solves a (Ico 0 (sSup F.ends)) F.u F.q ∧
    ∀ t ∈ Ico 0 (sSup F.ends), ∀ M : ℝ, 1 ≤ M → (∀ x, ‖F.u x t‖ ≤ M) →
      F.δ ≤ M^2 * (sSup F.ends - t) := by
  obtain ⟨S,hS,hpos⟩ := F.start
  have cover (t : ℝ) (ht : t ∈ Ico 0 (sSup F.ends)) :=
    exists_lt_of_lt_csSup (show F.ends.Nonempty from ⟨S,hS⟩) ht.2
  refine ⟨hpos.trans_le (le_csSup h hS), F.glue Ico_subset_Ici_self cover, ?_⟩
  intro t ht M hm hM
  obtain ⟨A,hA,hlt⟩ := cover t ht
  have ha : t ∈ Ico 0 A := ⟨ht.1,hlt⟩
  obtain ⟨U,hU,hu⟩ := F.restart A hA t ha M hm (fun x => by
    rw [← show F.u x t = F.v A x t from congrFun (F.matches_on hA ha).1 x]
    exact hM x)
  rw [mul_comm]
  apply (div_le_iff₀ (pow_pos (by linarith : 0 < M) 2)).mp
  linarith [le_csSup h hU]

/-- Every finite endpoint yields a classical unbounded trajectory. The
quantitative lower bound is retained for use at record times. -/
theorem witness (ha : InitialVelocityConditionPeriodic a) (h : BddAbove F.ends) :
    ∃ f : Peak.Flow, f.u₀ = a ∧ ∀ t ∈ Ico 0 f.T, ∀ M : ℝ,
      1 ≤ M → (∀ x, ‖f.v x t‖ ≤ M) → F.δ ≤ M^2 * (f.T - t) := by
  obtain ⟨hT,g,rate⟩ := F.finite_end h
  have unb : ∀ M : ℝ, ∃ x, ∃ t ∈ Ico 0 (sSup F.ends), M < ‖F.u x t‖ := by
    intro M
    by_contra! bounded
    let K := max 1 M
    have hk : 1 ≤ K := le_max_left _ _
    have hk' : 0 < K^2 := pow_pos (by linarith : 0 < K) 2
    let t := max 0 (sSup F.ends - F.δ/(2*K^2))
    have ht : t ∈ Ico 0 (sSup F.ends) :=
      ⟨le_max_left _ _, max_lt hT (sub_lt_self _ (div_pos F.pos (by positivity)))⟩
    have lower := rate t ht K hk (fun x => (bounded x t ht).trans (le_max_right _ _))
    have upper : sSup F.ends - t ≤ F.δ/(2*K^2) := by
      linarith [show sSup F.ends - F.δ/(2*K^2) ≤ t from le_max_right _ _]
    have hhalf : F.δ ≤ F.δ/2 := calc
      _ ≤ K^2 * (F.δ/(2*K^2)) := lower.trans (mul_le_mul_of_nonneg_left upper hk'.le)
      _ = _ := by field_simp
    linarith [F.pos]
  exact ⟨⟨a,ha,_,hT,F.u,F.q,⟨g.mom,g.div,g.init,g.vel,g.pres,g.per,g.pper⟩,unb⟩,rfl,rate⟩

end Family

def LocalTheory : Prop :=
  ∀ a : Space → Space, InitialVelocityConditionPeriodic a → Nonempty (Family a)

theorem alternative_of_local (localData : LocalTheory) : Alternative := by
  intro a ha
  obtain ⟨F⟩ := localData a ha
  by_cases hb : BddAbove F.ends
  · obtain ⟨f,heq,_⟩ := F.witness ha hb
    subst a
    exact Or.inr ⟨f.T,f.pos,f.v,f.p,f.eqn,f.unbounded⟩
  · exact Or.inl ⟨F.u,F.q,F.global_of_unbounded_ends hb⟩

/-- Only one local family is needed for the bad datum. -/
theorem flow_of_failure (h : UnitFailure) (localData : LocalTheory) :
    ∃ f : Peak.Flow, ∃ δ > (0 : ℝ), ∀ t ∈ Ico 0 f.T, ∀ M : ℝ,
      1 ≤ M → (∀ x, ‖f.v x t‖ ≤ M) → δ ≤ M^2 * (f.T - t) := by
  obtain ⟨a,ha,hno⟩ := h
  obtain ⟨F⟩ := localData a ha
  have hb : BddAbove F.ends := by
    by_contra hu
    exact hno ⟨F.u,F.q,F.global_of_unbounded_ends hu⟩
  obtain ⟨f,_,rate⟩ := F.witness ha hb
  exact ⟨f,F.δ,F.pos,rate⟩

/-- If H2 survived, a breakdown would have to violate every fixed local
gradient bound C/(T-t) at high first records, even on smaller balls. -/
theorem large_gradient (hb : BreakdownOnTorus) (localData : LocalTheory) (h : H2) :
    ∃ f : Peak.Flow, ∀ B C : ℝ, ∀ K : ℝ, 1 ≤ K →
      ∃ M > B, ∃ t x, Peak.Record f M t x ∧
        ∃ z ∈ Metric.ball x (1/(2*K*M)), C < (f.T-t) * ‖fderiv ℝ (f.v · t) z‖ := by
  obtain ⟨f,δ,hδ,rate⟩ := flow_of_failure (unitFailure hb) localData
  refine ⟨f,?_⟩
  intro B C K hK
  let L := max K (C/δ)
  have hL : K ≤ L := le_max_left _ _
  have hC : C ≤ L*δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  obtain ⟨M,hM,hm,t,x,recM,_,z,hz,hbig⟩ := Peak.steep_record f h (max B 1) L (hK.trans hL)
  have hm1 := (le_max_right B (1:ℝ)).trans hM.le
  have hrate := rate t recM.time M hm1 (fun y =>
    recM.bound y t ⟨recM.time.1, le_rfl⟩)
  have hk : 0 < K := by linarith
  refine ⟨M,lt_of_le_of_lt (le_max_left _ _) hM,t,x,recM,z,?_,?_⟩
  · refine Metric.ball_subset_ball (one_div_le_one_div_of_le (by positivity) ?_) hz
    exact mul_le_mul_of_nonneg_right (by linarith) hm.le
  · calc
      C ≤ L * (M^2 * (f.T-t)) := hC.trans (mul_le_mul_of_nonneg_left hrate (by linarith))
      _ = (f.T-t) * (L*M^2) := by ring
      _ < _ := mul_lt_mul_of_pos_left hbig (sub_pos.mpr recM.time.2)

end Restart

#print axioms Restart.Family.glue
#print axioms Restart.Family.witness
#print axioms Restart.alternative_of_local
#print axioms Restart.flow_of_failure
#print axioms Restart.large_gradient
