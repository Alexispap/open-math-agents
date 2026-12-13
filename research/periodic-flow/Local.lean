import Restart

/-!
# Classical restart from a short slab and velocity uniqueness

This file uses no maximal-interval or continuation hypothesis. It constructs
the compatible family required in Restart.lean. Pressure is fixed to vanish
at the spatial origin. The local existence and velocity uniqueness inputs
are explicit below.

Credit: @Alexispap (AI-assisted).
-/

namespace LocalSlab

open Breakdown NavierStokes Restart InnerProductSpace ContDiff Set Filter Topology
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
open scoped Laplacian

abbrev Velocity := Space → ℝ → Space
abbrev Pressure := Space → ℝ → ℝ

def Unique : Prop :=
  ∀ {a : Space → Space} {S T : ℝ} {v w : Velocity} {p q : Pressure},
    Solves a (Ico 0 S) v p → Solves a (Ico 0 T) w q →
    ∀ t ∈ Ico 0 S, t < T → (v · t) = (w · t)

def Short : Prop :=
  ∃ δ > (0 : ℝ), ∀ (a : Space → Space), InitialVelocityConditionPeriodic a →
    ∀ M : ℝ, 1 ≤ M → (∀ x, ‖a x‖ ≤ M) → ∃ v p, Solves a (Ico 0 (δ/M^2)) v p

def Gauged (a : Space → Space) (S : ℝ) (v : Velocity) (p : Pressure) : Prop :=
  Solves a (Ico 0 S) v p ∧ ∀ t ∈ Ico 0 S, p 0 t = 0

variable {a : Space → Space} {S T t : ℝ} {v w : Velocity} {p q : Pressure}

lemma gauge (g : Solves a (Ico 0 S) v p) :
    Gauged a S v (fun x t => p x t - p 0 t) := by
  refine ⟨⟨?_, g.div, g.init, g.vel, ?_, g.per, ?_⟩, fun _ _ => sub_self _⟩
  · intro x s hs
    simpa only [gradient, fderiv_sub_const] using g.mom x s hs
  · have hc : ContDiffOn ℝ ∞ (fun z : Space × ℝ => p 0 z.2) (univ ×ˢ Ico 0 S) :=
      g.pres.comp (contDiff_const.prodMk contDiff_snd).contDiffOn
        (fun _ hz => ⟨mem_univ _, hz.2⟩)
    exact g.pres.sub hc
  · intro s hs x i
    exact congrArg (· - p 0 s) (g.pper s hs x i)

lemma slice {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u : Space → ℝ → V} (hu : ContDiffOn ℝ ∞ (↿u) (univ ×ˢ Ico 0 S))
    (ht : t ∈ Ico 0 S) : ContDiff ℝ ∞ (u · t) := by
  apply contDiffOn_univ.mp
  exact hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨mem_univ _,ht⟩)

lemma agree (uniq : Unique) (g : Gauged a S v p) (h : Gauged a T w q)
    (ht : t ∈ Ico 0 S) (ht' : t < T) :
    (v · t) = (w · t) ∧ (p · t) = (q · t) := by
  have he := uniq g.1 h.1 t ht ht'
  have hu : t ∈ Ico 0 T := ⟨ht.1,ht'⟩
  have hp := (slice g.1.pres ht).differentiable (by simp)
  have hq := (slice h.1.pres hu).differentiable (by simp)
  have hz : ∀ x, fderiv ℝ (fun y => p y t - q y t) x = 0 := by
    intro x
    have hc : v x =ᶠ[𝓝[Ici 0] t] w x := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht')] with s hs h₁ h₂
      exact congrFun (uniq g.1 h.1 s ⟨hs,h₁⟩ h₂) x
    have hm := g.1.mom x t ht
    rw [hc.derivWithin_eq_of_mem ht.1, he, show v x t = w x t from congrFun he x] at hm
    have hg : gradient (p · t) x = gradient (q · t) x :=
      sub_right_inj.mp (hm.symm.trans (h.1.mom x t hu))
    rw [fderiv_fun_sub (hp x) (hq x), sub_eq_zero]
    exact (InnerProductSpace.toDual ℝ Space).symm.injective hg
  refine ⟨he,?_⟩
  funext x
  have e := is_const_of_fderiv_eq_zero (hp.sub hq) hz x 0
  change p x t - q x t = p 0 t - q 0 t at e
  rw [g.2 t ht,h.2 t hu,sub_self] at e
  exact sub_eq_zero.mp e

lemma time_deriv (g : Solves a (Ico 0 S) v p) (x : Space) (ht : t ∈ Ico 0 S) :
    HasDerivWithinAt (v x) (derivWithin (v x) (Ici 0) t) (Ici 0) t := by
  have h : ContDiffOn ℝ ∞ (v x) (Ico 0 S) :=
    g.vel.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ h => ⟨mem_univ _,h⟩)
  apply DifferentiableWithinAt.hasDerivWithinAt
  apply (h.differentiableOn (by simp) _ ht).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht.2)]
    with s hs hlt
  exact ⟨hs,hlt⟩

lemma translate (g : Gauged a S v p) (ht : t ∈ Ico 0 S) :
    Gauged (v · t) (S-t) (fun x s => v x (t+s)) (fun x s => p x (t+s)) := by
  have shift (s) (hs : s ∈ Ico 0 (S-t)) : t+s ∈ Ico 0 S :=
    ⟨add_nonneg ht.1 hs.1, by linarith [hs.2]⟩
  refine ⟨⟨?_,fun x s hs => g.1.div x _ (shift s hs),fun _ => by simp,?_,?_,
    fun s hs => g.1.per _ (shift s hs),fun s hs => g.1.pper _ (shift s hs)⟩,
    fun s hs => g.2 _ (shift s hs)⟩
  · intro x s hs
    have h₁ : HasDerivWithinAt (fun u => t + u) 1 (Ici 0) s :=
      (hasDerivWithinAt_id s (Ici 0)).const_add t
    have h₂ := (time_deriv g.1 x (shift s hs)).scomp s h₁ (fun _ hu => add_nonneg ht.1 hu)
    have h₃ : derivWithin (fun u => v x (t+u)) (Ici 0) s =
        derivWithin (v x) (Ici 0) (t+s) := by
      simpa only [Function.comp_def, one_smul] using h₂.derivWithin (uniqueDiffOn_Ici 0 s hs.1)
    rw [h₃]
    exact g.1.mom x _ (shift s hs)
  · exact g.1.vel.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn
      (fun z hz => ⟨hz.1,shift _ hz.2⟩)
  · exact g.1.pres.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn
      (fun z hz => ⟨hz.1,shift _ hz.2⟩)


/-- The switch is made at the old endpoint S, strictly inside the domain
of the solution which started at t. Thus smoothness at the switch uses
agreement on an open overlap, not matching infinitely many derivatives. -/
noncomputable def patch {V : Type} (S t : ℝ) (u u' : Space → ℝ → V) (x : Space) (s : ℝ) :=
  if s < S then u x s else u' x (s-t)

lemma patch_left {V : Type} {u u' : Space → ℝ → V} {s : ℝ}
    (hs : s < S) : (patch S t u u' · s) = (u · s) := by
  funext x
  exact if_pos hs

lemma patch_right {V : Type} {u u' : Space → ℝ → V} {s : ℝ}
    (he : ∀ r ∈ Ioo t S, (u · r) = (u' · (r-t))) (hs : t < s) :
    (patch S t u u' · s) = (u' · (s-t)) := by
  funext x
  by_cases h : s < S
  · exact (if_pos h).trans (congrFun (he s ⟨hs,h⟩) x)
  · exact if_neg h

lemma smooth_patch {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {u u' : Space → ℝ → V} (ht : t < S)
    (hu : ContDiffOn ℝ ∞ (↿u) (univ ×ˢ Ico 0 S))
    (hu' : ContDiffOn ℝ ∞ (↿u') (univ ×ˢ Ico 0 T))
    (he : ∀ r ∈ Ioo t S, (u · r) = (u' · (r-t))) :
    ContDiffOn ℝ ∞ (↿(patch S t u u')) (univ ×ˢ Ico 0 (t+T)) := by
  intro z hz
  by_cases h : z.2 < S
  · have hc := (hu z ⟨hz.1,hz.2.1,h⟩).congr (f₁ := ↿(patch S t u u'))
      (fun _ hw => congrFun (patch_left hw.2.2) _) (congrFun (patch_left h) _)
    apply hc.mono_of_mem_nhdsWithin
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨{w : Space × ℝ | w.2 < S}, (isOpen_lt continuous_snd continuous_const).mem_nhds h, ?_⟩
    exact fun _ hw => ⟨hw.2.1,hw.2.2.1,hw.1⟩
  have ht' := ht.trans_le (le_of_not_gt h)
  have hc : ContDiffOn ℝ ∞ (fun w : Space × ℝ => u' w.1 (w.2-t)) (univ ×ˢ Ioo t (t+T)) :=
    hu'.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contDiffOn
      (fun w hw => ⟨hw.1,sub_nonneg.mpr hw.2.1.le, by linarith [hw.2.2]⟩)
  have H := (hc z ⟨hz.1,ht',hz.2.2⟩).congr (f₁ := ↿(patch S t u u'))
    (fun _ hw => congrFun (patch_right he hw.2.1) _) (congrFun (patch_right he ht') _)
  apply H.mono_of_mem_nhdsWithin
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨{w : Space × ℝ | t < w.2}, (isOpen_lt continuous_const continuous_snd).mem_nhds ht', ?_⟩
  exact fun _ hw => ⟨hw.2.1,hw.1,hw.2.2.2⟩

theorem extend (uniq : Unique) (g : Gauged a S v p) (ht : t ∈ Ico 0 S) (hT : S < t+T)
    (h : Gauged (v · t) T w q) :
    Gauged a (t+T) (patch S t v w) (patch S t p q) := by
  have he (r : ℝ) (hr : r ∈ Ioo t S) :
      (v · r) = (w · (r-t)) ∧ (p · r) = (q · (r-t)) := by
    have hu := agree uniq (translate g ht) h (t := r-t)
      ⟨sub_nonneg.mpr hr.1.le,sub_lt_sub_right hr.2 _⟩ (by linarith [hr.2])
    simpa only [add_sub_cancel] using hu
  have hv := fun r hr => (he r hr).1
  have hp := fun r hr => (he r hr).2
  have cases' (s : ℝ) (hs : s ∈ Ico 0 (t+T)) :
      s ∈ Ico 0 S ∨ (t < s ∧ s-t ∈ Ico 0 T) := by
    rcases lt_or_ge s S with H | H
    · exact Or.inl ⟨hs.1,H⟩
    · have hst := ht.2.trans_le H
      exact Or.inr ⟨hst,sub_nonneg.mpr hst.le,by linarith [hs.2]⟩
  refine ⟨⟨?_,?_,?_,smooth_patch ht.2 g.1.vel h.1.vel hv,
    smooth_patch ht.2 g.1.pres h.1.pres hp,?_,?_⟩,?_⟩
  · intro x s hs
    rcases cases' s hs with h₁ | ⟨hlt,h₂⟩
    · have heq : patch S t v w x =ᶠ[𝓝[Ici 0] s] v x := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h₁.2)] with u hu
        exact if_pos hu
      rw [heq.derivWithin_eq_of_mem hs.1, patch_left h₁.2, patch_left h₁.2,
        show patch S t v w x s = v x s from if_pos h₁.2]
      exact g.1.mom x s h₁
    · have heq : patch S t v w x =ᶠ[𝓝[Ici 0] s] (fun u => w x (u-t)) := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hlt)] with u hu
        exact congrFun (patch_right hv hu) x
      have hw : HasDerivAt (w x) (derivWithin (w x) (Ici 0) (s-t)) (s-t) :=
        (time_deriv h.1 x h₂).hasDerivAt (Ici_mem_nhds (sub_pos.mpr hlt))
      have hd : derivWithin (fun u => w x (u-t)) (Ici 0) s =
          derivWithin (w x) (Ici 0) (s-t) := by
        rw [derivWithin_of_mem_nhds (Ici_mem_nhds (ht.1.trans_lt hlt))]
        simpa only [Function.comp_def,one_smul] using (hw.scomp s ((hasDerivAt_id s).sub_const t)).deriv
      rw [heq.derivWithin_eq_of_mem hs.1,hd,patch_right hv hlt, patch_right hp hlt,
        show patch S t v w x s = w x (s-t) from congrFun (patch_right hv hlt) x]
      exact h.1.mom x _ h₂
  · intro x s hs
    rcases cases' s hs with h₁ | ⟨hlt,h₂⟩
    · rw [patch_left h₁.2]
      exact g.1.div x s h₁
    · rw [patch_right hv hlt]
      exact h.1.div x _ h₂
  · intro x
    exact (if_pos (ht.1.trans_lt ht.2)).trans (g.1.init x)
  · intro s hs
    rcases cases' s hs with h₁ | ⟨hlt,h₂⟩
    · rw [patch_left h₁.2]
      exact g.1.per s h₁
    · rw [patch_right hv hlt]
      exact h.1.per _ h₂
  · intro s hs
    rcases cases' s hs with h₁ | ⟨hlt,h₂⟩
    · rw [patch_left h₁.2]
      exact g.1.pper s h₁
    · rw [patch_right hp hlt]
      exact h.1.pper _ h₂
  · intro s hs
    rcases cases' s hs with h₁ | ⟨hlt,h₂⟩
    · exact (if_pos h₁.2).trans (g.2 s h₁)
    · exact (congrFun (patch_right hp hlt) 0).trans (h.2 _ h₂)

lemma bounded_datum (ha : InitialVelocityConditionPeriodic a) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x, ‖a x‖ ≤ M := by
  obtain ⟨K,hK⟩ := compact_cell.bddAbove_image ha.smooth.continuous.norm.continuousOn
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro x
  obtain ⟨y,hy,he⟩ := cell_rep ha.isOnePeriodic x
  rw [← he]
  exact le_trans (hK (mem_image_of_mem _ hy)) (le_max_right _ _)

/-- Construct the entire compatible family from single short solutions.
Only velocity uniqueness is assumed. The pressure comparison is proved. -/
theorem localTheory (short : Short) (uniq : Unique) : LocalTheory := by
  obtain ⟨δ,hδ,make⟩ := short
  intro a ha
  let ends := {S : ℝ | ∃ v p, Gauged a S v p}
  have start : ∃ T ∈ ends, 0 < T := by
    obtain ⟨M,hm,hM⟩ := bounded_datum ha
    obtain ⟨v,p,H⟩ := make a ha M hm hM
    have hpos : 0 < M := by linarith
    exact ⟨δ/M^2, ⟨v, _, gauge H⟩, by positivity⟩
  have sel (S : ℝ) : ∃ v p, S ∈ ends → Gauged a S v p := by
    by_cases h : S ∈ ends
    · obtain ⟨v,p,hp⟩ := h
      exact ⟨v,p,fun _ => hp⟩
    · exact ⟨0,0,fun h' => (h h').elim⟩
  choose v p hp using sel
  refine ⟨⟨ends,start,v,p,fun S h => (hp S h).1,
    fun S hS T hT s hs hs' => agree uniq (hp S hS) (hp T hT) hs hs',δ,hδ,?_⟩⟩
  intro S hS t ht M hm hM
  rcases le_or_gt (t+δ/M^2) S with h | h
  · exact ⟨S,hS,h⟩
  have hg := hp S hS
  have hb : InitialVelocityConditionPeriodic (v S · t) :=
    ⟨⟨fun x => hg.1.div x t ht, slice hg.1.vel ht⟩,hg.1.per t ht⟩
  obtain ⟨w,q,G⟩ := make _ hb _ hm hM
  exact ⟨t+δ/M^2,⟨_,_,extend uniq hg ht h (gauge G)⟩,le_rfl⟩

#print axioms agree
#print axioms translate
#print axioms extend
#print axioms localTheory
end LocalSlab
