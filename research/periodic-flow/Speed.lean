import Consequences

/-!
A quantitative obstruction to blow-up at every prescribed late time.
The first-contact argument adapts the compact-cell argument from the inner
R2 reduction by @Alexispap. We only need the true classical solution up to
its first contact. The chosen mild map need not produce a classical solution.
-/
namespace Speed
open Breakdown NavierStokes Restart Set LocalSlab
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

variable {a : Space → Space} {v : Velocity} {p : LocalSlab.Pressure} {S M C : ℝ}

/-- A first contact with level 3M, whenever the initial speed is at most M. -/
private lemma contact (g : Solves a (Ico 0 S) v p) (hM : 0 < M) (small : ∀ x, ‖a x‖ ≤ M)
    {s : ℝ} (hs : s ∈ Ico 0 S) {w : Space} (large : 3*M < ‖v w s‖) :
    ∃ t ∈ Ioc 0 s, (∃ x, 3*M ≤ ‖v x t‖) ∧ ∀ x, ∀ r ∈ Icc 0 t, ‖v x r‖ ≤ 3*M := by
  let K := {z : Space | ∀ i : Fin 3, z i ∈ Icc (0:ℝ) 1}
  let A := K ×ˢ Icc 0 s
  let F : Space × ℝ → ℝ := fun z => ‖v z.1 z.2‖
  have hc : IsCompact A := compact_cell.prod isCompact_Icc
  have hf : ContinuousOn F A := g.vel.continuousOn.norm.mono fun _ hz =>
    ⟨mem_univ _,Icc_subset_Ico_right hs.2 hz.2⟩
  have closed : IsCompact (A ∩ F ⁻¹' Ici (3*M)) := hc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hc.isClosed isClosed_Ici) inter_subset_left
  obtain ⟨y,hy,he⟩ := cell_rep (g.per s hs) w
  have hw : (y,s) ∈ A ∩ F ⁻¹' Ici (3*M) :=
    ⟨⟨hy,hs.1,le_rfl⟩,large.le.trans_eq (congrArg norm he.symm)⟩
  obtain ⟨⟨x,t⟩,⟨⟨_,ht⟩,hh⟩,first⟩ :=
    closed.exists_isMinOn (f := Prod.snd) ⟨_,hw⟩ continuous_snd.continuousOn
  change t ∈ Icc 0 s at ht
  change 3*M ≤ ‖v x t‖ at hh
  have start (z) : ‖v z 0‖ < 3*M := by rw [g.init]; linarith [small z]
  have pos : 0 < t := ht.1.lt_of_ne (by intro h; rw [← h] at hh; exact (start x).not_ge hh)
  have past (z) (r) (hr : r ∈ Ico 0 t) : ‖v z r‖ < 3*M := by
    obtain ⟨b,hb,hb'⟩ := cell_rep (g.per r ⟨hr.1,hr.2.trans_le ht.2 |>.trans hs.2⟩) z
    by_contra! h
    have mem : (b,r) ∈ A ∩ F ⁻¹' Ici (3*M) :=
      ⟨⟨hb,hr.1,hr.2.le.trans ht.2⟩,h.trans_eq (congrArg norm hb'.symm)⟩
    exact hr.2.not_ge (first mem)
  refine ⟨t,⟨pos,ht.2⟩,⟨x,hh⟩,?_⟩
  intro z r hr
  rcases hr.2.eq_or_lt with rfl | lt
  · have line : ContinuousOn (fun u => ‖v z u‖) (Icc 0 r) :=
      g.vel.continuousOn.norm.comp (f := fun u : ℝ => (z,u))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hu => ⟨mem_univ _,Icc_subset_Ico_right (ht.2.trans_lt hs.2) hu⟩)
    by_contra! h
    obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc pos.le line
      (show 3*M ∈ Icc (‖v z 0‖) (‖v z r‖) from ⟨(start z).le,h.le⟩)
    have hlt : u < r := hu.2.lt_of_ne (by intro e; subst u; exact h.ne hu'.symm)
    exact (past z u ⟨hu.1,hlt⟩).ne hu'
  · exact (past z r ⟨hr.1,lt⟩).le

/-- A speed above 3M requires more than the displayed time to develop. -/
theorem delay (hc : 0 < C) (hC : SpatialBound C) (g : Solves a (Ico 0 S) v p)
    (hM : 1 ≤ M) (small : ∀ x, ‖a x‖ ≤ M) {s : ℝ} (hs : s ∈ Ico 0 S)
    {w : Space} (large : 3*M < ‖v w s‖) : lifespan C (2*M) < s := by
  have hm : 0 < M := zero_lt_one.trans_le hM
  obtain ⟨t,ht,⟨x,hx⟩,bound⟩ := contact g hm small hs large
  have hts := ht.2.trans_lt hs.2
  obtain ⟨u,hu,_⟩ := realize g hts (show 0 < 3*M by positivity) bound
  have hnorm : ‖u‖ ≤ 2*(2*M) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr ?_
    rintro ⟨z,r⟩
    rw [hu]
    linarith [bound z r r.2]
  by_contra! h
  have ha := initial g (ht.1.trans hts)
  have hc' := contraction actual ha hc hC (show 0 < 2*M by positivity) ht.1
    (ht.2.trans h) hnorm (w := 0) (by rw [norm_zero]; positivity)
  rw [FirstRecord.represents g t ⟨ht.1,hts⟩ u hu,sub_zero] at hc'
  have hu' := u.norm_coe_le_norm (x,⟨t,ht.1.le,le_rfl⟩)
  rw [hu] at hu'
  linarith [actual.free a ha t ht.1 M hM small, norm_sub_norm_le u (actual.P a t 0)]

theorem universal (hc : 0 < C) (hC : SpatialBound C) (f : Peak.Flow)
    (M : ℝ) (hM : 1 ≤ M) (t : ℝ) (ht : t ∈ Ico 0 f.T)
    (late : (f.T-t)*M^2 ≤ (1/(32*C))^2) : ∃ x, M < ‖f.v x t‖ := by
  have g : Solves f.u₀ (Ico 0 f.T) f.v f.p :=
    ⟨f.eqn.1,f.eqn.2.1,f.eqn.2.2.1,f.eqn.2.2.2.1,f.eqn.2.2.2.2.1,
      f.eqn.2.2.2.2.2.1,f.eqn.2.2.2.2.2.2⟩
  obtain ⟨K,hK⟩ := LocalSlab.bounded_slab g ht
  obtain ⟨w,s,hs,high⟩ := f.unbounded (max K (3*M))
  have ts : t < s := lt_of_not_ge fun h =>
    high.not_ge ((hK w s ⟨hs.1,h⟩).trans (le_max_left _ _))
  by_contra! small
  have large : 3*M < ‖f.v w (t+(s-t))‖ := by
    rw [add_sub_cancel]; exact (le_max_right _ _).trans_lt high
  have move := (translate (gauge g) ht).1
  have gap := delay hc hC move hM small (s := s-t) ⟨sub_nonneg.mpr ts.le,sub_lt_sub_right hs.2 t⟩
    (w := w) large
  have hm : 0 < M := zero_lt_one.trans_le hM
  have he : lifespan C (2*M) = (1/(32*C))^2 / M^2 := by
    unfold lifespan
    field_simp
    ring
  rw [he] at gap
  exact ((le_div_iff₀ (by positivity : 0 < M^2)).mpr late).not_gt
    (gap.trans (sub_lt_sub_right hs.2 t))

theorem lower (f : Peak.Flow) : ∃ d > (0:ℝ), ∀ M : ℝ, 1 ≤ M → ∀ t ∈ Ico 0 f.T,
    (f.T-t)*M^2 ≤ d → ∃ x, M < ‖f.v x t‖ := by
  obtain ⟨C,hc,hC⟩ := positive_spatial
  exact ⟨(1/(32*C))^2,by positivity,universal hc hC f⟩

end Speed
#print axioms Speed.delay
#print axioms Speed.universal
#print axioms Speed.lower
