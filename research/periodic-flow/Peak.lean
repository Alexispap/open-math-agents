import H2Inputs

/-!
# A single-trajectory obstruction to the first-record hypothesis

An unbounded classical periodic solution together with H2 would force a drop
of more than half the record speed within an arbitrarily small fraction of
the record length 1/M. It would also force arbitrarily large spatial
derivatives relative to M² on those same small balls. The arguments below
use neither H1 nor H3. Existence of the unbounded trajectory is not asserted.

Credit: @Alexispap (AI-assisted).
-/

namespace Peak

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff Metric
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
open scoped Laplacian
local notation "E" => EuclideanSpace ℝ (Fin 3)

/-- One unbounded solution with exactly the hypotheses used in H2. -/
structure Flow where
  u₀ : E → E
  init : InitialVelocityConditionPeriodic u₀
  T : ℝ
  pos : 0 < T
  v : E → ℝ → E
  p : E → ℝ → ℝ
  eqn : (∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))
  unbounded : ∀ M : ℝ, ∃ x, ∃ s ∈ Ico 0 T, M < ‖v x s‖

/-- A late first record, including the point attaining it. -/
structure Record (f : Flow) (M t : ℝ) (x : E) : Prop where
  time : t ∈ Ico 0 f.T
  late : f.T/2 < t
  past : ∀ y, ∀ s ∈ Ico 0 t, ‖f.v y s‖ < M
  at_peak : ‖f.v x t‖ = M
  bound : ∀ y, ∀ s ∈ Icc 0 t, ‖f.v y s‖ ≤ M

private lemma slice (f : Flow) (t : ℝ) (ht : t ∈ Ico 0 f.T) :
    Differentiable ℝ (f.v · t) := by
  have hc : ContDiffOn ℝ ∞ (fun x : E => f.v x t) univ :=
    f.eqn.2.2.2.1.comp (f := fun x => (x,t))
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ _ => ⟨mem_univ _, ht⟩)
  exact (contDiffOn_univ.mp hc).differentiable (by simp)

private lemma small_ball {M K : ℝ} (x : E) (hm : 0 < M) (hk : 1 ≤ K) :
    ball x (1/(2*K*M)) ⊆ ball x (1/M) := by
  refine ball_subset_ball (one_div_le_one_div_of_le hm ?_)
  exact le_mul_of_one_le_left hm.le (by linarith)

private lemma flat_mass {w : E → E} (hw : Continuous w) {x : E} {M K : ℝ}
    (hM : 0 < M) (hK : 1 ≤ K)
    (hhalf : ∀ y ∈ ball x (1/(2*K*M)), M/2 ≤ ‖w y‖) :
    volume.real (ball (0 : E) 1) * (1 / (4*K))^3 ≤
      ∫ y in ball x (1/M), ‖w y‖^3 := by
  have hk : 0 < K := by linarith
  let r := 1/(2*K*M)
  have hr : 0 < r := by dsimp [r]; positivity
  have hsub : ball x r ⊆ ball x (1/M) := small_ball x hM hK
  have hi : IntegrableOn (fun y => ‖w y‖^3) (ball x (1/M)) volume :=
    ((hw.norm.pow 3).continuousOn.integrableOn_compact
      (isCompact_closedBall x (1/M))).mono_set ball_subset_closedBall
  have hv : volume.real (ball x r) = r^3 * volume.real (ball (0 : E) 1) := by
    simp only [Measure.real_def, Measure.addHaar_ball volume x hr.le,
      finrank_euclideanSpace, Fintype.card_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ r^3)]
  calc
    _ = ∫ _y in ball x r, (M/2)^3 := by
      rw [setIntegral_const, smul_eq_mul, hv]
      dsimp [r]
      field_simp
      ring
    _ ≤ ∫ y in ball x r, ‖w y‖^3 := by
      exact setIntegral_mono_on (integrableOn_const measure_ball_ne_top) (hi.mono_set hsub)
        measurableSet_ball (fun y hy => pow_le_pow_left₀ (by positivity) (hhalf y hy) _)
    _ ≤ _ := setIntegral_mono_set hi
      (Filter.Eventually.of_forall (fun _ => by dsimp; positivity))
      (Filter.Eventually.of_forall (fun _ h => hsub h))

/-- The dropped speed and large derivative occur within the same small ball.
They need not occur at the same point. -/
theorem steep_record (f : Flow) (h : H2) (B K : ℝ) (hK : 1 ≤ K) :
    ∃ M > B, 0 < M ∧ ∃ t x, Record f M t x ∧
      (∃ y ∈ ball x (1/(2*K*M)), ‖f.v y t‖ < M/2) ∧
      (∃ z ∈ ball x (1/(2*K*M)), K*M^2 < ‖fderiv ℝ (f.v · t) z‖) := by
  have hv := f.eqn.2.2.2.1
  have hper := f.eqn.2.2.2.2.2.1
  have hne : ({z : E | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set E).Nonempty := by
    refine ⟨0,fun i => ?_⟩
    change (0 : ℝ) ∈ Icc 0 1
    exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨b,hrecord⟩ := first_record compact_cell hne f.pos
    (fun z => ‖f.v z.1 z.2‖) hv.continuousOn.norm (by
      intro t ht x
      obtain ⟨y,hy,he⟩ := cell_rep (hper t ht) x
      exact ⟨y,hy,congrArg norm he⟩) f.unbounded
  have hvol : 0 < volume.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num : (0 : ℝ) < 1)).ne'
      measure_ball_ne_top
  have hk : 0 < K := by linarith
  let ε := volume.real (ball (0 : E) 1) * (1 / (4*K))^3
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨M,hM,hsmall⟩ := h f.u₀ f.init f.T f.pos f.v f.p f.eqn ε hε (max (max B 0) b)
  have hM' := lt_of_le_of_lt (le_max_left _ _) hM
  have hm := lt_of_le_of_lt (le_max_right _ _) hM'
  obtain ⟨t,ht,hlate,he,hx,hb⟩ := hrecord M (lt_of_le_of_lt (le_max_right _ _) hM)
  obtain ⟨x,heq,hmass⟩ := hsmall t ht he hx
  have hw := slice f t ht
  have hdrop : ∃ y ∈ ball x (1/(2*K*M)), ‖f.v y t‖ < M/2 := by
    by_contra! hhalf
    exact hmass.not_ge (flat_mass hw.continuous hm hK hhalf)
  refine ⟨M, lt_of_le_of_lt (le_max_left _ _) hM', hm, t, x,
    ⟨ht,hlate,he,heq,hb⟩, hdrop, ?_⟩
  obtain ⟨y,hy,hy'⟩ := hdrop
  by_contra! hg
  have hu := (convex_ball x (1/(2*K*M))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hw z) hg (mem_ball_self (by positivity)) hy
  have hd : ‖y - x‖ ≤ 1/(2*K*M) := by simpa [dist_eq_norm] using (mem_ball.mp hy).le
  have hgap := hu.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [show K * M^2 * (1/(2*K*M)) = M/2 by field_simp] at hgap
  linarith [norm_sub_norm_le (f.v x t) (f.v y t), norm_sub_rev (f.v y t) (f.v x t)]

/-- Only a local derivative bound at sufficiently high first records is needed. -/
theorem not_h2_of_record_gradient (f : Flow) (B K : ℝ) (hK : 1 ≤ K)
    (control : ∀ M > B, 0 < M → ∀ t x, Record f M t x →
      ∀ z ∈ ball x (1/(2*K*M)), ‖fderiv ℝ (f.v · t) z‖ ≤ K*M^2) :
    ¬ H2 := by
  intro h
  obtain ⟨M,hB,hm,t,x,recM,_,z,hz,hbig⟩ := steep_record f h B K hK
  exact hbig.not_ge (control M hB hm t x recM z hz)

/-- A time-scale version. The first bound is a lower bound on the record
speed in units of (T-t)^(-1/2), the second a local gradient upper bound. -/
theorem not_h2_of_profile (f : Flow) (B c C : ℝ) (hc : 0 < c)
    (control : ∀ M > B, 0 < M → ∀ t x, Record f M t x →
      c ≤ M^2 * (f.T-t) ∧
        ∀ z ∈ ball x (1/M), ‖fderiv ℝ (f.v · t) z‖ ≤ C/(f.T-t)) :
    ¬ H2 := by
  let K := max 1 (C/c)
  have hk : 1 ≤ K := le_max_left _ _
  have hk' : C ≤ K*c := (div_le_iff₀ hc).mp (le_max_right _ _)
  apply not_h2_of_record_gradient f B K hk
  intro M hB hm t x recM z hz
  obtain ⟨hl,hu⟩ := control M hB hm t x recM
  refine (hu z (small_ball x hm hk hz)).trans ?_
  apply (div_le_iff₀ (sub_pos.mpr recM.time.2)).mpr
  rw [mul_assoc]
  exact hk'.trans (mul_le_mul_of_nonneg_left hl (by linarith))

/-- Uniform local approximation at record times is enough even without
gradient bounds for the solution. A heat comparison on a short backward
interval is one possible source of such approximations. The comparison
is a hypothesis, not a result of this file. -/
theorem not_h2_of_approximation (f : Flow) (B A : ℝ) (hA : 1 ≤ A)
    (control : ∀ M > B, 0 < M → ∀ t x, Record f M t x →
      ∃ w : E → E, (∀ y ∈ ball x (1/M), ‖f.v y t - w y‖ ≤ M/8) ∧
        (∀ y ∈ ball x (1/M), ‖w y - w x‖ ≤ A*M^2 * ‖y-x‖)) :
    ¬ H2 := by
  intro h
  have ha : 0 < A := by linarith
  have hK : 1 ≤ 2*A := by linarith
  obtain ⟨M,hB,hm,t,x,recM,⟨y,hy,hy'⟩,_⟩ := steep_record f h B (2*A) hK
  obtain ⟨w,he,hl⟩ := control M hB hm t x recM
  have hyM := small_ball x hm hK hy
  have hxM : x ∈ ball x (1/M) := mem_ball_self (by positivity)
  have hd : ‖y - x‖ ≤ 1/(2*(2*A)*M) := by simpa [dist_eq_norm] using (mem_ball.mp hy).le
  have hgap := (hl y hyM).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [show A * M^2 * (1/(2*(2*A)*M)) = M/4 by field_simp; ring] at hgap
  have h₁ := (norm_sub_norm_le (f.v x t) (w x)).trans (he x hxM)
  have h₂ := norm_sub_norm_le (w x) (w y)
  have h₃ := norm_sub_norm_le (w y) (f.v y t)
  rw [norm_sub_rev] at h₂ h₃
  linarith [recM.at_peak, he y hyM]

/-- A sufficient comparison on a single trajectory. For a heat comparison,
w would be the heat evolution of the earlier slice at time t - r².
Only the two displayed estimates are used, not a PDE for w. -/
theorem not_h2_of_short_comparison (f : Flow) (C : ℝ) (hC : 1 ≤ C)
    (control : ∀ M : ℝ, 1 ≤ M → ∀ t ∈ Ico 0 f.T,
      (∀ y, ∀ s ∈ Icc 0 t, ‖f.v y s‖ ≤ M) →
      ∀ r ∈ Ioc (0 : ℝ) 1, r^2 ≤ t →
        ∃ w : E → E, (∀ y, ‖f.v y t - w y‖ ≤ C*M^2*r) ∧
          (∀ x y, ‖w y - w x‖ ≤ (C*M/r) * ‖y-x‖)) :
    ¬ H2 := by
  apply not_h2_of_approximation f (max 1 (2/f.T)) (8*C^2) (by nlinarith)
  intro M hB hm t x recM
  have hc : 0 < C := by linarith
  have hm1 := lt_of_le_of_lt (le_max_left _ _) hB
  have ht : 1/M ≤ f.T/2 := by
    have hu := (div_lt_iff₀ f.pos).mp (lt_of_le_of_lt (le_max_right _ _) hB)
    rw [div_le_iff₀ hm]
    linarith
  let r := 1/(8*C*M)
  have hr : 0 < r := by dsimp [r]; positivity
  have hrM : r ≤ 1/M := one_div_le_one_div_of_le hm
    (le_mul_of_one_le_left hm.le (by linarith))
  have hr1 : r ≤ 1 := hrM.trans ((div_le_iff₀ hm).mpr (by linarith))
  have hrt : r^2 ≤ t := calc
    _ ≤ r := by nlinarith
    _ ≤ t := hrM.trans (ht.trans recM.late.le)
  obtain ⟨w,he,hl⟩ := control M hm1.le t recM.time recM.bound r ⟨hr,hr1⟩ hrt
  refine ⟨w, ?_, ?_⟩
  · intro y _
    exact (he y).trans_eq (by dsimp [r]; field_simp)
  · intro y _
    have hid : C*M/r = 8*C^2*M^2 := by dsimp [r]; field_simp
    rw [← hid]
    exact hl x y

#print axioms steep_record
#print axioms not_h2_of_record_gradient
#print axioms not_h2_of_profile
#print axioms not_h2_of_approximation
#print axioms not_h2_of_short_comparison

end Peak
