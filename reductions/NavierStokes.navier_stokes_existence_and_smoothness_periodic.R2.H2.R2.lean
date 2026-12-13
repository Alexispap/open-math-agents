import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2

/-!
# Critical concentration at first speed records on the three-torus

An unbounded smooth periodic flow reaches every sufficiently high speed M
for the first time after T/2. At any such point H1 and the iteration H3
give a spatial Lipschitz bound 8 C² M². It forces a positive, M-independent
lower bound on the cubic mass within radius 1/M. Hence H2 need only give
small cubic mass for arbitrarily sparse levels and at just one point where
each level is first reached. No continuity of a moving maximizer is needed.

H1 is a velocity increment estimate on a backward slab of length r².
In a mild formulation its two terms correspond to differentiating the
heat kernel once and estimating the translated quadratic term by twice M
times an increment. On a periodic slab that increment attains its maximum.
The pressure projection and the kernel estimates are part of the analytic
input H1. The nonconcentration condition H2 is a separate open input.

For background on periodic mild solutions see Tao, arXiv:1108.1165.
For related Euclidean concentration results see Barker and Prange,
arXiv:1812.09115.

Credit: @Alexispap
-/

namespace OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

open NavierStokes Set MeasureTheory InnerProductSpace ContDiff Metric
open scoped Laplacian

def H1 : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : (EuclideanSpace ℝ (Fin 3)) → ℝ → (EuclideanSpace ℝ (Fin 3))) (p : (EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ M : ℝ, 1 ≤ M → ∀ t ∈ Ico 0 T,
        (∀ y, ∀ s ∈ Icc 0 t, ‖v y s‖ ≤ M) →
        ∀ x h : EuclideanSpace ℝ (Fin 3), ∀ r ∈ Ioc (0 : ℝ) 1, r^2 ≤ t →
          ∃ y, ∃ u ∈ Icc (t - r^2) t,
            ‖v (x+h) t - v x t‖ ≤ C*M*‖h‖/r + C*M*r * ‖v (y+h) u - v y u‖

def H2 : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), InitialVelocityConditionPeriodic u₀ →
    ∀ T > (0 : ℝ), ∀ (v : (EuclideanSpace ℝ (Fin 3)) → ℝ → (EuclideanSpace ℝ (Fin 3))) (p : (EuclideanSpace ℝ (Fin 3)) → ℝ → ℝ),
      ((∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))) →
      ∀ ε > (0 : ℝ), ∀ B : ℝ, ∃ M > B, ∀ t ∈ Ico 0 T,
        (∀ y, ∀ r ∈ Ico 0 t, ‖v y r‖ < M) →
        (∃ x, ‖v x t‖ = M) →
        ∃ x, ‖v x t‖ = M ∧ (∫ y in ball x (1/M), ‖v y t‖^3) < ε

-- A parabolic iteration lemma. F can vary in both space and time.
-- Each step may select a different point and time in the shorter slab.
def H3 : Prop :=
  ∀ (X : Type) (F : X → ℝ → ℝ) (A B U T R : ℝ),
    0 ≤ A → 0 ≤ B → 0 < R → 2 * R^2 ≤ T → 4 * B * R ≤ 1 →
    (∀ x, ∀ s ∈ Icc 0 T, 0 ≤ F x s ∧ F x s ≤ U) →
    (∀ x, ∀ s ∈ Icc 0 T, ∀ r ∈ Ioc 0 R, 2 * r^2 ≤ s →
      ∃ y, ∃ u ∈ Icc (s - r^2) s, F x s ≤ A/r + B*r * F y u) →
    ∀ x, F x T ≤ 2*A/R


lemma compact_cell :
    IsCompact {x : (EuclideanSpace ℝ (Fin 3)) | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1} := by
  let L := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  have he : {x : (EuclideanSpace ℝ (Fin 3)) | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1} =
      L '' (Set.pi univ fun _ : Fin 3 => Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · intro h
      exact ⟨fun i => x i, fun i _ => h i, rfl⟩
    · rintro ⟨y,hy,rfl⟩
      exact fun i => hy i (mem_univ _)
  rw [he]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image L.continuous

lemma cell_rep {w : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} (hw : IsOnePeriodic w) (x : (EuclideanSpace ℝ (Fin 3))) :
    ∃ y ∈ {z : (EuclideanSpace ℝ (Fin 3)) | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}, w y = w x := by
  let b := fun i : Fin 3 => ⌊x i⌋ • EuclideanSpace.single i (1 : ℝ)
  have he (S : Finset (Fin 3)) (z : (EuclideanSpace ℝ (Fin 3))) : w (z - ∑ i ∈ S, b i) = w z := by
    induction S using Finset.induction_on generalizing z with
    | empty => simp
    | @insert i S hi ih =>
      have h : Function.Periodic w (EuclideanSpace.single i 1) := fun y => hw y i
      rw [Finset.sum_insert hi, ← sub_sub, ih]
      exact h.sub_zsmul_eq ⌊x i⌋
  refine ⟨x - ∑ i, b i, ?_, he _ _⟩
  intro i
  have h : (x - ∑ j, b j) i = Int.fract (x i) := by
    let π : (EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin 3 => ℝ) i
    change π (x - ∑ j, b j) = _
    rw [map_sub, map_sum]
    change x i - (∑ j, b j i) = _
    have hs (j : Fin 3) : (EuclideanSpace.single j (1 : ℝ)) i = if i = j then 1 else 0 := by
      change (Pi.single j (1 : ℝ) : Fin 3 → ℝ) i = _
      exact Pi.single_apply _ _ _
    simp only [b, PiLp.smul_apply, hs, zsmul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rfl
  rw [h]
  exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

lemma critical_mass {w : (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3))} (hw : Continuous w) {x : (EuclideanSpace ℝ (Fin 3))} {M K : ℝ}
    (hM : 0 < M) (hK : 1 ≤ K) (hx : ‖w x‖ = M)
    (hg : ∀ y, ‖w y - w x‖ ≤ K * M^2 * ‖y - x‖) :
    volume.real (ball (0 : (EuclideanSpace ℝ (Fin 3))) 1) * (1 / (4*K))^3 ≤
      ∫ y in ball x (1/M), ‖w y‖^3 := by
  have hk : 0 < K := by linarith
  let r := 1 / (2*K*M)
  have hr : 0 < r := by dsimp [r]; positivity
  have hsub : ball x r ⊆ ball x (1/M) := by
    refine ball_subset_ball (one_div_le_one_div_of_le hM ?_)
    exact le_mul_of_one_le_left hM.le (by linarith)
  have hhalf (y : (EuclideanSpace ℝ (Fin 3))) (hy : y ∈ ball x r) : M/2 ≤ ‖w y‖ := by
    have hu := hg y
    have hd : ‖y - x‖ ≤ r := by simpa [dist_eq_norm] using (mem_ball.mp hy).le
    have hgap := hu.trans (mul_le_mul_of_nonneg_left hd (by positivity))
    rw [show K * M^2 * r = M/2 by dsimp [r]; field_simp] at hgap
    linarith [norm_sub_norm_le (w y) (w x), norm_sub_norm_le (w x) (w y),
      norm_sub_rev (w y) (w x)]
  have hi : IntegrableOn (fun y => ‖w y‖^3) (ball x (1/M)) volume :=
    ((hw.norm.pow 3).continuousOn.integrableOn_compact
      (isCompact_closedBall x (1/M))).mono_set ball_subset_closedBall
  have hv : volume.real (ball x r) = r^3 * volume.real (ball (0 : (EuclideanSpace ℝ (Fin 3))) 1) := by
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

-- A first hitting time is a minimum on a compact slab. Only the time
-- variable uses an intermediate value argument, with position fixed.
lemma first_record {X : Type*} [TopologicalSpace X] [T2Space X]
    {K : Set X} (hK : IsCompact K) (hne : K.Nonempty)
    {T : ℝ} (hT : 0 < T) (F : X × ℝ → ℝ)
    (hv : ContinuousOn F (univ ×ˢ Ico 0 T))
    (hper : ∀ t ∈ Ico 0 T, ∀ x, ∃ y ∈ K, F (y,t) = F (x,t))
    (hub : ∀ M : ℝ, ∃ x, ∃ s ∈ Ico 0 T, M < F (x,s)) :
    ∃ B : ℝ, ∀ M > B, ∃ t ∈ Ico 0 T,
      T/2 < t ∧ (∀ y, ∀ r ∈ Ico 0 t, F (y,r) < M) ∧
      (∃ x, F (x,t) = M) ∧ (∀ y, ∀ r ∈ Icc 0 t, F (y,r) ≤ M) := by
  have ht0 : (0 : ℝ) ∈ Icc 0 (T/2) := ⟨le_rfl, (half_pos hT).le⟩
  have hc : ContinuousOn F (K ×ˢ Icc 0 (T/2)) :=
    hv.mono fun _ hz => ⟨mem_univ _,Icc_subset_Ico_right (half_lt_self hT) hz.2⟩
  obtain ⟨z₀,_,hmax⟩ := (hK.prod isCompact_Icc).exists_isMaxOn
    (hne.prod ⟨0,ht0⟩) hc
  refine ⟨F z₀, ?_⟩
  intro M hM
  obtain ⟨w,s,hs,hh⟩ := hub M
  let S := K ×ˢ Icc 0 s
  have hS : IsCompact S := hK.prod isCompact_Icc
  have hF : ContinuousOn F S :=
    hv.mono fun _ hz => ⟨mem_univ _, Icc_subset_Ico_right hs.2 hz.2⟩
  have hC : IsCompact (S ∩ F ⁻¹' Ici M) := hS.of_isClosed_subset
    (hF.preimage_isClosed_of_isClosed hS.isClosed isClosed_Ici) inter_subset_left
  obtain ⟨w',hw',hww⟩ := hper s hs w
  have hmem : (w',s) ∈ S ∩ F ⁻¹' Ici M :=
    ⟨⟨hw',hs.1,le_rfl⟩,hh.le.trans_eq hww.symm⟩
  obtain ⟨⟨x,t⟩,⟨⟨hx,ht⟩,htt⟩,hmin⟩ := hC.exists_isMinOn
    (f := Prod.snd) ⟨(w',s),hmem⟩ continuous_snd.continuousOn
  have htT : t ∈ Ico 0 T := Icc_subset_Ico_right hs.2 ht
  have he (y : X) (r : ℝ) (hr : r ∈ Ico 0 t) : F (y,r) < M := by
    obtain ⟨y',hy',hyy⟩ := hper r ⟨hr.1,hr.2.trans htT.2⟩ y
    by_contra! h
    have hu : (y',r) ∈ S ∩ F ⁻¹' Ici M :=
      ⟨⟨hy',hr.1,hr.2.le.trans ht.2⟩,h.trans_eq hyy.symm⟩
    exact hr.2.not_ge (hmin hu)
  have htlate : T/2 < t := by
    by_contra! h
    exact hM.not_ge (le_trans htt (hmax (show (x,t) ∈ K ×ˢ Icc 0 (T/2)
      from ⟨hx,ht.1,h⟩)))
  have heq (y : X) (hy : y ∈ K) (hm : M ≤ F (y,t)) : F (y,t) = M := by
    have hline : ContinuousOn (fun r => F (y,r)) (Icc 0 t) :=
      hv.comp (f := fun r : ℝ => (y,r))
        (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hr => ⟨mem_univ _,Icc_subset_Ico_right htT.2 hr⟩)
    have hstart : F (y,0) ≤ M :=
      le_trans (hmax (show (y,0) ∈ K ×ˢ Icc 0 (T/2) from ⟨hy,ht0⟩)) hM.le
    obtain ⟨r,hr,he'⟩ := intermediate_value_Icc ht.1 hline
      (show M ∈ Icc (F (y,0)) (F (y,t)) from ⟨hstart,hm⟩)
    have hrt : r = t := hr.2.eq_or_lt.resolve_right
      (fun h => (he y r ⟨hr.1,h⟩).ne he')
    subst r
    exact he'
  refine ⟨t,htT,htlate,he,⟨x,heq x hx htt⟩,?_⟩
  intro y r hr
  rcases hr.2.eq_or_lt with rfl | hrt
  · obtain ⟨z,hz,hzy⟩ := hper r htT y
    rw [← hzy]
    rcases le_total M (F (z,r)) with h | h
    · exact (heq z hz h).le
    · exact h
  · exact (he y r ⟨hr.1,hrt⟩).le

lemma increment_bound (hiter : H3) {v : (EuclideanSpace ℝ (Fin 3)) → ℝ → (EuclideanSpace ℝ (Fin 3))} {t M C : ℝ}
    (hC : 1 ≤ C) (hM : 1 ≤ M) (ht : 1/M^2 ≤ t)
    (hb : ∀ y, ∀ u ∈ Icc 0 t, ‖v y u‖ ≤ M)
    (hstep : ∀ s ∈ Icc 0 t, ∀ x h : EuclideanSpace ℝ (Fin 3), ∀ r ∈ Ioc (0 : ℝ) 1, r^2 ≤ s →
      ∃ y, ∃ u ∈ Icc (s - r^2) s,
        ‖v (x+h) s - v x s‖ ≤ C*M*‖h‖/r + C*M*r * ‖v (y+h) u - v y u‖)
    (x y : (EuclideanSpace ℝ (Fin 3))) : ‖v y t - v x t‖ ≤ (8*C^2) * M^2 * ‖y - x‖ := by
  let R := 1 / (4*C*M)
  have hc : 0 < C := by linarith
  have hm : 0 < M := by linarith
  have hR : 0 < R := by dsimp [R]; positivity
  have hsmall : R ≤ 1 / (2*M) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hm.le)
  have hR' : R ≤ 1/2 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    nlinarith
  have htime : 2*R^2 ≤ t := by
    calc
      _ ≤ 2*(1/(2*M))^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hsmall 2) (by norm_num)
      _ ≤ 1/M^2 := by field_simp; norm_num
      _ ≤ _ := ht
  let F := fun (z : (EuclideanSpace ℝ (Fin 3))) (u : ℝ) => ‖v (z + (y-x)) u - v z u‖
  have hbound (z : (EuclideanSpace ℝ (Fin 3))) (u : ℝ) (hu : u ∈ Icc 0 t) : 0 ≤ F z u ∧ F z u ≤ 2*M :=
    ⟨norm_nonneg _, (norm_sub_le _ _).trans (by linarith [hb (z + (y-x)) u hu,hb z u hu])⟩
  have hcon : 4*(C*M)*R = 1 := by dsimp [R]; field_simp
  have hh := hiter (EuclideanSpace ℝ (Fin 3)) F (C*M*‖y-x‖) (C*M) (2*M) t R (by positivity)
    (by positivity) hR htime hcon.le hbound (by
      intro z s hs r hr hrs
      exact hstep s hs z (y-x) r ⟨hr.1,by linarith [hr.2]⟩ (by linarith [sq_nonneg r])) x
  dsimp only [F] at hh
  rw [add_sub_cancel, show 2*(C*M*‖y-x‖)/R = (8*C^2)*M^2*‖y-x‖ by
    dsimp [R]; field_simp; ring] at hh
  exact hh

theorem main : H1 → H2 → H3 →
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2.H2 := by
  intro hmild hlow hiter u₀ hu₀ T hT v p h
  obtain ⟨C,hC,hstep⟩ := hmild u₀ hu₀ T hT v p h
  let K := 8*C^2
  have hK : 1 ≤ K := by dsimp only [K]; nlinarith
  have hk : 0 < K := by linarith
  have hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) := h.2.2.2.1
  have hper : ∀ t ∈ Ico 0 T, IsOnePeriodic (v · t) := h.2.2.2.2.2.1
  by_contra! hbad
  have hne : ({z : (EuclideanSpace ℝ (Fin 3)) | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1} : Set (EuclideanSpace ℝ (Fin 3))).Nonempty := by
    refine ⟨0,fun i => ?_⟩
    change (0 : ℝ) ∈ Icc 0 1
    exact ⟨le_rfl,zero_le_one⟩
  obtain ⟨B,hrecord⟩ := first_record compact_cell hne hT
    (fun z => ‖v z.1 z.2‖) hv.continuousOn.norm (by
      intro t ht x
      obtain ⟨y,hy,he⟩ := cell_rep (hper t ht) x
      exact ⟨y,hy,congrArg norm he⟩) hbad
  have hvol : 0 < volume.real (ball (0 : (EuclideanSpace ℝ (Fin 3))) 1) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (by norm_num : (0 : ℝ) < 1)).ne'
      measure_ball_ne_top
  let ε := volume.real (ball (0 : (EuclideanSpace ℝ (Fin 3))) 1) * (1 / (4*K))^3
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨M,hM,hsmall⟩ := hlow u₀ hu₀ T hT v p h ε hε (max (max 1 (2/T)) B)
  have hM' := lt_of_le_of_lt (le_max_left _ _) hM
  have hM1 := lt_of_le_of_lt (le_max_left _ _) hM'
  obtain ⟨t,ht,hlate,he,hx,hb⟩ := hrecord M (lt_of_le_of_lt (le_max_right _ _) hM)
  obtain ⟨x,heq,hmass⟩ := hsmall t ht he hx
  have hm : 0 < M := by linarith
  have ht' : 1/M^2 ≤ t := by
    refine le_trans (one_div_le_one_div_of_le hm (by nlinarith : M ≤ M^2)) ?_
    have hu := (div_lt_iff₀ hT).mp (lt_of_le_of_lt (le_max_right _ _) hM')
    rw [div_le_iff₀ hm]
    nlinarith
  have hc : Continuous (v · t) := by
    have hu : ContinuousOn (fun x : (EuclideanSpace ℝ (Fin 3)) => v x t) univ :=
      hv.continuousOn.comp (f := fun x => (x,t))
        (continuous_id.prodMk continuous_const).continuousOn (fun _ _ => ⟨mem_univ _,ht⟩)
    exact continuousOn_univ.mp hu
  refine hmass.not_ge (critical_mass hc hm hK heq ?_)
  intro y
  refine increment_bound hiter hC hM1.le ht' hb ?_ x y
  intro s hs
  exact hstep M hM1.le s (Icc_subset_Ico_right ht.2 hs)
    (fun z u hu => hb z u (Icc_subset_Icc_right hs.2 hu))

end OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
