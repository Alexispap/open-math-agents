import Identity

/-!
# The spatial increment estimate H1 in the first-record reduction

We work on any closed backward slab of a smooth periodic solution. Translate
the input tensor of the convolution so its kernel is the same at both points.
The tensor difference costs twice the velocity bound times the largest
velocity increment. The maximum exists by periodicity and compactness.
No assumption on the behaviour at the endpoint of the solution is required.
-/

namespace FirstDifference

open Breakdown Breakdown.FarField NavierStokes MeasureTheory Set FirstRecordConclusion
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

/-- A common maximizer for the fixed increment h on the whole closed slab. -/
lemma maximum (f : Slab.Solution) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    (ht : t < f.T) (h : Space) :
    ∃ y, ∃ u ∈ Icc a t, ∀ z, ∀ s ∈ Icc a t,
      ‖f.v (z+h) s - f.v z s‖ ≤ ‖f.v (y+h) u - f.v y u‖ := by
  let K := {z : Space | ∀ i : Fin 3, z i ∈ Icc (0 : ℝ) 1}
  have hs : Icc a t ⊆ Ico 0 f.T := fun _ hz => ⟨ha.trans hz.1, hz.2.trans_lt ht⟩
  have hn : K.Nonempty := ⟨0,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  have hv := f.eqn.2.2.2.1.continuousOn
  have hv₀ : ContinuousOn (fun p : Space × ℝ => f.v p.1 p.2) (K ×ˢ Icc a t) :=
    hv.mono (fun _ hz => ⟨mem_univ _, hs hz.2⟩)
  have hv₁ : ContinuousOn (fun p : Space × ℝ => f.v (p.1+h) p.2) (K ×ˢ Icc a t) :=
    hv.comp (f := fun p : Space × ℝ => (p.1+h,p.2))
      ((continuous_fst.add continuous_const).prodMk continuous_snd).continuousOn
      (fun _ hz => ⟨mem_univ _, hs hz.2⟩)
  obtain ⟨⟨y,u⟩,hy,hmax⟩ := (compact_cell.prod isCompact_Icc).exists_isMaxOn
    (hn.prod (nonempty_Icc.mpr hat)) (hv₁.sub hv₀).norm
  refine ⟨y,u,hy.2,?_⟩
  intro z s hst
  have hp := f.eqn.2.2.2.2.2.1 s (hs hst)
  have hper : IsOnePeriodic (fun w : Space => f.v (w+h) s - f.v w s) := by
    intro w i
    dsimp only
    rw [add_right_comm w _ h]
    exact congrArg₂ (· - ·) (hp (w+h) i) (hp w i)
  obtain ⟨b,hb,he⟩ := cell_rep hper z
  rw [← he]
  exact hmax (a := (b,s)) ⟨hb,hst⟩

lemma tensor_bound (f : Slab.Solution) (z h : Space) {s M D : ℝ}
    (hu : ‖f.v (z+h) s‖ ≤ M) (hv : ‖f.v z s‖ ≤ M)
    (hd : ‖f.v (z+h) s - f.v z s‖ ≤ D) :
    ‖Slab.stress f s (z+h) - Slab.stress f s z‖ ≤ 2*M*D := by
  let u := f.v (z+h) s
  let v := f.v z s
  have hm := (norm_nonneg _).trans hu
  have hd₀ := (norm_nonneg _).trans hd
  have hpos : 0 ≤ 2*M*D := by positivity
  have hinc (i : Fin 3) : ‖u i - v i‖ ≤ D :=
    (PiLp.norm_apply_le (u-v) i).trans hd
  refine (pi_norm_le_iff_of_nonneg hpos).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hpos).mpr fun j => ?_
  change ‖u i * u j - v i * v j‖ ≤ _
  rw [show u i * u j - v i * v j = u i * (u j-v j) + (u i-v i) * v j by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hi := mul_le_mul ((PiLp.norm_apply_le u i).trans hu) (hinc j) (norm_nonneg _) hm
  have hj := mul_le_mul (hinc i) ((PiLp.norm_apply_le v j).trans hv) (norm_nonneg _) hd₀
  exact (add_le_add hi hj).trans_eq (by ring)

/-- Translate the input, without differentiating the singular kernel. -/
lemma kernel_shift (f : Slab.Solution) {s τ : ℝ} (hs : s ∈ Ico 0 f.T)
    (hτ : 0 < τ) (x h : Space) :
    signedKernel τ (Slab.stress f s) (x+h) - signedKernel τ (Slab.stress f s) x =
      signedKernel τ (fun z => Slab.stress f s (z+h) - Slab.stress f s z) x := by
  let W (i : Fin 3) (y z : Space) :=
    ∑ j : Fin 3, ∑ k : Fin 3, lerayKernel i j k τ (y-z) * Slab.stress f s z j k
  obtain ⟨_,hk⟩ := kernelL1Bound_of_bound (lerayKernelBound_of_heatKernelBounds heatKernelBounds_holds)
    Breakdown.FarField.Internal.lerayKernel_measurable_all
  have hw (i : Fin 3) (y : Space) : Integrable (W i y) := by
    refine integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ => ?_
    have hi := ((Mild.sp_v f hs).tensor j).smul ((hk i j k τ hτ).1.comp_sub_left y)
    exact (EuclideanSpace.proj (𝕜 := ℝ) k).integrable_comp hi
  unfold signedKernel
  rw [show -kernelConv τ (Slab.stress f s) (x+h) - -kernelConv τ (Slab.stress f s) x =
    -(kernelConv τ (Slab.stress f s) (x+h) - kernelConv τ (Slab.stress f s) x) by abel]
  congr 1
  unfold kernelConv
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]
  congr 1
  change (∫ z, W i (x+h) z) - (∫ z, W i x z) = _
  rw [← integral_add_right_eq_self (W i (x+h)) h,
    ← integral_sub ((hw i (x+h)).comp_add_right h) (hw i x)]
  simp only [W, add_sub_add_right_eq_sub, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem onSlab (f : Slab.Solution) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ M : ℝ, 1 ≤ M → ∀ t ∈ Ico 0 f.T,
      (∀ y, ∀ s ∈ Icc 0 t, ‖f.v y s‖ ≤ M) →
      ∀ x h : Space, ∀ r ∈ Ioc (0 : ℝ) 1, r^2 ≤ t →
        ∃ y, ∃ u ∈ Icc (t - r^2) t,
          ‖f.v (x+h) t - f.v x t‖ ≤ B*M*‖h‖/r + B*M*r * ‖f.v (y+h) u - f.v y u‖ := by
  obtain ⟨C,hC⟩ := spatial
  obtain ⟨L,hL⟩ := Pressure.formula f
  let B := max 1 (max L (4*C))
  have hBL : L ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
  have hBC : 4*C ≤ B := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨B, le_max_left _ _, ?_⟩
  intro M hm t ht hv x h r hr hrt
  have hm0 := zero_le_one.trans hm
  have hr0 := hr.1
  obtain ⟨w, hw, hd⟩ := hL M hm t ht hv r hr hrt
  obtain ⟨y,u,hu,hmax⟩ :=
    maximum f (sub_nonneg.mpr hrt) (sub_le_self t (sq_nonneg r)) ht.2 h
  refine ⟨y,u,hu,?_⟩
  let D := ‖f.v (y+h) u - f.v y u‖
  let F (z : Space) (s : ℝ) := signedKernel (t-s) (Slab.stress f s) z
  have hb (s : ℝ) (hs : s ∈ Ioo (t-r^2) t) :
      ‖F (x+h) s - F x s‖ ≤ C*(2*M*D) * (t-s)^(-(1/2 : ℝ)) := by
    have hs0 : 0 ≤ s := (sub_nonneg.mpr hrt).trans hs.1.le
    have hst : s ∈ Ico 0 f.T := ⟨hs0,hs.2.trans ht.2⟩
    have hmeas := Slab.stress_measurable f hst
    have hmeas' : Measurable (fun z : Space => Slab.stress f s (z+h)) :=
      hmeas.comp (measurable_id.add_const h)
    unfold F
    rw [kernel_shift f hst (sub_pos.mpr hs.2)]
    refine (hC (t-s) (sub_pos.mpr hs.2) _ (hmeas'.sub hmeas) (2*M*D)
      (fun z => tensor_bound f z h (hv _ _ ⟨hs0,hs.2.le⟩) (hv _ _ ⟨hs0,hs.2.le⟩)
        (hmax z s ⟨hs.1.le,hs.2.le⟩)) x).trans_eq ?_
    ring
  obtain ⟨hi₁,he₁⟩ := hd (x+h)
  obtain ⟨hi₀,he₀⟩ := hd x
  have htime := Duhamel.time_bound hr0 _ (hi₁.sub hi₀) hb
  rw [he₁, he₀, add_sub_add_comm, ← intervalIntegral.integral_sub hi₁ hi₀]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (hw x (x+h)).trans ?_
    rw [add_sub_cancel_left, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBL hm0) (norm_nonneg h)) hr0.le
  · refine htime.trans ?_
    calc
      2 * (C * (2*M*D)) * r = 4*C*M*r*D := by ring
      _ ≤ B*M*r*D := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hm0) hr0.le) (norm_nonneg _)

/-- The exact spatial increment hypothesis from the first-record reduction. -/
theorem first_record_H1 : H1 := by
  intro a ha T hT v p heq
  exact onSlab ⟨a,ha,T,hT,v,p,heq⟩

#print axioms first_record_H1

end FirstDifference
