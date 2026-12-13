import Local
import Conclusion
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Picard contraction at scale M⁻² for the projected stress tensor

The actual spatial operator and its estimate are imported from Conclusion.
We work with the sup metric on bounded continuous space-time fields.
Analytical inputs for the Picard map are named explicitly. No fixed point,
short solution, uniqueness, or extension assumption occurs in Picard.
-/

namespace LocalSlab

open Breakdown NavierStokes Restart FirstRecordConclusion
open Set MeasureTheory Metric
open scoped NNReal

noncomputable section

abbrev Path (T : ℝ) := BoundedContinuousFunction (Space × Icc (0:ℝ) T) Space

def Rep {T : ℝ} (u : Path T) (v : Velocity) : Prop :=
  ∀ x, ∀ s : Icc (0:ℝ) T, u (x,s) = v x s

def val {T : ℝ} (u : Path T) (s : ℝ) (x : Space) :=
  if h : s ∈ Icc (0:ℝ) T then u (x,⟨s,h⟩) else 0

def diffTensor {T : ℝ} (u w : Path T) (s : ℝ) (x : Space) (i j : Fin 3) : ℝ :=
  val u s x i * val u s x j - val w s x i * val w s x j

def diffFlux {T : ℝ} (u w : Path T) (x : Space) (t s : ℝ) :=
  signedKernel (t-s) (diffTensor u w s) x

/-- The intended P sends a field to the heat evolution of a plus the
integrated signed stress operator. The input estimate is only on P(0).
The two directions connecting fixed points and classical solutions are
separate. In particular toClassical entails regularity of a mild solution. -/
structure Iteration where
  P : ∀ (_a : Space → Space) (T : ℝ), Path T → Path T
  free : ∀ (a : Space → Space), InitialVelocityConditionPeriodic a →
    ∀ T > (0:ℝ), ∀ M : ℝ, 1 ≤ M → (∀ x, ‖a x‖ ≤ M) → ‖P a T 0‖ ≤ M
  diff : ∀ (a : Space → Space), InitialVelocityConditionPeriodic a →
    ∀ T > (0:ℝ), ∀ u w : Path T, ∀ x, ∀ t : Icc (0:ℝ) T,
      IntervalIntegrable (diffFlux u w x t) volume 0 t ∧
      P a T u (x,t) - P a T w (x,t) = ∫ s in (0:ℝ)..t.val, diffFlux u w x t s

def Regularizes (B : Iteration) : Prop :=
  ∀ (a : Space → Space), InitialVelocityConditionPeriodic a →
    ∀ T > (0:ℝ), ∀ u : Path T, B.P a T u = u →
      ∃ v p, Rep u v ∧ Solves a (Ico 0 T) v p

def Represents (B : Iteration) : Prop :=
  ∀ {a : Space → Space} {S : ℝ} {v : Velocity} {p : Pressure},
    Solves a (Ico 0 S) v p → ∀ T ∈ Ioo (0:ℝ) S, ∀ u : Path T, Rep u v → B.P a T u = u

structure Picard extends Iteration where
  toClassical : Regularizes toIteration
  fromClassical : Represents toIteration

variable {a : Space → Space} {S T M C : ℝ}
variable {u w : Path T}

lemma tensor_measurable (u w : Path T) {s : ℝ} (hs : s ∈ Icc 0 T) :
    Measurable (diffTensor u w s) := by
  have hc (g : Path T) : Continuous (val g s) := by
    have h : Continuous (fun x : Space => g (x,⟨s,hs⟩)) :=
      g.continuous.comp (continuous_id.prodMk continuous_const)
    unfold val
    simpa only [dif_pos hs] using h
  have comp (g : Path T) (i : Fin 3) : Continuous (fun x => val g s x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp (hc g)
  exact (continuous_pi fun i => continuous_pi fun j =>
    ((comp u i).mul (comp u j)).sub ((comp w i).mul (comp w j))).measurable

lemma tensor_bound (hm : 0 < M) (hu : ‖u‖ ≤ 2*M) (hw : ‖w‖ ≤ 2*M)
    {s : ℝ} (hs : s ∈ Icc 0 T) (x : Space) :
    ‖diffTensor u w s x‖ ≤ 4*M*‖u-w‖ := by
  let z : Space × Icc (0:ℝ) T := (x,⟨s,hs⟩)
  have hc (g : Path T) (i : Fin 3) : ‖g z i‖ ≤ ‖g‖ :=
    (PiLp.norm_apply_le (g z) i).trans (g.norm_coe_le_norm z)
  have hd (i : Fin 3) : ‖u z i - w z i‖ ≤ ‖u-w‖ := hc (u-w) i
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  simp only [diffTensor,val,dif_pos hs]
  change ‖u z i * u z j - w z i * w z j‖ ≤ _
  rw [show u z i * u z j - w z i * w z j =
      (u z i - w z i) * u z j + w z i * (u z j - w z j) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have h₁ := mul_le_mul (hd i) ((hc u j).trans hu) (norm_nonneg _) (norm_nonneg _)
  have h₂ := mul_le_mul ((hc w i).trans hw) (hd j) (norm_nonneg _) (by positivity)
  linarith

def SpatialBound (C : ℝ) : Prop :=
  ∀ τ > (0:ℝ), ∀ F : Space → Fin 3 → Fin 3 → ℝ, Measurable F → ∀ A : ℝ,
    (∀ z, ‖F z‖ ≤ A) → ∀ y, ‖signedKernel τ F y‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * A

theorem positive_spatial : ∃ C > (0:ℝ), SpatialBound C := by
  obtain ⟨c,hc⟩ := spatial
  refine ⟨max 1 c, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro τ hτ F hf A ha y
  have hA := (norm_nonneg _).trans (ha 0)
  exact (hc τ hτ F hf A ha y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hA)

def lifespan (C M : ℝ) := (1 / (16*C*M))^2

lemma single_bound (B : Iteration) (ha : InitialVelocityConditionPeriodic a)
    (hc : 0 < C) (hC : SpatialBound C) (hm : 0 < M)
    (hT : 0 < T) (hsmall : T ≤ lifespan C M)
    (hu : ‖u‖ ≤ 2*M) (hw : ‖w‖ ≤ 2*M) (x : Space) (t : Icc (0:ℝ) T) :
    ‖B.P a T u (x,t) - B.P a T w (x,t)‖ ≤ ‖u-w‖/2 := by
  obtain ⟨hi,he⟩ := B.diff a ha T hT u w x t
  rw [he]
  rcases t.2.1.eq_or_lt with hz | ht
  · rw [← hz, intervalIntegral.integral_same, norm_zero]
    positivity
  have hstart : (t:ℝ) - Real.sqrt t ^ 2 = 0 := by rw [Real.sq_sqrt ht.le, sub_self]
  have hb (s : ℝ) (hs : s ∈ Ioo ((t:ℝ) - Real.sqrt t ^ 2) (t:ℝ)) :
      ‖diffFlux u w x t s‖ ≤ (C * (4*M*‖u-w‖)) * ((t:ℝ)-s)^(-(1/2 : ℝ)) := by
    have hs' : s ∈ Icc 0 T := ⟨hstart.symm.le.trans hs.1.le, hs.2.le.trans t.2.2⟩
    exact (hC _ (sub_pos.mpr hs.2) _ (tensor_measurable u w hs') _
      (tensor_bound hm hu hw hs') x).trans_eq (by ring)
  have H := Duhamel.time_bound (Real.sqrt_pos.mpr ht) (diffFlux u w x t)
    (by rw [hstart]; exact hi) hb
  rw [hstart] at H
  have hr : Real.sqrt t ≤ 1/(16*C*M) := by
    have := Real.sqrt_le_sqrt (t.2.2.trans hsmall)
    rwa [lifespan, Real.sqrt_sq (by positivity)] at this
  refine H.trans ((mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq ?_)
  field_simp
  ring

lemma contraction (B : Iteration) (ha : InitialVelocityConditionPeriodic a)
    (hc : 0 < C) (hC : SpatialBound C) (hm : 0 < M)
    (hT : 0 < T) (hsmall : T ≤ lifespan C M)
    (hu : ‖u‖ ≤ 2*M) (hw : ‖w‖ ≤ 2*M) :
    ‖B.P a T u - B.P a T w‖ ≤ ‖u-w‖/2 := by
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr
    (fun z => single_bound B ha hc hC hm hT hsmall hu hw z.1 z.2)

theorem fixed (B : Iteration) (ha : InitialVelocityConditionPeriodic a)
    (hc : 0 < C) (hC : SpatialBound C) (hm : 1 ≤ M) (hM : ∀ x, ‖a x‖ ≤ M)
    (hT : 0 < T) (hsmall : T ≤ lifespan C M) :
    ∃ u : Path T, ‖u‖ ≤ 2*M ∧ B.P a T u = u := by
  have hm' : 0 < M := by linarith
  let R := closedBall (0 : Path T) (2*M)
  have hn : ∀ u : Path T, u ∈ R ↔ ‖u‖ ≤ 2*M := by
    intro u
    rw [show R = closedBall (0 : Path T) (2*M) by rfl, mem_closedBall, dist_zero_right]
  have h0 : (0 : Path T) ∈ R := (hn _).mpr (by rw [norm_zero]; positivity)
  have hf : ∀ u ∈ R, B.P a T u ∈ R := by
    intro u hu
    have hu' := (hn u).mp hu
    have h := contraction B ha hc hC hm' hT hsmall hu' ((hn _).mp h0)
    rw [sub_zero] at h
    apply (hn _).mpr
    linarith [B.free a ha T hT M hm hM, norm_sub_norm_le (B.P a T u) (B.P a T 0)]
  let F : R → R := fun u => ⟨B.P a T u.val, hf _ u.property⟩
  let L : ℝ≥0 := ⟨1/2, by norm_num⟩
  have hcon : ContractingWith L F := by
    refine ⟨NNReal.coe_lt_coe.mp (by norm_num [L]), LipschitzWith.of_dist_le_mul ?_⟩
    intro u w
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have h := contraction B ha hc hC hm' hT hsmall ((hn _).mp u.property) ((hn _).mp w.property)
    exact h.trans_eq (by simp only [L, NNReal.coe_mk]; ring)
  letI : Nonempty R := ⟨⟨0,h0⟩⟩
  letI : IsClosed R := isClosed_closedBall
  letI : CompleteSpace R := IsClosed.completeSpace_coe
  let u := ContractingWith.fixedPoint F hcon
  exact ⟨u.val, (hn _).mp u.property, congrArg Subtype.val hcon.fixedPoint_isFixedPt⟩

theorem short (B : Iteration) (hreg : Regularizes B) : Short := by
  obtain ⟨C,hc,hC⟩ := positive_spatial
  refine ⟨(1/(16*C))^2, by positivity, ?_⟩
  intro a ha M hm hM
  have hm' : 0 < M := by linarith
  have ht : 0 < (1/(16*C))^2/M^2 := by positivity
  have he : (1/(16*C))^2/M^2 = lifespan C M := by unfold lifespan; rw [← div_pow, div_div]
  obtain ⟨u,_,h⟩ := fixed B ha hc hC hm hM ht he.le
  obtain ⟨v,p,_,g⟩ := hreg _ ha _ ht u h
  exact ⟨v,p,g⟩

open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

lemma bounded_slab {v : Velocity} {p : Pressure} (g : Solves a (Ico 0 S) v p)
    {t : ℝ} (ht : t ∈ Ico 0 S) : ∃ K : ℝ, ∀ x, ∀ s ∈ Icc 0 t, ‖v x s‖ ≤ K := by
  let cell := {x : Space | ∀ i : Fin 3, x i ∈ Icc (0 : ℝ) 1}
  have hc : ContinuousOn (fun z : Space × ℝ => ‖v z.1 z.2‖) (cell ×ˢ Icc 0 t) :=
    g.vel.continuousOn.norm.mono fun _ hz => ⟨mem_univ _,Icc_subset_Ico_right ht.2 hz.2⟩
  obtain ⟨K,hK⟩ := (compact_cell.prod isCompact_Icc).bddAbove_image hc
  refine ⟨K,?_⟩
  intro x s hs
  obtain ⟨y,hy,he⟩ := cell_rep (g.per s (Icc_subset_Ico_right ht.2 hs)) x
  rw [← he]
  exact hK ⟨(y,s),⟨hy,hs⟩,rfl⟩

lemma realize {v : Velocity} {p : Pressure} (g : Solves a (Ico 0 S) v p)
    {t : ℝ} (ht : t < S) (hm : 0 < M) (hv : ∀ x, ∀ s ∈ Icc 0 t, ‖v x s‖ ≤ M) :
    ∃ u : Path t, Rep u v ∧ ‖u‖ ≤ 2*M := by
  have hc : Continuous (fun z : Space × Icc (0:ℝ) t => v z.1 z.2.val) :=
    g.vel.continuousOn.comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      (fun z => ⟨mem_univ _, Icc_subset_Ico_right ht z.2.property⟩)
  let f : C(Space × Icc (0:ℝ) t,Space) := ⟨_,hc⟩
  have hf (z : Space × Icc (0:ℝ) t) : ‖f z‖ ≤ M := hv _ _ z.2.property
  have hb (x y : Space × Icc (0:ℝ) t) : dist (f x) (f y) ≤ 2*M := by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hf x,hf y])
  refine ⟨BoundedContinuousFunction.mkOfBound f _ hb, fun _ _ => rfl, ?_⟩
  exact (BoundedContinuousFunction.norm_le (by positivity)).mpr (fun z => (hf z).trans (by linarith))

lemma initial {v : Velocity} {p : Pressure} (g : Solves a (Ico 0 S) v p) (hS : 0 < S) :
    InitialVelocityConditionPeriodic a := by
  have ht : (0:ℝ) ∈ Ico 0 S := ⟨le_rfl,hS⟩
  have hd : InitialVelocityConditionPeriodic (v · 0) :=
    ⟨⟨fun x => g.div x 0 ht, slice g.vel ht⟩,g.per 0 ht⟩
  rwa [show (v · 0) = a from funext g.init] at hd

lemma unique_small (B : Iteration) (hrep : Represents B) (hc : 0 < C) (hC : SpatialBound C) (hm : 0 < M)
    {v w : Velocity} {p q : Pressure} (g : Solves a (Ico 0 S) v p) (h : Solves a (Ico 0 T) w q)
    {t : ℝ} (ht : t ∈ Ico 0 S) (ht' : t < T) (small : t ≤ lifespan C M)
    (hv : ∀ x, ∀ s ∈ Icc 0 t, ‖v x s‖ ≤ M) (hw : ∀ x, ∀ s ∈ Icc 0 t, ‖w x s‖ ≤ M) :
    (v · t) = (w · t) := by
  rcases ht.1.eq_or_lt with hz | hp
  · subst t
    exact (funext g.init).trans (funext h.init).symm
  obtain ⟨u,hu,hu'⟩ := realize g ht.2 hm hv
  obtain ⟨b,hb,hb'⟩ := realize h ht' hm hw
  have hh := contraction B (initial g (ht.1.trans_lt ht.2)) hc hC hm hp small hu' hb'
  rw [hrep g t ⟨hp,ht.2⟩ u hu,hrep h t ⟨hp,ht'⟩ b hb] at hh
  have he : u = b := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))
  subst b
  funext x
  exact (hu x ⟨t,ht.1,le_rfl⟩).symm.trans (hb x ⟨t,ht.1,le_rfl⟩)

/-- Uniform compact-slab bounds allow iteration of the small-step
uniqueness result. The number of steps depends on the two solutions. -/
theorem unique (B : Iteration) (hrep : Represents B) : Unique := by
  intro a S T v w p q g h t ht ht'
  obtain ⟨C,hc,hC⟩ := positive_spatial
  obtain ⟨V,hV⟩ := bounded_slab g ht
  obtain ⟨W,hW⟩ := bounded_slab h (show t ∈ Ico 0 T from ⟨ht.1,ht'⟩)
  let K := max 1 (max V W)
  have hk : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  let R := lifespan C K
  have hr : 0 < R := by unfold R lifespan; positivity
  have bv (x) (s) (hs : s ∈ Icc 0 t) : ‖v x s‖ ≤ K :=
    (hV x s hs).trans ((le_max_left _ _).trans (le_max_right _ _))
  have bw (x) (s) (hs : s ∈ Icc 0 t) : ‖w x s‖ ≤ K :=
    (hW x s hs).trans ((le_max_right _ _).trans (le_max_right _ _))
  have step (n : ℕ) : ∀ b ∈ Icc 0 t, b ≤ (n:ℝ)*R → (v · b) = (w · b) := by
    induction n with
    | zero =>
       intro b hb hbound
       have bz : b = 0 := by simp at hbound; exact le_antisymm hbound hb.1
       subst b
       exact (funext g.init).trans (funext h.init).symm
    | succ n ih =>
       intro b hb hbound
       have hbS := Icc_subset_Ico_right ht.2 hb
       have hbT := hb.2.trans_lt ht'
       rcases le_or_gt b R with hsmall | hlarge
       · exact unique_small B hrep hc hC hk g h hbS hbT hsmall
           (fun x s hs => bv x s (Icc_subset_Icc_right hb.2 hs))
           (fun x s hs => bw x s (Icc_subset_Icc_right hb.2 hs))
       let d := b-R
       have hd : d ∈ Icc 0 t := ⟨sub_nonneg.mpr hlarge.le, by unfold d; linarith [hb.2]⟩
       have he := ih d hd (by unfold d; push_cast at hbound; linarith)
       have gl := (translate (gauge g) (Icc_subset_Ico_right ht.2 hd)).1
       have hl := (translate (gauge h) (Icc_subset_Ico_right ht' hd)).1
       rw [← he] at hl
       have add (s) (hs : s ∈ Icc 0 R) : d+s ∈ Icc 0 t :=
         ⟨add_nonneg hd.1 hs.1, by unfold d; linarith [hb.2,hs.2]⟩
       have he' := unique_small B hrep hc hC hk gl hl (t := R)
          ⟨hr.le, by unfold d; linarith [hbS.2]⟩ (by unfold d; linarith) le_rfl
          (fun x s hs => bv x _ (add s hs)) (fun x s hs => bw x _ (add s hs))
       simpa only [show d+R = b by unfold d; ring] using he'
  obtain ⟨n, hn⟩ := exists_nat_gt (t/R)
  exact step n t ⟨ht.1,le_rfl⟩ ((div_lt_iff₀ hr).mp hn).le

theorem of_picard (B : Picard) : LocalTheory :=
  localTheory (short B.toIteration B.toClassical) (unique B.toIteration B.fromClassical)

#print axioms contraction
#print axioms fixed
#print axioms short
#print axioms unique
#print axioms of_picard

end
end LocalSlab
