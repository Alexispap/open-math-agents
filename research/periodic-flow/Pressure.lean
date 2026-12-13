import Endpoint

/-!
# The pressure tail, after testing Poisson's equation against the heat kernel

The time variable ρ below is the heat parameter. The fluid time s is fixed.
Absolute integrability is required on the whole half-line, independent of
the order of spatial integration. No decay of the periodic velocity is used.
-/
namespace Pressure
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open Breakdown.FarField.Internal.KernelL1 InnerProductSpace
noncomputable section
set_option maxHeartbeats 1000000

def term (f : Slab.Solution) (s : ℝ) (y : Space) (i j k : Fin 3) (ρ : ℝ) (z : Space) : ℝ :=
  heatKernelThird i j k ρ (y-z) * Slab.stress f s z j k

lemma measurable (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T)
    (y : Space) (i j k : Fin 3) : Measurable (Function.uncurry (term f s y i j k)) := by
  have hm := Slab.stress_measurable f ⟨hs.1.le, hs.2⟩
  have h : Measurable (fun z : Space => Slab.stress f s z j k) :=
    (measurable_pi_apply k).comp ((measurable_pi_apply j).comp hm)
  refine Measurable.mul ?_ (h.comp measurable_snd)
  change Measurable (fun q : ℝ × Space => heatKernelThird i j k q.1 (y-q.2))
  have hc (p : Prop) [Decidable p] (a : Fin 3) :
      Measurable (fun q : ℝ × Space => if p then (y-q.2) a else 0) := by
    split_ifs <;> fun_prop
  unfold heatKernelThird heatKernel
  have h₁ := hc (j = k) i
  have h₂ := hc (i = k) j
  have h₃ := hc (i = j) k
  fun_prop

theorem absolute (f : Slab.Solution) {s τ : ℝ} (hs : s ∈ Ioo 0 f.T)
    (hτ : 0 < τ) (y : Space) (i j k : Fin 3) :
    Integrable (Function.uncurry (term f s y i j k))
      ((volume.restrict (Ioi τ)).prod volume) := by
  obtain ⟨B,hB⟩ := Heat.bounded_slab f (t := s) ⟨hs.1.le,hs.2⟩
  obtain ⟨C,hC⟩ := heatKernelBounds_holds
  have hp : 0 ≤ C := by
    have hu := (abs_nonneg _).trans ((hC 1 zero_lt_one 0).2.2 i j k)
    simpa using hu
  let g (ρ : ℝ) (z : Space) := C * B^2 / (‖y-z‖ + √ρ)^4 * ρ⁻¹
  have hgi (ρ : ℝ) (hρ : 0 < ρ) : Integrable (g ρ) :=
    ((integrable_bound (C*B^2) (sqrt_pos_of_pos hρ)).comp_sub_left y).mul_const _
  have bound (ρ : ℝ) (hρ : 0 < ρ) (z : Space) : ‖term f s y i j k ρ z‖ ≤ g ρ z := by
    have ha := Slab.stress_bound f z (hB z s ⟨hs.1.le,le_rfl⟩)
    have hb : ‖Slab.stress f s z j k‖ ≤ B^2 :=
      (norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ j).trans ha)
    unfold term g
    rw [norm_mul, Real.norm_eq_abs]
    refine (mul_le_mul ((hC ρ hρ (y-z)).2.2 i j k) hb (norm_nonneg _) (by positivity)).trans ?_
    have hr := sqrt_pos_of_pos hρ
    have he : ρ ≤ (‖y-z‖ + √ρ)^2 := by nlinarith [sq_sqrt hρ.le, norm_nonneg (y-z)]
    have hd : 0 < ‖y-z‖ + √ρ := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left he (show 0 ≤ C * B^2 by positivity)]
  have hm := measurable f hs y i j k
  have hi (ρ : ℝ) (hρ : 0 < ρ) : Integrable (term f s y i j k ρ) :=
    (hgi ρ hρ).mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Eventually.of_forall (bound ρ hρ))
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
    exact hi ρ (hτ.trans hρ)
  let J := ∫ z : Space, (1 + ‖z‖) ^ (-(4 : ℝ))
  have hw := (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2:ℝ) < -1) hτ).const_mul (C*B^2*J)
  refine Integrable.mono' hw hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ hρ
  have hr := hτ.trans hρ
  rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
  refine (integral_mono (hi ρ hr).norm (hgi ρ hr) (bound ρ hr)).trans ?_
  unfold g
  rw [integral_mul_const, integral_sub_left_eq_self (fun z : Space => C * B^2 / (‖z‖ + √ρ)^4)
    volume y, integral_bound _ (sqrt_pos_of_pos hr), Real.sqrt_eq_rpow, Real.rpow_neg hr.le,
    show (3/2:ℝ) = 1/2+1 by norm_num, Real.rpow_add hr, Real.rpow_one]
  simp only [J, mul_inv, mul_assoc, le_refl]

def q (f : Slab.Solution) (s : ℝ) (y : Space) (i : Fin 3) (ρ : ℝ) :=
  (∫ z, heatKernel ρ (y-z) • gradient (f.p · s) z : Space) i

/-- Scalar differentiated identity. It suffices to test the pressure equation
against the derivative of a Gaussian. The heat parameter is strictly positive. -/
def PoissonTest (f : Slab.Solution) : Prop :=
  ∀ {s : ℝ}, s ∈ Ioo 0 f.T → ∀ y i, ∀ ρ > 0,
    HasDerivAt (q f s y i)
      (-(∑ j, ∑ k, ∫ z, term f s y i j k ρ z)) ρ

theorem scalar (f : Slab.Solution) (h : PoissonTest f) {s τ : ℝ}
    (hs : s ∈ Ioo 0 f.T) (hτ : 0 < τ) (y : Space) (i : Fin 3)
    (lim : Tendsto (q f s y i) atTop (𝓝 0)) :
    q f s y i τ = ∫ z, ∑ j : Fin 3, ∑ k : Fin 3,
      (∫ ρ in Ioi τ, heatKernelThird i j k ρ (y-z)) *
        Slab.stress f s z j k := by
  let W := term f s y i
  have ha (j k : Fin 3) := absolute f hs hτ y i j k
  have ht (j k : Fin 3) : IntegrableOn (fun ρ => ∫ z, W j k ρ z) (Ioi τ) :=
    (ha j k).integral_prod_left
  have hx (j k : Fin 3) : Integrable (fun z => ∫ ρ in Ioi τ, W j k ρ z) :=
    (ha j k).integral_prod_right
  have ht' (j : Fin 3) : IntegrableOn (fun ρ => ∑ k, ∫ z, W j k ρ z) (Ioi τ) :=
    integrable_finset_sum _ (fun k _ => ht j k)
  have hx' (j : Fin 3) : Integrable (fun z => ∑ k, ∫ ρ in Ioi τ, W j k ρ z) :=
    integrable_finset_sum _ (fun k _ => hx j k)
  have hI : IntegrableOn (fun ρ => ∑ j, ∑ k, ∫ z, W j k ρ z) (Ioi τ) :=
    integrable_finset_sum _ (fun j _ => ht' j)
  have hq := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun ρ (hρ : ρ ∈ Ici τ) => h hs y i ρ (hτ.trans_le hρ)) hI.neg lim
  rw [integral_neg, zero_sub, neg_inj] at hq
  rw [← hq]
  simp_rw [← integral_mul_const]
  change _ = ∫ z, ∑ j, ∑ k, ∫ ρ in Ioi τ, W j k ρ z
  rw [integral_finset_sum _ (fun j _ => ht' j), integral_finset_sum _ (fun j _ => hx' j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ (fun k _ => ht j k), integral_finset_sum _ (fun k _ => hx j k)]
  exact Finset.sum_congr rfl (fun k _ => integral_integral_swap (ha j k))

end
end Pressure

#print axioms Pressure.absolute
#print axioms Pressure.scalar
