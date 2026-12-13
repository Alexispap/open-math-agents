import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spatial increments of smooth periodic Navier–Stokes flows

Credit: @Alexispap (AI-assisted).

We prove H1 of the first-record reduction. We derive the integral formula
from the equations, including the pressure term and both endpoint limits.
In the final estimate, translate the tensor instead of differentiating the
projected kernel. The time lag costs only an integrable inverse square root.
We use the classical Gaussian representation of the Leray projection, also
used by Alpöge and Buckmaster (CertTorus). The kernel bounds are proved here.
No numerical data or result about singularities is assumed.
-/

/-!
Heat evolution and the whole-space kernel for the projected divergence.
We integrate against the periodic extension. All integrals use Lebesgue measure.
-/
noncomputable section
namespace Breakdown
open Real MeasureTheory Set
abbrev Space := EuclideanSpace ℝ (Fin 3)
def unitVector (j : Fin 3) : Space := EuclideanSpace.single j 1

namespace FarField

def heatKernel (a : ℝ) (z : Space) :=
  (4 * π * a)^(-(3/2:ℝ)) * exp (-(‖z‖^2)/(4*a))

def heatKernelThird (l m n : Fin 3) (a : ℝ) (z : Space) :=
  ((if m = n then z l else 0) + (if l = n then z m else 0) + (if l = m then z n else 0)) /
    (4*a^2) * heatKernel a z - z l * z m * z n / (8*a^3) * heatKernel a z

def lerayKernel (l m n : Fin 3) (a : ℝ) (z : Space) :=
  (if l = m then -(z n/(2*a)) * heatKernel a z else 0) +
    ∫ b in Ioi a, heatKernelThird l m n b z

def HeatKernelBounds : Prop :=
  ∃ A : ℝ, ∀ a > (0:ℝ), ∀ z : Space,
    heatKernel a z ≤ A/(‖z‖ + √a)^3 ∧
    (∀ n, |z n / (2*a) * heatKernel a z| ≤ A/(‖z‖ + √a)^4) ∧
    ∀ l m n, |heatKernelThird l m n a z| ≤ A/(‖z‖ + √a)^6

def LerayKernelMeasurable : Prop :=
  ∀ l m n, Measurable (fun p : ℝ × Space => lerayKernel l m n p.1 p.2)

def KernelL1Bound : Prop :=
  ∃ A : ℝ, ∀ l m n, ∀ a > (0:ℝ), Integrable (lerayKernel l m n a) ∧
    (∫ z, |lerayKernel l m n a z|) ≤ A * a^(-(1/2:ℝ))

namespace Internal.KernelL1

def profile (z : Space) := (1 + ‖z‖)^(-(4:ℝ))

lemma dilation (C : ℝ) {s : ℝ} (hs : 0 < s) :
    (fun z : Space => C/(‖z‖+s)^4) = fun z => C / s^4 * profile (s⁻¹ • z) := by
  funext z
  have hp : 0 < 1 + s⁻¹ * ‖z‖ := by positivity
  have hq : 0 < ‖z‖+s := by positivity
  rw [profile,norm_smul,Real.norm_of_nonneg (by positivity),Real.rpow_neg hp.le,
    Real.rpow_ofNat]
  field_simp
  ring

lemma integrable_bound (C : ℝ) {s : ℝ} (hs : 0 < s) :
    Integrable (fun z : Space => C/(‖z‖+s)^4) := by
  have hi : Integrable profile := integrable_one_add_norm (by simp; norm_num)
  rw [dilation C hs]
  exact (hi.comp_smul (inv_ne_zero hs.ne')).const_mul _

lemma integral_bound (C : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ z : Space, C/(‖z‖+s)^4) = C * (∫ z : Space, (1+‖z‖)^(-(4:ℝ))) * s⁻¹ := by
  change _ = C * (∫ z, profile z) * s⁻¹
  rw [dilation C hs, integral_const_mul, Measure.integral_comp_inv_smul volume profile s]
  simp [abs_of_pos hs]
  field_simp

end Internal.KernelL1
end FarField
end Breakdown
end

/-!
# Polynomial decay for the Gaussian and its spatial derivatives

After scaling by the square root of the time, the needed estimates reduce
to one inequality for a dimensionless variable. The monomial estimate below
allows us to reuse it for both terms of the third derivative.
-/

namespace Breakdown.FarField
open Real
noncomputable section

namespace HeatKernelEstimate.Internal

private lemma normalized (y : ℝ) (hy : 0 ≤ y) {m : ℕ} (hm : m ≤ 10) :
    (1+y)^m * exp (-(y^2 / 4)) ≤ 40^5 := by
  have h : (1+y)^2 ≤ 40 * exp (y^2 / 20) := by
    nlinarith only [sq_nonneg (y-1), add_one_le_exp (y^2 / 20)]
  have he : exp (y^2 / 20)^5 = exp (y^2 / 4) := by
    rw [← exp_nat_mul]
    congr 1
    norm_num
    ring
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  calc
    (1+y)^m ≤ (1+y)^10 := pow_le_pow_right₀ (le_add_of_nonneg_right hy) hm
    _ = ((1+y)^2)^5 := (pow_mul _ 2 5)
    _ ≤ (40 * exp (y^2 / 20))^5 := pow_le_pow_left₀ (sq_nonneg _) h 5
    _ = _ := by rw [mul_pow, he]

theorem pow_mul_gaussian_le (a s : ℝ) (ha : 0 ≤ a) (hs : 0 < s) (m : ℕ) (hm : m ≤ 10) :
    (a + s) ^ m * exp (-(a ^ 2) / (4 * s ^ 2)) ≤ 40 ^ 5 * s ^ m := by
  calc
    _ = ((1+a/s)^m * exp (-((a/s)^2/4))) * s^m := by
      rw [show a+s = (1+a/s)*s by field_simp; ring,
        show -(a^2)/(4*s^2) = -((a/s)^2/4) by field_simp,
        mul_pow, mul_right_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (normalized _ (div_nonneg ha hs.le) hm) (by positivity)

theorem heatKernel_eq (τ : ℝ) (hτ : 0 < τ) (x : Space) :
    heatKernel τ x = ((4 * π) ^ (3 / 2 : ℝ))⁻¹ * (√τ ^ 3)⁻¹ *
      exp (-(‖x‖ ^ 2) / (4 * √τ ^ 2)) := by
  have h : √τ ^ 3 = τ ^ (3 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, ← Real.rpow_mul_natCast hτ.le]
    norm_num
  rw [heatKernel, h, sq_sqrt hτ.le, Real.mul_rpow (by positivity) hτ.le,
    Real.rpow_neg (by positivity), Real.rpow_neg hτ.le]

private def A : ℝ := ((4*π)^(3/2:ℝ))⁻¹ * 40^5

private lemma moment {s : ℝ} (hs : 0 < s) (x : Space) {k : ℕ} (hk : 3+k ≤ 10) :
    heatKernel (s^2) x * (‖x‖+s)^(3+k) ≤ A*s^k := by
  let c := ((4*π)^(3/2:ℝ))⁻¹
  have hc : 0 ≤ c := by unfold c; positivity
  rw [heatKernel_eq _ (sq_pos_of_pos hs), sqrt_sq hs.le]
  calc
    _ = c * (s^3)⁻¹ * ((‖x‖+s)^(3+k) * exp (-(‖x‖^2)/(4*s^2))) := by
      unfold c
      ring
    _ ≤ c * (s^3)⁻¹ * (40^5 * s^(3+k)) := mul_le_mul_of_nonneg_left
      (pow_mul_gaussian_le _ _ (norm_nonneg x) hs _ hk) (by positivity)
    _ = A*s^k := by
      change _ = c * 40^5 * s^k
      rw [pow_add]
      field_simp

/-- A coefficient of degree n costs n Gaussian moments. The power k in
the denominator accounts for all moments above the spatial dimension. -/
private lemma monomial {s : ℝ} (hs : 0 < s) (x : Space)
    (n m k : ℕ) (hd : n+m = 3+k) (hk : 3+k ≤ 10)
    {u b : ℝ} (hb : 0 < b) (hu : |u| ≤ b*(‖x‖+s)^n) :
    |u/(b*s^k) * heatKernel (s^2) x| * (‖x‖+s)^m ≤ A := by
  have hp : 0 < heatKernel (s^2) x := by unfold heatKernel; positivity
  rw [abs_mul, abs_div, abs_of_pos hp, abs_of_pos (by positivity : 0 < b*s^k),
    div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc
    _ ≤ b*(‖x‖+s)^n * heatKernel (s^2) x * (‖x‖+s)^m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu hp.le) (by positivity)
    _ = b * (heatKernel (s^2) x * (‖x‖+s)^(3+k)) := by rw [← hd, pow_add]; ring
    _ ≤ b * (A*s^k) := mul_le_mul_of_nonneg_left (moment hs x hk) hb.le
    _ = _ := by ring

end HeatKernelEstimate.Internal
open HeatKernelEstimate.Internal

theorem heatKernelBounds_holds : HeatKernelBounds := by
  refine ⟨A+A, ?_⟩
  intro τ hτ x
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ τ = s^2 :=
    ⟨√τ, sqrt_pos.mpr hτ, (sq_sqrt hτ.le).symm⟩
  rw [sqrt_sq hs.le]
  have hA : A ≤ A+A := le_add_of_nonneg_right (by unfold A; positivity)
  have h : 0 < ‖x‖+s := by positivity
  have hc (i : Fin 3) : |x i| ≤ ‖x‖+s :=
    (PiLp.norm_apply_le x i).trans (le_add_of_nonneg_right hs.le)
  refine ⟨?_, ?_, ?_⟩
  · apply (le_div_iff₀ (pow_pos h 3)).mpr
    exact (by simpa using moment hs x (k := 0) (by decide) :
      heatKernel (s^2) x * (‖x‖+s)^3 ≤ A).trans hA
  · intro i
    apply (le_div_iff₀ (pow_pos h 4)).mpr
    refine le_trans (monomial hs x 1 4 2 rfl (by decide) (by norm_num : (0:ℝ) < 2) ?_) hA
    rw [pow_one]
    linarith only [hc i, h]
  · intro i j k
    have hm (l m n : Fin 3) : |if m = n then x l else 0| ≤ ‖x‖+s := by
      split
      · exact hc l
      · simpa only [abs_zero] using h.le
    have hb : |(if j = k then x i else 0) + (if i = k then x j else 0) +
        (if i = j then x k else 0)| ≤ 4*(‖x‖+s)^1 := by
      refine (abs_add_le _ _).trans ((add_le_add
        ((abs_add_le _ _).trans (add_le_add (hm i j k) (hm j i k))) (hm k i j)).trans ?_)
      rw [pow_one]
      linarith only [h]
    have hp : |x i * x j * x k| ≤ 8*(‖x‖+s)^3 := by
      rw [abs_mul, abs_mul]
      have hp := mul_le_mul (mul_le_mul (hc i) (hc j) (abs_nonneg _) h.le)
        (hc k) (abs_nonneg _) (by positivity)
      refine hp.trans ?_
      rw [← sq, ← pow_succ]
      exact le_mul_of_one_le_left (pow_pos h 3).le (by norm_num : (1:ℝ) ≤ 8)
    apply (le_div_iff₀ (pow_pos h 6)).mpr
    rw [heatKernelThird, ← pow_mul, ← pow_mul]
    refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (pow_pos h 6).le).trans ?_
    rw [add_mul]
    exact add_le_add (monomial hs x 1 6 4 rfl (by decide) (by norm_num) hb)
      (monomial hs x 3 6 6 rfl (by decide) (by norm_num) hp)

end
end Breakdown.FarField

/-!
# An integral estimate for the projected kernel

For a fixed heat parameter the third derivative costs two more powers of
length than the first derivative. Pay for those powers with the parameter,
integrate in space, and use Fubini to estimate the full tail at once.
-/

namespace Breakdown.FarField
open MeasureTheory Set Real Filter
noncomputable section

namespace Internal

lemma measurableThird (i j k : Fin 3) :
    Measurable (fun p : ℝ × Space => heatKernelThird i j k p.1 p.2) := by
  unfold heatKernelThird heatKernel
  split_ifs <;> fun_prop

lemma measurableFree (i j k : Fin 3) : Measurable (fun p : ℝ × Space =>
    if i = j then -(p.2 k / (2 * p.1)) * heatKernel p.1 p.2 else 0) := by
  unfold heatKernel
  split_ifs <;> fun_prop

theorem lerayKernel_measurable_all : LerayKernelMeasurable := by
  intro i j k
  let V (q : (ℝ × Space) × ℝ) :=
    if q.1.1 < q.2 then heatKernelThird i j k q.2 q.1.2 else 0
  have hV : Measurable V := by
    refine Measurable.ite (measurableSet_lt measurable_fst.fst measurable_snd)
      ((measurableThird i j k).comp (measurable_snd.prodMk measurable_fst.snd))
      measurable_const
  have he (p : ℝ × Space) :
      (∫ ρ in Ioi p.1, heatKernelThird i j k ρ p.2) = ∫ ρ, V (p,ρ) := by
    rw [← integral_indicator measurableSet_Ioi]
    simp [V,Set.indicator]
  unfold lerayKernel
  simp_rw [he]
  exact (measurableFree i j k).add hV.stronglyMeasurable.integral_prod_right'.measurable

namespace Mass

def J : ℝ := ∫ z : Space, (1 + ‖z‖)^(-(4:ℝ))
set_option maxHeartbeats 1500000 in

/-- The spatial integral at one heat parameter. -/
lemma third {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) (i j k : Fin 3)
    (h : ∀ z, |heatKernelThird i j k ρ z| ≤ C / (‖z‖ + √ρ)^6) :
    Integrable (heatKernelThird i j k ρ) ∧
    (∫ z, ‖heatKernelThird i j k ρ z‖) ≤ C*J*ρ^(-(3/2:ℝ)) := by
  have hr := sqrt_pos.2 hρ
  have hi := KernelL1.integrable_bound (C/ρ) hr
  have hb (z : Space) :
      ‖heatKernelThird i j k ρ z‖ ≤ (C/ρ) / (‖z‖ + √ρ)^4 := by
    rw [Real.norm_eq_abs]
    refine (h z).trans ?_
    have hp : ρ ≤ (‖z‖ + √ρ)^2 :=
      (sq_sqrt hρ.le).symm.le.trans (pow_le_pow_left₀ hr.le
        (le_add_of_nonneg_left (norm_nonneg z)) 2)
    have hd : 0 < ‖z‖ + √ρ := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hp hC]
  have hm : Measurable (heatKernelThird i j k ρ) :=
    (measurableThird i j k).comp (measurable_const.prodMk measurable_id)
  have ht := hi.mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨ht,(integral_mono ht.norm hi hb).trans_eq ?_⟩
  rw [KernelL1.integral_bound _ hr,Real.sqrt_eq_rpow,Real.rpow_neg hρ.le,
    show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hρ,Real.rpow_one]
  unfold J
  simp only [div_eq_mul_inv,mul_inv]
  ring

/-- Integrate spatial norms first to justify swapping the two integrals. -/
lemma tail {C τ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (i j k : Fin 3)
    (h : ∀ ρ > 0, ∀ z, |heatKernelThird i j k ρ z| ≤ C / (‖z‖ + √ρ)^6) :
    Integrable (fun z => ∫ ρ in Ioi τ, heatKernelThird i j k ρ z) ∧
    (∫ z, ‖∫ ρ in Ioi τ, heatKernelThird i j k ρ z‖) ≤
      2*C*J*τ^(-(1/2:ℝ)) := by
  let F (p : ℝ × Space) := heatKernelThird i j k p.1 p.2
  let μ : Measure ℝ := volume.restrict (Ioi τ)
  have hm : Measurable F := measurableThird i j k
  have he : ∀ᵐ ρ ∂μ, 0 < ρ :=
    (ae_restrict_mem measurableSet_Ioi).mono (fun ρ hρ => hτ.trans hρ)
  have hp : -(3/2:ℝ) < -1 := by norm_num
  have hg : Integrable (fun ρ : ℝ => C*J*ρ^(-(3/2:ℝ))) μ :=
    (integrableOn_Ioi_rpow_of_lt hp hτ).const_mul _
  have hb : ∀ᵐ ρ ∂μ, (∫ z, ‖F (ρ,z)‖) ≤ C*J*ρ^(-(3/2:ℝ)) :=
    he.mono (fun ρ hρ => (third hC hρ i j k (h ρ hρ)).2)
  have hi : Integrable F (μ.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_,?_⟩
    · exact he.mono (fun ρ hρ => (third hC hρ i j k (h ρ hρ)).1)
    · refine hg.mono' hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable ?_
      filter_upwards [hb] with ρ hρ
      rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      exact hρ
  refine ⟨hi.integral_prod_right, ?_⟩
  calc
    _ ≤ ∫ z, ∫ ρ, ‖F (ρ,z)‖ ∂μ :=
      integral_mono hi.integral_prod_right.norm hi.integral_norm_prod_right
        (fun z => norm_integral_le_integral_norm _)
    _ = ∫ ρ, (∫ z, ‖F (ρ,z)‖) ∂μ :=
      (integral_prod_symm _ hi.norm).symm.trans (integral_prod _ hi.norm)
    _ ≤ ∫ ρ, C*J*ρ^(-(3/2:ℝ)) ∂μ := integral_mono_ae hi.integral_norm_prod_left hg hb
    _ = _ := by
      unfold μ
      rw [integral_const_mul,integral_Ioi_rpow_of_lt hp hτ,
        show -(3/2:ℝ)+1 = -(1/2:ℝ) by norm_num]
      ring

lemma free {C τ : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (i j k : Fin 3)
    (h : ∀ z : Space, |z k / (2*τ) * heatKernel τ z| ≤ C / (‖z‖ + √τ)^4) :
    let A := fun z : Space => if i = j then -(z k / (2*τ)) * heatKernel τ z else 0
    Integrable A ∧ (∫ z, ‖A z‖) ≤ C*J*τ^(-(1/2:ℝ)) := by
  intro A
  have hi := KernelL1.integrable_bound C (sqrt_pos.2 hτ)
  have hb (z : Space) : ‖A z‖ ≤ C / (‖z‖ + √τ)^4 := by
    by_cases he : i = j
    · simpa only [A,if_pos he, neg_mul,norm_neg, Real.norm_eq_abs] using h z
    · simp only [A,if_neg he,norm_zero]
      positivity
  have hm : Measurable A := (measurableFree i j k).comp (measurable_const.prodMk measurable_id)
  have hf := hi.mono' hm.aestronglyMeasurable (Eventually.of_forall hb)
  refine ⟨hf,(integral_mono hf.norm hi hb).trans_eq ?_⟩
  rw [KernelL1.integral_bound _ (sqrt_pos.2 hτ), Real.sqrt_eq_rpow,Real.rpow_neg hτ.le]
  rfl

end Mass
end Internal

theorem kernelL1 (h : HeatKernelBounds) : KernelL1Bound := by
  obtain ⟨C,hC⟩ := h
  refine ⟨3*C*Internal.Mass.J,fun i j k τ hτ => ?_⟩
  have hp : 0 ≤ C := by
    have hu := (abs_nonneg _).trans ((hC 1 zero_lt_one 0).2.1 k)
    simpa using hu
  obtain ⟨hA,hA'⟩ := Internal.Mass.free hp hτ i j k (fun z => (hC τ hτ z).2.1 k)
  obtain ⟨hB,hB'⟩ := Internal.Mass.tail hp hτ i j k
    (fun ρ hρ z => (hC ρ hρ z).2.2 i j k)
  refine ⟨hA.add hB, ?_⟩
  simp_rw [← Real.norm_eq_abs]
  refine (integral_mono (hA.add hB).norm (hA.norm.add hB.norm)
    (fun z => norm_add_le _ _)).trans ?_
  erw [integral_add hA.norm hB.norm]
  exact (add_le_add hA' hB').trans_eq (by ring)

end
end Breakdown.FarField

noncomputable section
namespace Breakdown.FarField
open MeasureTheory Real

def kernelConv (a : ℝ) (W : Space → Fin 3 → Fin 3 → ℝ) (y : Space) : Space :=
  ∑ l : Fin 3, (∫ z, ∑ m, ∑ n, lerayKernel l m n a (y-z) * W z m n) • unitVector l

/-- Each component contributes at most the kernel mass times the tensor bound. -/
theorem sum_bound (h : KernelL1Bound) :
    ∃ B : ℝ, ∀ a > (0:ℝ), ∀ W : Space → Fin 3 → Fin 3 → ℝ, Measurable W →
    ∀ A : ℝ, (∀ z, ‖W z‖ ≤ A) → ∀ y, ‖kernelConv a W y‖ ≤ B * a^(-(1/2:ℝ)) * A := by
  obtain ⟨C,hC⟩ := h
  refine ⟨27*C, ?_⟩
  intro a ha W hw A hA y
  have hp := (norm_nonneg _).trans (hA y)
  let d := C*a^(-(1/2:ℝ))*A
  let G (l m n : Fin 3) (z : Space) := lerayKernel l m n a (y-z) * W z m n
  have each (l m n) : Integrable (G l m n) ∧ ‖∫ z, G l m n z‖ ≤ d := by
    obtain ⟨hi,hb⟩ := hC l m n a ha
    have hu := (hi.comp_sub_left y).abs.mul_const A
    have he (z : Space) : ‖G l m n z‖ ≤ |lerayKernel l m n a (y-z)| * A := by
      unfold G
      rw [norm_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ n).trans
        ((norm_le_pi_norm _ m).trans (hA z))) (abs_nonneg _)
    have hm := ((measurable_pi_apply n).comp ((measurable_pi_apply m).comp hw))
    refine ⟨hu.mono' ((hi.comp_sub_left y).aestronglyMeasurable.mul
      hm.aestronglyMeasurable) (Filter.Eventually.of_forall he), ?_⟩
    refine (norm_integral_le_of_norm_le hu (Filter.Eventually.of_forall he)).trans ?_
    rw [integral_mul_const, integral_sub_left_eq_self (fun z => |lerayKernel l m n a z|) volume y]
    exact mul_le_mul_of_nonneg_right hb hp
  have row (l : Fin 3) :
      ‖(∫ z, ∑ m, ∑ n, G l m n z) • unitVector l‖ ≤ 9 * d := by
    rw [norm_smul, show ‖unitVector l‖ = 1 by simp [unitVector], mul_one]
    rw [integral_finset_sum _ (fun m _ => integrable_finset_sum _ (fun n _ => (each l m n).1))]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _m : Fin 3, ∑ _n : Fin 3, d := by
        refine Finset.sum_le_sum fun m _ => ?_
        rw [integral_finset_sum _ (fun n _ => (each l m n).1)]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => (each l m n).2)
      _ = _ := by simp; ring
  unfold kernelConv
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun l _ => row l)).trans ?_)
  simp [d]
  exact le_of_eq (by ring)
end Breakdown.FarField
end

noncomputable section
namespace Breakdown
def divergenceAt (u : Space → Space) (z : Space) :=
  ∑ l, fderiv ℝ u z (unitVector l) l

def sumSecondPartialsAt (u : Space → Space) (z : Space) :=
  ∑ l, iteratedFDeriv ℝ 2 u z ![unitVector l, unitVector l]

def gradientAt (p : Space → ℝ) (z : Space) :=
  ∑ l, fderiv ℝ p z (unitVector l) • unitVector l
end Breakdown
end

namespace FirstRecordBridge

open Breakdown NavierStokes InnerProductSpace Set ContDiff
open scoped Laplacian RealInnerProductSpace

theorem divergence_eq (w : Space → Space) (x : Space) :
    divergenceAt w x = divergence w x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  symm
  refine (LinearMap.trace_eq_matrix_trace ℝ e.toBasis (fderiv ℝ w x).toLinearMap).trans ?_
  unfold Matrix.trace divergenceAt
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rw [e.coe_toBasis_repr_apply, e.coe_toBasis]
  simp only [e, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, unitVector,
    ContinuousLinearMap.coe_coe]

theorem laplace_eq (w : Space → Space) (x : Space) :
    sumSecondPartialsAt w x = Δ w x := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  simp only [sumSecondPartialsAt, EuclideanSpace.basisFun_apply, unitVector]

theorem gradient_eq (q : Space → ℝ) (x : Space) (hq : DifferentiableAt ℝ q x) :
    gradientAt q x = gradient q x := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  refine Eq.trans ?_ (e.sum_repr (gradient q x))
  unfold gradientAt
  apply Finset.sum_congr rfl
  intro i _
  rw [OrthonormalBasis.repr_apply_apply, inner_gradient_right hq]
  simp only [e, EuclideanSpace.basisFun_apply, unitVector, starRingEnd_apply, star_trivial]

end FirstRecordBridge

namespace Duhamel
open MeasureTheory Set Breakdown
abbrev Kernel := ℝ → (Space → Fin 3 → Fin 3 → ℝ) → Space → Space

/-- Only the spatial operator bound is required, at positive time lags. -/
def KernelConvSup (k : Kernel) : Prop :=
  ∃ C : ℝ, ∀ τ : ℝ, 0 < τ → ∀ F : Space → Fin 3 → Fin 3 → ℝ, Measurable F → ∀ A : ℝ,
    (∀ z, ‖F z‖ ≤ A) → ∀ y, ‖k τ F y‖ ≤ C * τ ^ (-(1 / 2 : ℝ)) * A

/-- The singularity at the upper endpoint is integrable. -/
theorem time_mass (t r : ℝ) (hr : 0 < r) :
    (∫ s in (t-r^2)..t, (t-s) ^ (-(1/2 : ℝ))) = 2*r := by
  rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1/2 : ℝ))) t,
    sub_self, sub_sub_cancel]
  rw [integral_rpow (Or.inl (by norm_num : -(1:ℝ) < -(1/2 : ℝ)))]
  rw [show -(1/2 : ℝ) + 1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, Real.sqrt_zero, Real.sqrt_sq hr.le]
  ring

/-- No estimate at s = t is needed. The bound is A / sqrt(t - s) on the
open interval. -/
theorem time_bound {t r A : ℝ} (hr : 0 < r) (F : ℝ → Space)
    (hi : IntervalIntegrable F volume (t-r^2) t)
    (hb : ∀ s ∈ Ioo (t-r^2) t, ‖F s‖ ≤ A * (t-s)^(-(1/2 : ℝ))) :
    ‖∫ s in (t-r^2)..t, F s‖ ≤ 2*A*r := by
  have hi' := intervalIntegral.intervalIntegrable_rpow' (a := r^2) (b := 0)
    (by norm_num : -(1:ℝ) < -(1/2 : ℝ))
  have hg : IntervalIntegrable (fun s => A * (t-s)^(-(1/2 : ℝ))) volume (t-r^2) t := by
    simpa only [sub_zero] using (hi'.comp_sub_left t).const_mul A
  have hrt : t-r^2 ≤ t := sub_le_self _ (sq_nonneg r)
  calc
    _ ≤ ∫ s in (t-r^2)..t, ‖F s‖ := intervalIntegral.norm_integral_le_integral_norm hrt
    _ ≤ ∫ s in (t-r^2)..t, A * (t-s)^(-(1/2 : ℝ)) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hrt hi.norm hg hb
    _ = _ := by rw [intervalIntegral.integral_const_mul, time_mass t r hr]; ring

end Duhamel

namespace FirstRecordConclusion
open Breakdown Breakdown.FarField

noncomputable def signedKernel : Duhamel.Kernel :=
  fun a W y => -kernelConv a W y

theorem spatial : Duhamel.KernelConvSup signedKernel := by
  obtain ⟨B,hB⟩ := sum_bound (kernelL1 heatKernelBounds_holds)
  refine ⟨B, fun a ha W hw A hA y => ?_⟩
  rw [signedKernel,norm_neg]
  exact hB a ha W hw A hA y

end FirstRecordConclusion

namespace Slab
open Breakdown
open MeasureTheory Set NavierStokes InnerProductSpace ContDiff
open scoped Laplacian

structure Solution where
  u₀ : Space → Space
  init : InitialVelocityConditionPeriodic u₀
  T : ℝ
  pos : 0 < T
  v : Space → ℝ → Space
  p : Space → ℝ → ℝ
  eqn : (∀ x, ∀ t ∈ Ico 0 T, derivWithin (v x ·) (Ici 0) t + fderiv ℝ (v · t) x (v x t) =
          Δ (v · t) x - gradient (p · t) x) ∧
        (∀ x, ∀ t ∈ Ico 0 T, ∇⬝ (v · t) x = 0) ∧
        (∀ x, v x 0 = u₀ x) ∧
        ContDiffOn ℝ ∞ (↿v) (univ ×ˢ Ico 0 T) ∧
        ContDiffOn ℝ ∞ (↿p) (univ ×ˢ Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (v · t)) ∧
        (∀ t ∈ Ico 0 T, IsOnePeriodic (p · t))

noncomputable def stress (f : Solution) (s : ℝ) (z : Space) (i j : Fin 3) : ℝ :=
  f.v z s i * f.v z s j

/-- The kernel sign is included in k. The natural w is the heat evolution
of the solution from time t - r² to time t. -/
def OnFlow (f : Solution) (k : Duhamel.Kernel) : Prop :=
  ∃ L : ℝ, ∀ M : ℝ, 1 ≤ M → ∀ t ∈ Ico 0 f.T,
    (∀ y, ∀ s ∈ Icc 0 t, ‖f.v y s‖ ≤ M) →
    ∀ r ∈ Ioc (0 : ℝ) 1, r^2 ≤ t →
      ∃ w : Space → Space, (∀ x y, ‖w y - w x‖ ≤ (L*M/r) * ‖y-x‖) ∧
        ∀ y, IntervalIntegrable (fun s => k (t-s) (stress f s) y) volume (t-r^2) t ∧
          f.v y t = w y + ∫ s in (t-r^2)..t, k (t-s) (stress f s) y

theorem stress_measurable (f : Solution) {s : ℝ} (hs : s ∈ Ico 0 f.T) :
    Measurable (stress f s) := by
  have hc : ContinuousOn (fun x : Space => f.v x s) univ :=
    f.eqn.2.2.2.1.continuousOn.comp (f := fun x => (x,s))
      (continuous_id.prodMk continuous_const).continuousOn (fun _ _ => ⟨mem_univ _, hs⟩)
  have hc' := continuousOn_univ.mp hc
  have hi (i : Fin 3) : Continuous (fun x => f.v x s i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp hc'
  exact (continuous_pi fun i => continuous_pi fun j => (hi i).mul (hi j)).measurable

theorem stress_bound (f : Solution) {s M : ℝ} (z : Space) (hv : ‖f.v z s‖ ≤ M) :
    ‖stress f s z‖ ≤ M^2 := by
  have h (i : Fin 3) : ‖f.v z s i‖ ≤ M := (PiLp.norm_apply_le (f.v z s) i).trans hv
  refine (pi_norm_le_iff_of_nonneg (sq_nonneg M)).mpr fun i =>
    (pi_norm_le_iff_of_nonneg (sq_nonneg M)).mpr fun j => ?_
  rw [stress, norm_mul, sq]
  exact mul_le_mul (h i) (h j) (norm_nonneg _) ((norm_nonneg _).trans hv)

end Slab

/-!
# Uniform smoothing of the actual free term, including large and very small shifts

A finite-difference argument avoids any differentiation of the initial datum.
We use the Gaussian bounds and the integrable majorant proved below.
-/
namespace Heat
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Real
open Breakdown.FarField.Internal.KernelL1

noncomputable def C : ℝ := ((4 * π) ^ (3 / 2 : ℝ))⁻¹ * 40 ^ 5
noncomputable def maj (r : ℝ) (x : Space) := C / (‖x‖ + r)^4

lemma maj_nonneg {r : ℝ} (hr : 0 < r) (x : Space) : 0 ≤ maj r x := by
  unfold maj C
  positivity

lemma heat_pos {r : ℝ} (hr : 0 < r) (x : Space) : 0 < heatKernel (r^2) x := by
  rw [heatKernel_eq _ (sq_pos_of_pos hr), Real.sqrt_sq hr.le]
  positivity

lemma weighted {r : ℝ} (hr : 0 < r) (x : Space) :
    heatKernel (r^2) x * (‖x‖ + r) ≤ maj r x * r^2 := by
  have hh := pow_mul_gaussian_le ‖x‖ r (norm_nonneg _) hr 5 (by norm_num)
  rw [heatKernel_eq _ (sq_pos_of_pos hr), Real.sqrt_sq hr.le]
  have ha : 0 < ‖x‖ + r := by positivity
  unfold maj C
  field_simp
  rw [neg_div] at hh
  linarith only [hh]

lemma heat_bound {r : ℝ} (hr : 0 < r) (x : Space) :
    heatKernel (r^2) x ≤ maj r x * r := by
  apply le_of_mul_le_mul_right _ hr
  rw [mul_assoc, ← sq]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg x))
    (heat_pos hr x).le).trans (weighted hr x)

/-- A one-sided bound suffices. The two endpoints play interchangeable roles. -/
lemma shift {r : ℝ} (hr : 0 < r) (x y : Space) :
    heatKernel (r^2) x - heatKernel (r^2) y ≤ maj r x * ‖x-y‖ := by
  let d := ‖x-y‖
  have hd : 0 ≤ d := norm_nonneg _
  by_cases h : r ≤ d
  · have := (heat_bound hr x).trans (mul_le_mul_of_nonneg_left h (maj_nonneg hr x))
    exact (sub_le_self _ (heat_pos hr y).le).trans this
  let a := (‖x‖^2 - ‖y‖^2)/(4*r^2)
  have he : heatKernel (r^2) y = heatKernel (r^2) x * exp a := by
    unfold heatKernel
    rw [mul_assoc _ (exp _) (exp a), ← Real.exp_add]
    congr 2
    unfold a
    ring
  have hu : ‖y‖ ≤ ‖x‖ + d := by
    dsimp [d]
    linarith [norm_sub_norm_le y x, norm_sub_rev x y]
  have ha : 1 - exp a ≤ (‖x‖ + r) * d / r^2 := by
    apply le_trans (show 1 - exp a ≤ -a by linarith [Real.add_one_le_exp a])
    unfold a
    field_simp
    nlinarith [sq_le_sq.mpr (show |‖y‖| ≤ |‖x‖ + d| by
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]),
      mul_nonneg (norm_nonneg x) hd, mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hd]
  rw [he, ← mul_one_sub]
  refine (mul_le_mul_of_nonneg_left ha (heat_pos hr x).le).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hr)]
  have hw := mul_le_mul_of_nonneg_right (weighted hr x) hd
  dsimp [d] at *
  linarith only [hw]

lemma diff {r : ℝ} (hr : 0 < r) (x y z : Space) :
    |heatKernel (r^2) (y-z) - heatKernel (r^2) (x-z)| ≤
      (maj r (y-z) + maj r (x-z)) * ‖y-x‖ := by
  have h1 := shift hr (y-z) (x-z)
  have h2 := shift hr (x-z) (y-z)
  rw [sub_sub_sub_cancel_right] at h1 h2
  rw [norm_sub_rev] at h2
  exact abs_sub_le_iff.mpr ⟨h1.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (maj_nonneg hr _)) (norm_nonneg _)),
    h2.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (maj_nonneg hr _)) (norm_nonneg _))⟩

lemma integrable_free {r M : ℝ} (hr : 0 < r) {v : Space → Space} (hv : Continuous v)
    (hb : ∀ x, ‖v x‖ ≤ M) (x : Space) :
    Integrable (fun z => heatKernel (r^2) (x-z) • v z) := by
  have h : Continuous (fun z => heatKernel (r^2) (x-z) • v z) := by
    unfold heatKernel
    fun_prop
  refine ((((integrable_bound C hr).comp_sub_left x).mul_const r).mul_const M).mono'
    h.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (heat_pos hr _)]
  exact mul_le_mul (heat_bound hr _) (hb z) (norm_nonneg _) (mul_nonneg (maj_nonneg hr _) hr.le)

theorem lipschitz :
    ∃ L : ℝ, ∀ M : ℝ, 1 ≤ M → ∀ r : ℝ, 0 < r → ∀ v : Space → Space, Continuous v →
      (∀ x, ‖v x‖ ≤ M) → ∀ x y : Space,
      ‖(∫ z, heatKernel (r^2) (y-z) • v z) - (∫ z, heatKernel (r^2) (x-z) • v z)‖ ≤
        (L*M/r) * ‖y-x‖ := by
  let J := ∫ z : Space, (1 + ‖z‖) ^ (-(4 : ℝ))
  refine ⟨2*C*J,?_⟩
  intro M hm r hr v hv hb x y
  have hi (a : Space) : Integrable (fun z => maj r (a-z)) :=
    (integrable_bound C hr).comp_sub_left a
  have he (a : Space) : (∫ z, maj r (a-z)) = C * J * r⁻¹ := by
    rw [integral_sub_left_eq_self (maj r) volume a]
    exact integral_bound C hr
  rw [← integral_sub (integrable_free hr hv hb y) (integrable_free hr hv hb x)]
  refine le_trans (norm_integral_le_of_norm_le
    ((((hi y).add (hi x)).mul_const ‖y-x‖).mul_const M)
    (Filter.Eventually.of_forall fun z => ?_)) ?_
  · rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (diff hr x y z) (hb z) (norm_nonneg _)
      (mul_nonneg (add_nonneg (maj_nonneg hr _) (maj_nonneg hr _)) (norm_nonneg _))
  · simp only [Pi.add_apply, integral_mul_const, integral_add (hi y) (hi x), he]
    exact le_of_eq (by ring)

end Heat

/-!
# Duhamel formula from the backward heat path
The singular endpoint is treated by a one-sided limit. The integrability of
the nonlinear term follows from the spatial kernel bound and the derivative
identity on the open interval. No condition on the kernel at zero is used.
-/

namespace Mild
open Breakdown Breakdown.FarField FirstRecordConclusion
open Set MeasureTheory Filter Topology
open scoped Laplacian

noncomputable section

def heat (a : ℝ) (u : Space → Space) (y : Space) :=
  ∫ z, heatKernel a (y-z) • u z

def HeatLipschitz : Prop :=
  ∃ L : ℝ, ∀ M : ℝ, 1 ≤ M → ∀ r : ℝ, 0 < r →
    ∀ v : Space → Space, Continuous v → (∀ x, ‖v x‖ ≤ M) →
      ∀ x y, ‖heat (r^2) v y - heat (r^2) v x‖ ≤ (L*M/r) * ‖y-x‖

def path (f : Slab.Solution) (t : ℝ) (y : Space) (s : ℝ) :=
  heat (t-s) (f.v · s) y

def flux (f : Slab.Solution) (t : ℝ) (y : Space) (s : ℝ) :=
  signedKernel (t-s) (Slab.stress f s) y

def BackwardDerivative (f : Slab.Solution) : Prop :=
  ∀ t ∈ Ico 0 f.T, ∀ y, ∀ s ∈ Ioo 0 t, HasDerivAt (path f t y) (flux f t y s) s

def EndLimits (f : Slab.Solution) : Prop :=
  ∀ t ∈ Ico 0 f.T, ∀ y, ∀ a ∈ Ico 0 t,
    Tendsto (path f t y) (𝓝[>] a) (𝓝 (path f t y a)) ∧
    Tendsto (path f t y) (𝓝[<] t) (𝓝 (f.v y t))

theorem integrable_flux {f : Slab.Solution} (hd : BackwardDerivative f)
    {t r M : ℝ} (ht : t ∈ Ico 0 f.T) (hrt : r^2 ≤ t)
    (hv : ∀ y, ∀ s ∈ Icc 0 t, ‖f.v y s‖ ≤ M) (y : Space) :
    IntervalIntegrable (flux f t y) volume (t-r^2) t := by
  obtain ⟨C,hC⟩ := spatial
  have hi := intervalIntegral.intervalIntegrable_rpow' (a := r^2) (b := 0)
    (by norm_num : -(1:ℝ) < -(1/2 : ℝ))
  have hg : IntervalIntegrable (fun s => C * M^2 * (t-s)^(-(1/2 : ℝ))) volume (t-r^2) t := by
    simpa only [sub_zero] using (hi.comp_sub_left t).const_mul (C*M^2)
  have ha := sub_le_self t (sq_nonneg r)
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mpr
  have hg' := (intervalIntegrable_iff_integrableOn_Ioo_of_le ha).mp hg
  refine Integrable.mono' hg' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo ?_)
  · refine (aestronglyMeasurable_deriv (path f t y) _).congr
      (ae_restrict_of_forall_mem measurableSet_Ioo ?_)
    exact fun s hs => (hd t ht y s ⟨(sub_nonneg.mpr hrt).trans_lt hs.1, hs.2⟩).deriv
  · intro s hs
    have hs0 : 0 ≤ s := (sub_nonneg.mpr hrt).trans hs.1.le
    have hst : s ∈ Ico 0 f.T := ⟨hs0,hs.2.trans ht.2⟩
    have h := hC (t-s) (sub_pos.mpr hs.2) (Slab.stress f s)
      (Slab.stress_measurable f hst) (M^2)
      (fun z => Slab.stress_bound f z (hv z s ⟨hs0,hs.2.le⟩)) y
    exact h.trans_eq (by ring)

theorem representation (f : Slab.Solution) (hl : HeatLipschitz)
    (hd : BackwardDerivative f) (hlim : EndLimits f) :
    Slab.OnFlow f signedKernel := by
  obtain ⟨L,hL⟩ := hl
  refine ⟨L, ?_⟩
  intro M hm t ht hv r hr hrt
  have ha : t-r^2 ∈ Ico 0 t := ⟨sub_nonneg.mpr hrt, sub_lt_self _ (pow_pos hr.1 2)⟩
  have hc : ContinuousOn (fun x : Space => f.v x (t-r^2)) univ :=
    f.eqn.2.2.2.1.continuousOn.comp (f := fun x => (x,t-r^2))
       (continuous_id.prodMk continuous_const).continuousOn
       (fun _ _ => ⟨mem_univ _,ha.1,ha.2.trans ht.2⟩)
  refine ⟨heat (r^2) (f.v · (t-r^2)), hL M hm r hr.1 _ (continuousOn_univ.mp hc)
    (fun x => hv x _ ⟨ha.1,ha.2.le⟩), ?_⟩
  intro y
  have hI := integrable_flux hd ht hrt hv y
  obtain ⟨hx,hy⟩ := hlim t ht y _ ha
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ha.2
    (fun s hs => hd t ht y s ⟨ha.1.trans_lt hs.1,hs.2⟩) hI hx hy
  have he : path f t y (t-r^2) = heat (r^2) (f.v · (t-r^2)) y := by
    unfold path
    rw [sub_sub_cancel]
  rw [he] at eq
  exact ⟨hI, (sub_eq_iff_eq_add'.mp eq.symm)⟩

end
end Mild

/-!
# Backward heat path on a compact regular slab

Rescale before taking the endpoint limits. The majorant for dominated
convergence is now independent of the lag even at the terminal slice.
-/

namespace Heat
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Real
open Breakdown.FarField.Internal.KernelL1 Set Filter Topology
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

theorem mass : (∫ z, heatKernel 1 z) = 1 := by
  have he : heatKernel 1 = fun z : Space =>
      (4 * π) ^ (-(3/2 : ℝ)) * exp (-(1/4:ℝ) * ‖z‖^2) := by
    funext z
    unfold heatKernel
    rw [mul_one, mul_one]
    congr 2
    ring
  rw [he, integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  rw [finrank_euclideanSpace_fin, show π / (1 / 4) = 4 * π by ring, Real.rpow_neg (by positivity)]
  norm_num
  exact inv_mul_cancel₀ (by positivity)

theorem scale {r : ℝ} (hr : 0 < r) (z : Space) :
    heatKernel (r^2) (r • z) = (r^3)⁻¹ * heatKernel 1 z := by
  rw [heatKernel_eq _ (sq_pos_of_pos hr), Real.sqrt_sq hr.le, heatKernel_eq 1 zero_lt_one,
    Real.sqrt_one, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  rw [show -(r * ‖z‖)^2 / (4*r^2) = -‖z‖^2 / (4*(1:ℝ)^2) by field_simp]
  ring

theorem free_rescaled {r : ℝ} (hr : 0 < r) (v : Space → Space) (y : Space) :
    Mild.heat (r^2) v y = ∫ z, heatKernel 1 z • v (y - r • z) := by
  let g := fun z : Space => heatKernel (r^2) z • v (y-z)
  have changeVar := Measure.integral_comp_smul volume g r
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at changeVar
  have he : Mild.heat (r^2) v y = ∫ z, g z := by
    rw [← integral_sub_left_eq_self g volume y]
    simp only [Mild.heat, g, sub_sub_cancel]
  rw [he]
  have hg : (fun z => g (r • z)) =
      (fun z => (r^3)⁻¹ • (heatKernel 1 z • v (y-r • z))) := by
    funext z
    rw [show g (r • z) = heatKernel (r^2) (r • z) • v (y-r • z) from rfl,
      scale hr, mul_smul]
  rw [hg, integral_smul] at changeVar
  exact smul_right_injective _ (by positivity : (r^3)⁻¹ ≠ 0) changeVar.symm

theorem bounded_slab (f : Slab.Solution) {t : ℝ} (ht : t ∈ Ico 0 f.T) :
    ∃ B : ℝ, ∀ x, ∀ s ∈ Icc 0 t, ‖f.v x s‖ ≤ B := by
  have hc := compact_cell.prod (isCompact_Icc (a := (0:ℝ)) (b := t))
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (f := ↿f.v)
    (f.eqn.2.2.2.1.continuousOn.mono (fun _ hz =>
      ⟨mem_univ _,Icc_subset_Ico_right ht.2 hz.2⟩))
  refine ⟨B,?_⟩
  intro x s hs
  obtain ⟨y,hy,he⟩ := cell_rep (f.eqn.2.2.2.2.2.1 s (Icc_subset_Ico_right ht.2 hs)) x
  rw [← he]
  exact hB (y,s) ⟨hy,hs⟩

noncomputable def regularized (f : Slab.Solution) (t : ℝ) (y : Space) (s : ℝ) :=
  ∫ z, heatKernel 1 z • f.v (y - √(t-s) • z) s

theorem regularized_eq (f : Slab.Solution) (t : ℝ) (y : Space) {s : ℝ} (hs : s < t) :
    Mild.path f t y s = regularized f t y s := by
  have h := free_rescaled (Real.sqrt_pos.mpr (sub_pos.mpr hs)) (f.v · s) y
  rw [Real.sq_sqrt (sub_nonneg.mpr hs.le)] at h
  exact h

theorem regularized_self (f : Slab.Solution) (t : ℝ) (y : Space) :
    regularized f t y t = f.v y t := by
  simp only [regularized, sub_self, Real.sqrt_zero, zero_smul, sub_zero, integral_smul_const,
    mass, one_smul]

theorem regularized_continuous (f : Slab.Solution) {t : ℝ} (ht : t ∈ Ico 0 f.T) (y : Space) :
    ContinuousOn (regularized f t y) (Icc 0 t) := by
  obtain ⟨B,hB⟩ := bounded_slab f ht
  have hkg : Integrable (heatKernel 1) := by
    have hc : Continuous (heatKernel 1) := by unfold heatKernel; fun_prop
    refine (integrable_bound C zero_lt_one).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    have hz := heat_bound zero_lt_one z
    have hp := heat_pos zero_lt_one z
    rw [one_pow] at hz hp
    rw [Real.norm_eq_abs, abs_of_pos hp]
    exact hz.trans_eq (mul_one _)
  have hv := f.eqn.2.2.2.1.continuousOn
  intro s hs
  let g := fun (q : ℝ) (z : Space) => heatKernel 1 z • f.v (y - √(t-q) • z) q
  refine tendsto_integral_filter_of_dominated_convergence (F := g) (f := g s)
    (fun z => heatKernel 1 z * B) ?_ ?_ (hkg.mul_const B) ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hu : Continuous (fun x => f.v x q) := continuousOn_univ.mp
      (hv.comp (f := fun x => (x,q)) (continuous_id.prodMk continuous_const).continuousOn
        (fun _ _ => ⟨mem_univ _,Icc_subset_Ico_right ht.2 hq⟩))
    have hg : Continuous (g q) := by
      unfold g heatKernel
      apply Continuous.smul
      · fun_prop
      · exact hu.comp (continuous_const.sub (continuous_const.smul continuous_id))
    exact hg.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with q hq
    refine Filter.Eventually.of_forall fun z => ?_
    have hp := heat_pos zero_lt_one z
    rw [one_pow] at hp
    simp only [g, norm_smul, Real.norm_eq_abs, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_left (hB _ _ hq) hp.le
  · refine Filter.Eventually.of_forall fun z => ?_
    have hu : ContinuousOn (fun q => f.v (y - √(t-q) • z) q) (Icc 0 t) :=
      hv.comp (f := fun q => (y - √(t-q) • z,q)) (by fun_prop)
        (fun _ hq => ⟨mem_univ _, Icc_subset_Ico_right ht.2 hq⟩)
    exact tendsto_const_nhds.smul (hu s hs)

theorem endLimits (f : Slab.Solution) : Mild.EndLimits f := by
  intro t ht y a ha
  have hc := regularized_continuous f ht y
  constructor
  · rw [regularized_eq f t y ha.2]
    have sub : Icc 0 t ∈ 𝓝[>] a := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha.2)]
        with s hs hst
      exact ⟨ha.1.trans (le_of_lt hs), le_of_lt hst⟩
    have lim := (hc a ⟨ha.1,ha.2.le⟩).mono_of_mem_nhdsWithin sub
    apply Tendsto.congr' _ lim
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha.2)] with s hst
    exact (regularized_eq f t y hst).symm
  · rw [← regularized_self f t y]
    have sub : Icc 0 t ∈ 𝓝[<] t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (Ioi_mem_nhds (ha.1.trans_lt ha.2))] with s hs hst
      exact ⟨le_of_lt hst,le_of_lt hs⟩
    have lim := (hc t ⟨ht.1,le_rfl⟩).mono_of_mem_nhdsWithin sub
    apply Tendsto.congr' _ lim
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (regularized_eq f t y hs).symm

end Heat

/-!
# Differentiating the backward heat path
Use only positive times strictly before the terminal time for differentiation.
All scales stay in a compact subinterval of positive scales on a neighborhood.
-/

namespace Mild
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
open scoped Laplacian ContDiff

noncomputable section

def H (a : ℝ) (x : Space) :=
  (3/(2*a) - ‖x‖^2/(4*a^2))*heatKernel a x

def dt (f : Slab.Solution) (z : Space) (s : ℝ) :=
  fderiv ℝ (↿f.v) (z,s) (0,1)

def rhs (f : Slab.Solution) (z : Space) (s : ℝ) :=
  Δ (f.v · s) z - gradient (f.p · s) z - fderiv ℝ (f.v · s) z (f.v z s)

theorem kernel_deriv {t s : ℝ} (ht : s < t) (x : Space) :
    HasDerivAt (fun a => heatKernel (t-a) x) (H (t-s) x) s := by
  have hp : 0 < t-s := sub_pos.mpr ht
  have hd := (hasDerivAt_id' s).const_sub t
  have hi : 0 < 4 * π * (t-s) := by positivity
  have h₁ := (hd.const_mul (4 * π)).rpow_const (p := -(3/2 : ℝ)) (Or.inl hi.ne')
  have h₂ := ((hasDerivAt_const s (-(‖x‖ ^ 2))).div (hd.const_mul 4)
      (by dsimp; positivity)).exp
  refine (h₁.mul h₂).congr_deriv ?_
  unfold H heatKernel
  dsimp
  rw [Real.rpow_sub_one hi.ne']
  field_simp
  ring

theorem kernel_weight {r : ℝ} (hr : 0 < r) (x : Space) :
    heatKernel (r^2) x * (‖x‖+r)^2 ≤ Heat.maj r x * r^3 := by
  have hh := pow_mul_gaussian_le ‖x‖ r (norm_nonneg _) hr 6 (by norm_num)
  rw [heatKernel_eq _ (sq_pos_of_pos hr), Real.sqrt_sq hr.le]
  have ha : 0 < ‖x‖ + r := by positivity
  unfold Heat.maj Heat.C
  field_simp
  rw [neg_div] at hh
  linarith only [hh]

theorem H_bound {r : ℝ} (hr : 0 < r) (x : Space) :
    ‖H (r^2) x‖ ≤ 2 * Heat.maj r x / r := by
  have hp := Heat.heat_pos hr x
  have hm := Heat.maj_nonneg hr x
  have hs : heatKernel (r^2) x * ‖x‖^2 ≤ Heat.maj r x * r^3 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg x) (le_add_of_nonneg_right hr.le) 2) hp.le).trans
      (kernel_weight hr x)
  rw [H, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hp.le).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ 3/(2*r^2)),
      abs_of_nonneg (by positivity : 0 ≤ ‖x‖^2/(4*(r^2)^2))]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (Heat.heat_bound hr x) (sq_nonneg r),
    mul_nonneg hm (pow_pos hr 3).le]

theorem interior (f : Slab.Solution) (z : Space) {s : ℝ} (hs : s ∈ Ioo 0 f.T) :
    ContDiffAt ℝ ∞ (↿f.v) (z,s) := by
  apply f.eqn.2.2.2.1.contDiffAt
  exact mem_of_superset ((isOpen_univ.prod isOpen_Ioo).mem_nhds
    (show (z,s) ∈ univ ×ˢ Ioo 0 f.T from ⟨mem_univ _,hs⟩))
      (prod_mono (Subset.refl _) Ioo_subset_Ico_self)

theorem dt_deriv (f : Slab.Solution) (z : Space) {s : ℝ} (hs : s ∈ Ioo 0 f.T) :
    HasDerivAt (f.v z) (dt f z s) s :=
  ((interior f z hs).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s z).prodMk (hasDerivAt_id' s))

theorem dt_eq (f : Slab.Solution) (z : Space) {s : ℝ} (hs : s ∈ Ioo 0 f.T) :
    dt f z s = rhs f z s := by
  have hd := f.eqn.1 z s ⟨hs.1.le,hs.2⟩
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs.1), (dt_deriv f z hs).deriv] at hd
  exact eq_sub_of_add_eq hd

theorem dt_cont (f : Slab.Solution) {x : Space × ℝ} (hx : x.2 ∈ Ioo 0 f.T) :
    ContinuousAt (↿(dt f)) x :=
  ((interior f x.1 hx).continuousAt_fderiv (by simp)).clm_apply continuousAt_const

theorem dt_periodic (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T) :
    NavierStokes.IsOnePeriodic (dt f · s) := by
  intro z i
  have he : f.v (z + EuclideanSpace.single i 1) =ᶠ[𝓝 s] f.v z := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
    exact f.eqn.2.2.2.2.2.1 t ⟨ht.1.le,ht.2⟩ z i
  exact ((dt_deriv f _ hs).congr_of_eventuallyEq he.symm).unique (dt_deriv f z hs)

theorem slab_bound (f : Slab.Solution) {a b : ℝ} (ha : 0 < a) (hb : b < f.T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ∈ Icc a b, ∀ z, ‖f.v z s‖ ≤ B ∧ ‖dt f z s‖ ≤ B := by
  have hs {s} (h : s ∈ Icc a b) : s ∈ Ioo 0 f.T := ⟨ha.trans_le h.1,h.2.trans_lt hb⟩
  have hc := compact_cell.prod (isCompact_Icc (a := a) (b := b))
  obtain ⟨A,hA⟩ := hc.exists_bound_of_continuousOn (f := ↿f.v)
    (fun z hz => (interior f z.1 (hs hz.2)).continuousAt.continuousWithinAt)
  obtain ⟨D,hD⟩ := hc.exists_bound_of_continuousOn (f := ↿(dt f))
    (fun _ hz => (dt_cont f (hs hz.2)).continuousWithinAt)
  refine ⟨max 0 (max A D), le_max_left _ _, ?_⟩
  intro s h z
  obtain ⟨x,hx,he⟩ := cell_rep (f.eqn.2.2.2.2.2.1 s ⟨(hs h).1.le,(hs h).2⟩) z
  obtain ⟨y,hy,hy'⟩ := cell_rep (dt_periodic f (hs h)) z
  rw [← he, ← hy']
  exact ⟨(hA (x,s) ⟨hx,h⟩).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hD (y,s) ⟨hy,h⟩).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem majorant {a b s t B : ℝ} (hs : s ∈ Icc a b) (hb : b < t) (hB : 0 ≤ B)
    {u v : Space} (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) (x : Space) :
    ‖heatKernel (t-s) x • v + H (t-s) x • u‖ ≤
      Heat.maj (√(t-b)) x * ((√(t-a) + 2 / √(t-b)) * B) := by
  let r := √(t-s)
  have hlo : 0 < √(t-b) := sqrt_pos.2 (sub_pos.mpr hb)
  have lo : √(t-b) ≤ r := sqrt_le_sqrt (sub_le_sub_left hs.2 _)
  have hi : r ≤ √(t-a) := sqrt_le_sqrt (sub_le_sub_left hs.1 _)
  have hr := hlo.trans_le lo
  have cmp : Heat.maj r x ≤ Heat.maj (√(t-b)) x := by
    unfold Heat.maj Heat.C
    gcongr
  rw [← Real.sq_sqrt (sub_nonneg.mpr (hs.2.trans hb.le))]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Heat.heat_pos hr x)]
  calc
    _ ≤ (Heat.maj r x * r) * B + (2 * Heat.maj r x / r) * B :=
      add_le_add (mul_le_mul (Heat.heat_bound hr x) hv (norm_nonneg _)
        (mul_nonneg (Heat.maj_nonneg hr x) hr.le))
        (mul_le_mul (H_bound hr x) hu (norm_nonneg _)
          (div_nonneg (mul_nonneg (by norm_num) (Heat.maj_nonneg hr x)) hr.le))
    _ = Heat.maj r x * ((r + 2/r) * B) := by ring
    _ ≤ _ := by
      have hm := Heat.maj_nonneg hr x
      have hn := Heat.maj_nonneg hlo x
      gcongr

theorem path_deriv (f : Slab.Solution) {t : ℝ} (ht : t ∈ Ico 0 f.T)
    (y : Space) {s : ℝ} (hs : s ∈ Ioo 0 t) :
    HasDerivAt (path f t y)
        (∫ z, heatKernel (t-s) (y-z) • rhs f z s + H (t-s) (y-z) • f.v z s) s := by
  let a := s/2
  let b := (s+t)/2
  have ha : 0 < a := half_pos hs.1
  have hb : b < t := by unfold b; linarith [hs.2]
  have hi : s ∈ Icc a b := ⟨(half_lt_self hs.1).le,by unfold b; linarith [hs.2]⟩
  have hI : Icc a b ∈ 𝓝 s := Icc_mem_nhds (half_lt_self hs.1) (by unfold b; linarith [hs.2])
  have in_time {q : ℝ} (h : q ∈ Icc a b) : q ∈ Ioo 0 f.T :=
    ⟨ha.trans_le h.1, h.2.trans_lt (hb.trans ht.2)⟩
  obtain ⟨B,hB,hbounds⟩ := slab_bound f ha (hb.trans ht.2)
  let F (q : ℝ) (z : Space) := heatKernel (t-q) (y-z) • f.v z q
  let F' (q : ℝ) (z : Space) :=
    heatKernel (t-q) (y-z) • dt f z q + H (t-q) (y-z) • f.v z q
  have hc (q) (hq : q ∈ Icc a b) : Continuous (f.v · q) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact ((interior f z (in_time hq)).continuousAt.comp
      (f := fun z => (z,q)) (continuousAt_id.prodMk_nhds continuousAt_const))
  have hd : Continuous (dt f · s) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    exact ((dt_cont f (x := (z,s)) (in_time hi)).comp
      (f := fun z => (z,s)) (continuousAt_id.prodMk_nhds continuousAt_const))
  have hiF (q) (hq : q ∈ Icc a b) : Integrable (F q) := by
    have hu := sub_pos.mpr (hq.2.trans_lt hb)
    have h := Heat.integrable_free (sqrt_pos.2 hu) (hc q hq)
      (fun z => (hbounds q hq z).1) y
    rw [sq_sqrt hu.le] at h
    exact h
  have hiF' : Continuous (F' s) := by
    have hv := hc s hi
    change Continuous (fun z => heatKernel (t-s) (y-z) • (dt f · s) z +
      H (t-s) (y-z) • (f.v · s) z)
    refine Continuous.add (Continuous.smul ?_ hd) (Continuous.smul ?_ hv)
    · unfold heatKernel; fun_prop
    · unfold H heatKernel; fun_prop
  have hbound := ((Breakdown.FarField.Internal.KernelL1.integrable_bound Heat.C
    (sqrt_pos.2 (sub_pos.mpr hb))).comp_sub_left y).mul_const
      ((√(t-a) + 2 / √(t-b)) * B)
  have der : HasDerivAt (path f t y) (∫ z, F' s z) s := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hI
      (Filter.eventually_of_mem hI fun q hq => (hiF q hq).aestronglyMeasurable)
      (hiF s hi) hiF'.aestronglyMeasurable
      (Eventually.of_forall fun z q hq => majorant hq hb hB (hbounds q hq z).1
        (hbounds q hq z).2 (y-z)) hbound
      (Eventually.of_forall fun z q hq =>
        (kernel_deriv (hq.2.trans_lt hb) (y-z)).smul (dt_deriv f z (in_time hq)))).2
  refine der.congr_deriv ?_
  exact integral_congr_ae (Eventually.of_forall fun z => by
    unfold F'
    rw [dt_eq f z (in_time hi)])

def ProjectedSlice (f : Slab.Solution) : Prop :=
  ∀ t ∈ Ico 0 f.T, ∀ y, ∀ s ∈ Ioo 0 t,
    (∫ z, heatKernel (t-s) (y-z) • rhs f z s + H (t-s) (y-z) • f.v z s) = flux f t y s

theorem backward_of_projection (f : Slab.Solution) (h : ProjectedSlice f) :
    BackwardDerivative f :=
  fun t ht y s hs => (path_deriv f ht y hs).congr_deriv (h t ht y s hs)

end
end Mild

/-!
# Spatial integration by parts on a time slice
-/

namespace Mild
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open InnerProductSpace NavierStokes FirstRecordConclusion
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
open scoped Laplacian ContDiff RealInnerProductSpace
noncomputable section

def PressurePair (f : Slab.Solution) : Prop :=
  ∀ {s τ : ℝ}, s ∈ Ioo 0 f.T → 0 < τ → ∀ y : Space,
    (∫ z, heatKernel τ (y-z) • gradient (f.p · s) z) =
      ∑ i : Fin 3, (∫ z, ∑ j : Fin 3, ∑ k : Fin 3,
        (∫ ρ in Ioi τ, heatKernelThird i j k ρ (y-z)) *
          Slab.stress f s z j k) • unitVector i

structure SP (u : Space → Space) : Prop where
  smooth : ContDiff ℝ ∞ u
  per : IsOnePeriodic u

def D (i : Fin 3) (u : Space → Space) (z : Space) := fderiv ℝ u z (unitVector i)

def U (i : Fin 3) (u : Space → Space) (z : Space) := u z i • u z

variable {u : Space → Space}

lemma SP.diff (hu : SP u) : Differentiable ℝ u :=
  hu.smooth.differentiable (by simp)

lemma SP.directional (hu : SP u) (i : Fin 3) : SP (D i u) := by
  refine ⟨(hu.smooth.fderiv_right (by simp)).clm_apply contDiff_const, ?_⟩
  intro z j
  let c := EuclideanSpace.single j (1:ℝ)
  have he : (fun x => u (x+c)) = u := funext (fun x => hu.per x j)
  have hd := (hu.diff (z+c)).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const c)
  change HasFDerivAt (fun x => u (x+c)) _ z at hd
  rw [he] at hd
  exact congrArg (fun l : Space →L[ℝ] Space => l (unitVector i)) hd.fderiv.symm

lemma SP.tensor (hu : SP u) (i : Fin 3) : SP (U i u) := by
  refine ⟨(((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff).comp hu.smooth).smul hu.smooth, ?_⟩
  intro z j
  simp only [U, hu.per z j]

lemma SP.bounded (hu : SP u) : MemLp u ⊤ (volume : Measure Space) := by
  obtain ⟨B,hB⟩ := compact_cell.exists_bound_of_continuousOn hu.smooth.continuous.continuousOn
  refine memLp_top_of_bound hu.smooth.continuous.aestronglyMeasurable B
    (Eventually.of_forall fun z => ?_)
  obtain ⟨x,hx,he⟩ := cell_rep hu.per z
  exact he ▸ hB x hx

lemma SP.smul {g : Space → ℝ} (hu : SP u) (hg : Integrable g) :
    Integrable (fun z => g z • u z) := hg.smul_of_top_left hu.bounded

def K (a : ℝ) (y z : Space) := heatKernel a (y-z)

def K₁ (a : ℝ) (y : Space) (i : Fin 3) (z : Space) :=
  (y-z) i / (2*a) * K a y z

def K₂ (a : ℝ) (y : Space) (i : Fin 3) (z : Space) :=
  ((y-z) i ^ 2 / (4*a^2) - 1/(2*a)) * K a y z

variable {a : ℝ} (y : Space) (i : Fin 3)

lemma Kdiff : Differentiable ℝ (K a y) := by
  unfold K heatKernel
  simp_rw [← real_inner_self_eq_norm_sq]
  change Differentiable ℝ (fun z => _ * exp (-((innerSL ℝ (y-z)) (y-z)) / (4*a)))
  have hd : Differentiable ℝ (fun z : Space => y-z) := (differentiable_const _).sub differentiable_id
  have hn := (((innerSL ℝ (E := Space)).differentiable.comp hd).clm_apply hd)
  simp_rw [div_eq_mul_inv]
  exact ((hn.neg.mul_const ((4*a)⁻¹)).exp).const_mul _

lemma K₁diff : Differentiable ℝ (K₁ a y i) := by
  unfold K₁
  simp_rw [div_eq_mul_inv]
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp
    (differentiable_const y |>.sub (differentiable_id (𝕜 := ℝ)))).mul_const ((2*a)⁻¹)).mul (Kdiff (a := a) y)

lemma dK (z : Space) : fderiv ℝ (K a y) z (unitVector i) = K₁ a y i z := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) z).const_sub y
  have hn := (((innerSL ℝ).hasFDerivAt.comp z hd).clm_apply hd)
  have hh := ((hn.neg.mul_const ((4*a)⁻¹)).exp).const_mul ((4 * π * a) ^ (-(3/2:ℝ)))
  have he : K a y = (fun z => (4*π*a)^(-(3/2:ℝ)) *
      exp (-((innerSL ℝ (y-z)) (y-z)) * (4*a)⁻¹)) := by
    funext w
    simp only [K,heatKernel,innerSL_apply_apply, real_inner_self_eq_norm_sq, div_eq_mul_inv]
  rw [he]
  erw [hh.fderiv]
  simp only [Function.comp_apply, id_eq, Pi.neg_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.flip_apply]
  change (4*π*a)^(-(3/2:ℝ)) * (exp (-⟪y-z,y-z⟫ * (4*a)⁻¹) *
    ((4*a)⁻¹ * -(⟪y-z, -unitVector i⟫ + ⟪-unitVector i,y-z⟫))) = _
  rw [real_inner_self_eq_norm_sq, inner_neg_left, inner_neg_right]
  simp only [K₁,K,heatKernel,unitVector,EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, div_eq_mul_inv, starRingEnd_apply, star_trivial]
  ring

lemma dK₁ (z : Space) : fderiv ℝ (K₁ a y i) z (unitVector i) = K₂ a y i z := by
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub y)
  have hh := (hd.mul_const ((2*a)⁻¹)).mul ((Kdiff (a := a) y z).hasFDerivAt)
  have he : K₁ a y i = (fun z => (y-z) i * (2*a)⁻¹ * K a y z) := by
    funext w
    simp [K₁, div_eq_mul_inv]
  rw [he]
  erw [hh.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, dK]
  simp [K₂,K₁,unitVector,EuclideanSpace.single_apply,div_eq_mul_inv]
  ring

lemma Kint (ha : 0 < a) : Integrable (K a y) := by
  have hr := sqrt_pos.2 ha
  have h := (Breakdown.FarField.Internal.KernelL1.integrable_bound Heat.C hr).comp_sub_left y
  refine (h.mul_const (√a)).mono' (Kdiff y).continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [K, Real.norm_eq_abs, ← sq_sqrt ha.le, abs_of_pos (Heat.heat_pos hr _)]
  simpa only [Real.sqrt_sq hr.le] using Heat.heat_bound hr (y-z)

lemma K₁int (ha : 0 < a) : Integrable (K₁ a y i) := by
  obtain ⟨C,hC⟩ := heatKernelBounds_holds
  have h := (Breakdown.FarField.Internal.KernelL1.integrable_bound C (sqrt_pos.2 ha)).comp_sub_left y
  refine h.mono' (K₁diff y i).continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact (hC a ha (y-z)).2.1 i

lemma K₂int (ha : 0 < a) : Integrable (K₂ a y i) := by
  have hr := sqrt_pos.2 ha
  have h := (Breakdown.FarField.Internal.KernelL1.integrable_bound Heat.C hr).comp_sub_left y
  have hc : Continuous (K₂ a y i) := by unfold K₂ K heatKernel; fun_prop
  refine (h.mul_const (2/√a)).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  let r := √a
  let x := y-z
  have hp := Heat.heat_pos hr x
  have hm := Heat.maj_nonneg hr x
  have hs : heatKernel (r^2) x * (x i)^2 ≤ Heat.maj r x * r^3 :=
    (mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
      rw [abs_of_pos (by positivity : 0 < ‖x‖+r), ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x i).trans (le_add_of_nonneg_right hr.le))) hp.le).trans
        (kernel_weight hr x)
  change ‖((x i)^2 / (4*a^2) - 1/(2*a)) * heatKernel a x‖ ≤ Heat.maj r x * (2/r)
  have he : a = r^2 := (sq_sqrt ha.le).symm
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hp.le).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (x i)^2/(4*(r^2)^2)),
      abs_of_nonneg (by positivity : 0 ≤ 1/(2*r^2))]
  change 0 < r at hr
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right (Heat.heat_bound hr x) (sq_nonneg r),
    mul_nonneg hm (pow_pos hr 3).le]

lemma ibp (hu : SP u) (ha : 0 < a) :
    (∫ z, K a y z • D i u z) = -(∫ z, K₁ a y i z • u z) := by
  simp_rw [← dK]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (by simp_rw [dK]; exact hu.smul (K₁int y i ha))
    ((hu.directional i).smul (Kint y ha)) (hu.smul (Kint y ha)) (Kdiff y) hu.diff

lemma ibp₂ (hu : SP u) (ha : 0 < a) :
    (∫ z, K a y z • D i (D i u) z) = (∫ z, K₂ a y i z • u z) := by
  rw [ibp y i (hu.directional i) ha, neg_eq_iff_eq_neg]
  simp_rw [← dK₁]
  exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (by simp_rw [dK₁]; exact hu.smul (K₂int y i ha))
    ((hu.directional i).smul (K₁int y i ha)) (hu.smul (K₁int y i ha)) (K₁diff y i) hu.diff

lemma sum₂ (z : Space) (hu : SP u) : Δ u z = ∑ j : Fin 3, D j (D j u) z := by
  rw [← FirstRecordBridge.laplace_eq, sumSecondPartialsAt]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [iteratedFDeriv_succ_apply_right (n := 1),iteratedFDeriv_one_apply]
  have hd : Differentiable ℝ (fderiv ℝ u) :=
    (hu.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have he := (hd z).hasFDerivAt.clm_apply (hasFDerivAt_const (unitVector j) z)
  unfold D
  erw [he.fderiv]
  simp [Fin.init]

lemma vec_eq (v : Space) : ∑ j : Fin 3, v j • unitVector j = v := by
  have he := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  simpa only [unitVector,EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using he

lemma sumU (z : Space) (hu : SP u) (hdiv : divergenceAt u z = 0) :
    fderiv ℝ u z (u z) = ∑ j : Fin 3, D j (U j u) z := by
  have hp (j : Fin 3) : D j (U j u) z =
      u z j • D j u z + (D j u z) j • u z := by
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp z
      ((hu.diff z).hasFDerivAt)
    unfold D U
    erw [(hc.smul (hu.diff z).hasFDerivAt).fderiv]
    rfl
  simp_rw [hp]
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, show (∑ j, (D j u z) j) = 0 from hdiv,
    zero_smul, add_zero]
  have h := congrArg (fderiv ℝ u z) (vec_eq (u z))
  rw [map_sum] at h
  simp_rw [map_smul] at h
  exact h.symm

lemma sumK₂ (z : Space) : H a (y-z) = -(∑ j : Fin 3, K₂ a y j z) := by
  unfold H K₂ K
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.sum_div]
  have he : ‖y-z‖^2 = ∑ i, (y-z) i ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs]
  rw [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

lemma sp_v (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ico 0 f.T) : SP (f.v · s) :=
  ⟨contDiffOn_univ.mp (f.eqn.2.2.2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ hz => ⟨hz,hs⟩)),f.eqn.2.2.2.2.2.1 s hs⟩

lemma sp_p (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ico 0 f.T) : SP (gradient (f.p · s)) := by
  let p := (f.p · s)
  have hc : ContDiff ℝ ∞ p := contDiffOn_univ.mp
    (f.eqn.2.2.2.2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun z hz => ⟨hz,hs⟩))
  have hp : IsOnePeriodic p := f.eqn.2.2.2.2.2.2 s hs
  have he : gradient p = fun z => ∑ j : Fin 3,
      (fderiv ℝ p z (unitVector j)) • unitVector j :=
    funext fun z => (FirstRecordBridge.gradient_eq p z (hc.differentiable (by simp) z)).symm
  change SP (gradient p)
  rw [he]
  refine ⟨ContDiff.sum fun j _ =>
    ((hc.fderiv_right (by simp)).clm_apply contDiff_const).smul contDiff_const, ?_⟩
  intro z j
  let c := EuclideanSpace.single j (1:ℝ)
  have he : (fun x => p (x+c)) = p := funext (fun x => hp x j)
  have hd := (hc.differentiable (by simp) (z+c)).hasFDerivAt.comp z
    ((hasFDerivAt_id z).add_const c)
  change HasFDerivAt (fun x => p (x+c)) _ z at hd
  rw [he] at hd
  have hh : fderiv ℝ p (z+c) = fderiv ℝ p z := hd.fderiv.symm
  simp_rw [show EuclideanSpace.single j (1:ℝ) = c from rfl,hh]

def adv (a : ℝ) (y : Space) (u : Space → Space) (z : Space) :=
  ∑ j : Fin 3, K₁ a y j z • U j u z

lemma adv_int (ha : 0 < a) (hu : SP u) : Integrable (adv a y u) :=
  integrable_finset_sum _ fun j _ => (hu.tensor j).smul (K₁int y j ha)

lemma direct (f : Slab.Solution) {s : ℝ} (ha : 0 < a) (hs : s ∈ Ico 0 f.T) :
    (∫ z, heatKernel a (y-z) • rhs f z s + H a (y-z) • f.v z s) =
      (∫ z, adv a y (f.v · s) z) - (∫ z, heatKernel a (y-z) • gradient (f.p · s) z) := by
  let v := (f.v · s)
  have hu : SP v := sp_v f hs
  let A (j : Fin 3) (z : Space) := K a y z • D j (D j v) z
  let B (j : Fin 3) (z : Space) := K₂ a y j z • v z
  let C (j : Fin 3) (z : Space) := K a y z • D j (U j v) z
  let P (z : Space) := K a y z • gradient (f.p · s) z
  have ha' (j) (_ : j ∈ Finset.univ) : Integrable (A j) :=
    ((hu.directional j).directional j).smul (Kint y ha)
  have hb' (j) (_ : j ∈ Finset.univ) : Integrable (B j) := hu.smul (K₂int y j ha)
  have hc' (j) (_ : j ∈ Finset.univ) : Integrable (C j) :=
    ((hu.tensor j).directional j).smul (Kint y ha)
  have hp' : Integrable P := (sp_p f hs).smul (Kint y ha)
  have he (z) : heatKernel a (y-z) • rhs f z s + H a (y-z) • f.v z s =
      ((∑ j, A j z) - (∑ j, B j z)) - (∑ j, C j z) - P z := by
    have hd : divergenceAt v z = 0 := (FirstRecordBridge.divergence_eq v z).trans (f.eqn.2.1 z s hs)
    change K a y z • (Δ v z - gradient (f.p · s) z - fderiv ℝ v z (v z)) +
      H a (y-z) • v z = _
    rw [sum₂ z hu, sumU z hu hd, sumK₂, neg_smul]
    simp only [A,B,C,P,smul_sub,Finset.smul_sum,Finset.sum_smul]
    abel
  simp_rw [he]
  have hi := (integrable_finset_sum _ ha').sub (integrable_finset_sum _ hb')
  have hj := integrable_finset_sum _ hc'
  erw [integral_sub (hi.sub hj) hp', integral_sub hi hj,
    integral_sub (integrable_finset_sum _ ha') (integrable_finset_sum _ hb'),
    integral_finset_sum _ ha', integral_finset_sum _ hb', integral_finset_sum _ hc']
  unfold adv A B C P
  rw [integral_finset_sum _ (fun j _ => (hu.tensor j).smul (K₁int y j ha))]
  simp_rw [fun j => ibp₂ y j hu ha, fun j => ibp y j (hu.tensor j) ha]
  rw [Finset.sum_neg_distrib, sub_self, zero_sub,neg_neg]
  rfl

lemma split (f : Slab.Solution) {s : ℝ} (ha : 0 < a) (hs : s ∈ Ico 0 f.T) :
    (∑ i : Fin 3, (∫ z, ∑ j : Fin 3, ∑ k : Fin 3,
        (∫ ρ in Ioi a, heatKernelThird i j k ρ (y-z)) *
          Slab.stress f s z j k) • unitVector i) =
    kernelConv a (Slab.stress f s) y + (∫ z, adv a y (f.v · s) z) := by
  let v := (f.v · s)
  have hu : SP v := sp_v f hs
  let L (i : Fin 3) := EuclideanSpace.proj (𝕜 := ℝ) i
  let W (i : Fin 3) (z : Space) :=
    ∑ j : Fin 3, ∑ k : Fin 3, lerayKernel i j k a (y-z) * Slab.stress f s z j k
  obtain ⟨_,hk⟩ := kernelL1 heatKernelBounds_holds
  have hw (i) : Integrable (W i) := by
    refine integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun k _ => ?_
    have hi := (hu.tensor j).smul ((hk i j k a ha).1.comp_sub_left y)
    exact (L k).integrable_comp hi
  have he (i : Fin 3) (z : Space) :
      (∑ j : Fin 3, ∑ k : Fin 3, (∫ ρ in Ioi a, heatKernelThird i j k ρ (y-z)) *
          Slab.stress f s z j k) = W i z + L i (adv a y v z) := by
    unfold W lerayKernel adv
    simp_rw [add_mul, Finset.sum_add_distrib, map_sum, map_smul]
    have h (j : Fin 3) : (∑ k : Fin 3,
          (if i = j then -((y-z) k / (2*a)) * heatKernel a (y-z) else 0) *
          Slab.stress f s z j k) =
        if i = j then -(∑ k : Fin 3, K₁ a y k z • L i (U k v z)) else 0 := by
      by_cases h : i = j
      · subst j
        rw [if_pos rfl, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        change (if i = i then _ else _) * (v z i * v z k) =
          -(K₁ a y k z * (v z k * v z i))
        rw [if_pos rfl]
        unfold K₁ K
        ring
      · simp [h]
    simp_rw [h]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    abel
  simp_rw [he,fun i => integral_add (hw i) ((L i).integrable_comp (adv_int y ha hu)),
    fun i => (L i).integral_comp_comm (adv_int y ha hu), add_smul]
  rw [Finset.sum_add_distrib]
  exact congrArg (fun w => kernelConv a (Slab.stress f s) y + w)
    (vec_eq (∫ z, adv a y v z))

theorem projected (f : Slab.Solution) (hp : PressurePair f) : ProjectedSlice f := by
  intro t ht y s hs
  have ha := sub_pos.mpr hs.2
  have hi : s ∈ Ioo 0 f.T := ⟨hs.1, hs.2.trans ht.2⟩
  have hi' : s ∈ Ico 0 f.T := ⟨hi.1.le,hi.2⟩
  rw [direct y f ha hi', hp hi ha y, split y f ha hi']
  unfold flux signedKernel
  abel

theorem onFlow (f : Slab.Solution) (hp : PressurePair f) (hl : EndLimits f) :
    Slab.OnFlow f signedKernel :=
  representation f Heat.lipschitz (backward_of_projection f (projected f hp)) hl

end
end Mild

/-!
# Differentiating the heat convolution on a fixed spatial slice.
-/

namespace Mild
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
noncomputable section

lemma forward_kernel {a : ℝ} (ha : 0 < a) (x : Space) :
    HasDerivAt (fun ρ => heatKernel ρ x) (-H a x) a := by
  have hh := (kernel_deriv (t := 0) (s := -a) (by linarith) x).comp a (hasDerivAt_id' a).neg
  simpa [Function.comp_def] using hh

lemma neg_H (a : ℝ) (y z : Space) : -H a (y-z) = ∑ l, K₂ a y l z := by
  rw [sumK₂, neg_neg]

lemma heat_lap {u : Space → Space} (hu : SP u) {a : ℝ} (ha : 0 < a) (y : Space) :
    (∫ z, -H a (y-z) • u z) = (∫ z, K a y z • (∑ l, D l (D l u) z)) := by
  simp_rw [neg_H, Finset.sum_smul, Finset.smul_sum]
  rw [integral_finset_sum _ (fun j _ => hu.smul (K₂int y j ha)),
    integral_finset_sum _ (fun j _ => ((hu.directional j).directional j).smul (Kint y ha))]
  exact Finset.sum_congr rfl fun j _ => (ibp₂ y j hu ha).symm

lemma heat_deriv {u : Space → Space} (hu : SP u) {a : ℝ} (ha : 0 < a) (y : Space) :
    HasDerivAt (fun ρ => heat ρ u y) (∫ z, K a y z • (∑ l, D l (D l u) z)) a := by
  rw [← heat_lap hu ha]
  let F (ρ : ℝ) (z : Space) := K ρ y z • u z
  let G (ρ : ℝ) (z : Space) := -H ρ (y-z) • u z
  have hb := half_pos ha
  have hr := sqrt_pos.2 hb
  have hc : Continuous (G a) := by
    refine Continuous.smul ?_ hu.smooth.continuous
    unfold H heatKernel
    fun_prop
  have hn := Ioi_mem_nhds (half_lt_self ha)
  have hi := (Breakdown.FarField.Internal.KernelL1.integrable_bound Heat.C hr).comp_sub_left y
  obtain ⟨B,hB⟩ := compact_cell.exists_bound_of_continuousOn hu.smooth.continuous.continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G) hn
    (Filter.eventually_of_mem hn fun ρ hρ => (hu.smul (Kint y (hb.trans hρ))).aestronglyMeasurable)
    (hu.smul (Kint y ha)) hc.aestronglyMeasurable ?_ (hi.mul_const (2/√(a/2)*B)) ?_).2
  · refine Eventually.of_forall fun z ρ hρ => ?_
    obtain ⟨x,hx,he⟩ := cell_rep hu.per z
    have hz : ‖u z‖ ≤ B := he ▸ hB x hx
    have hp := hb.trans hρ
    have hle := sqrt_le_sqrt (le_of_lt (show a/2 < ρ from hρ))
    have hm := Heat.maj_nonneg hr (y-z)
    have hm' := Heat.maj_nonneg (sqrt_pos.2 hp) (y-z)
    have hm'' : Heat.maj (√ρ) (y-z) ≤ Heat.maj (√(a/2)) (y-z) := by
      unfold Heat.maj Heat.C
      gcongr
    change ‖-H ρ (y-z) • u z‖ ≤ Heat.maj (√(a/2)) (y-z) * _
    rw [norm_smul,norm_neg]
    have hh := H_bound (sqrt_pos.2 hp) (y-z)
    rw [sq_sqrt hp.le] at hh
    refine (mul_le_mul_of_nonneg_right hh (norm_nonneg _)).trans ?_
    rw [← mul_assoc,← mul_div_assoc,mul_comm _ (2:ℝ)]
    gcongr
  · refine Eventually.of_forall fun z ρ hρ => ?_
    exact (forward_kernel (hb.trans hρ) (y-z)).smul_const (u z)

end
end Mild

/-!
# The pressure Poisson identity on an interior time slice
We commute only derivatives taken at interior points. The resulting formula
keeps the third derivative on the quadratic velocity term.
-/
namespace Mild

open Breakdown MeasureTheory Set Real Topology Filter InnerProductSpace
open scoped Laplacian ContDiff RealInnerProductSpace
noncomputable section

def d (i : Fin 3) (q : Space → ℝ) (x : Space) := fderiv ℝ q x (unitVector i)
def π₃ (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i

variable {u : Space → Space} {p : Space → ℝ}

lemma two_le : minSmoothness ℝ 2 ≤ ∞ := by
  simp
  exact WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞)))

lemma commute {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {w : Space → F} (hw : ContDiff ℝ ∞ w) (i j : Fin 3) (z : Space) :
    fderiv ℝ (fun x => fderiv ℝ w x (unitVector i)) z (unitVector j) =
    fderiv ℝ (fun x => fderiv ℝ w x (unitVector j)) z (unitVector i) := by
  have hd := ((hw.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have he (k : Fin 3) := hd.clm_apply (hasFDerivAt_const (unitVector k) z)
  rw [(he i).fderiv,(he j).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.zero_apply, map_zero,zero_add,ContinuousLinearMap.flip_apply]
  exact hw.contDiffAt.isSymmSndFDerivAt two_le _ _

lemma D_comm (hu : SP u) (i j : Fin 3) (z : Space) :
    D i (D j u) z = D j (D i u) z := commute hu.smooth j i z

lemma D_coord (hu : SP u) (i j : Fin 3) (z : Space) :
    d i (fun x => u x j) z = (D i u z) j := by
  have he := (π₃ j).hasFDerivAt.comp z ((hu.diff z).hasFDerivAt)
  unfold d
  erw [he.fderiv]
  rfl

lemma scalar_sum (w : Fin 3 → Space → Space) (hw : ∀ j, SP (w j))
    (i : Fin 3) (z : Space) :
    d i (fun x => ∑ j, w j x j) z = ∑ j, (D i (w j) z) j := by
  have hd (j : Fin 3) (_ : j ∈ Finset.univ) : DifferentiableAt ℝ (fun x => w j x j) z :=
    (π₃ j).differentiableAt.comp z ((hw j).diff z)
  unfold d
  rw [fderiv_fun_sum hd, ContinuousLinearMap.sum_apply]
  exact Finset.sum_congr rfl fun j _ => D_coord (hw j) i j z

lemma D_sum (w : Fin 3 → Space → Space) (hw : ∀ j, SP (w j))
    (i : Fin 3) (z : Space) :
    D i (fun x => ∑ j, w j x) z = ∑ j, D i (w j) z := by
  unfold D
  rw [fderiv_fun_sum (fun j _ => (hw j).diff z), ContinuousLinearMap.sum_apply]

lemma solenoidal_D (hu : SP u) (hd : ∀ z, divergenceAt u z = 0) (i : Fin 3) (z : Space) :
    divergenceAt (D i u) z = 0 := by
  change (∑ j, (D j (D i u) z) j) = 0
  simp_rw [fun j => D_comm hu j i]
  rw [← scalar_sum (fun j => D j u) hu.directional i z]
  have he : (fun x => ∑ j, (D j u x) j) = (fun _ => 0) := funext hd
  rw [he,d,fderiv_fun_const]
  rfl

lemma SP.sum {w : Fin 3 → Space → Space} (h : ∀ j, SP (w j)) :
    SP (fun x => ∑ j, w j x) := by
  refine ⟨ContDiff.sum fun j _ => (h j).smooth,fun z i => ?_⟩
  exact Finset.sum_congr rfl fun j _ => (h j).per z i

lemma SP.sub {v : Space → Space} (hu : SP u) (hv : SP v) :
    SP (fun x => u x - v x) :=
  ⟨hu.smooth.sub hv.smooth, fun z i => by rw [hu.per z i,hv.per z i]⟩

lemma div_sum (w : Fin 3 → Space → Space) (hw : ∀ j, SP (w j)) (z : Space) :
    divergenceAt (fun x => ∑ j, w j x) z = ∑ j, divergenceAt (w j) z := by
  change (∑ i, π₃ i (D i (fun x => ∑ j, w j x) z)) = ∑ j, ∑ i, π₃ i (D i (w j) z)
  simp_rw [D_sum w hw, map_sum]
  exact Finset.sum_comm

lemma div_sub {v : Space → Space} (hu : SP u) (hv : SP v) (z : Space) :
    divergenceAt (fun x => u x - v x) z = divergenceAt u z - divergenceAt v z := by
  unfold divergenceAt
  rw [fderiv_fun_sub (hu.diff z) (hv.diff z),← Finset.sum_sub_distrib]
  rfl

lemma space_eq (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T)
    (i : Fin 3) (z : Space) :
    D i (f.v · s) z = fderiv ℝ (↿f.v) (z,s) (unitVector i,0) := by
  have hd := ((interior f z hs).differentiableAt (by simp)).hasFDerivAt.comp (f := fun x => (x,s)) z
    ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const s z))
  unfold D
  erw [hd.fderiv]
  rfl

lemma space_time (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T)
    (i : Fin 3) (z : Space) :
    HasDerivAt (fun t => D i (f.v · t) z) (D i (dt f · s) z) s := by
  have hd := ((interior f z hs).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have ht := hd.hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_const s z).prodMk (hasDerivAt_id' s))
  have hz := hd.hasFDerivAt.comp (f := fun x => (x,s)) z ((hasFDerivAt_id (𝕜 := ℝ) z).prodMk (hasFDerivAt_const s z))
  have hs' := hz.clm_apply (hasFDerivAt_const ((0,1) : Space × ℝ) z)
  refine ((ht.clm_apply (hasDerivAt_const s (unitVector i,0))).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [isOpen_Ioo.mem_nhds hs] with t h
    exact space_eq f h i z
  · unfold D dt
    erw [hs'.fderiv]
    simp only [map_zero,add_zero,ContinuousLinearMap.add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.zero_apply,zero_add,ContinuousLinearMap.flip_apply]
    exact (interior f z hs).isSymmSndFDerivAt two_le (0,1) (unitVector i,0)

lemma div_dt (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T) (z : Space) :
    divergenceAt (dt f · s) z = 0 := by
  have h (i : Fin 3) (_ : i ∈ Finset.univ) :
      HasDerivAt (fun t => π₃ i (D i (f.v · t) z)) (π₃ i (D i (dt f · s) z)) s :=
    (π₃ i).hasFDerivAt.comp_hasDerivAt s (space_time f hs i z)
  refine ((HasDerivAt.fun_sum h).congr_of_eventuallyEq ?_).unique (hasDerivAt_const s (0 : ℝ))
  filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
  exact ((FirstRecordBridge.divergence_eq (f.v · t) z).trans (f.eqn.2.1 z t ⟨ht.1.le,ht.2⟩)).symm

lemma grad_coord (hp : ContDiff ℝ ∞ p) (i : Fin 3) :
    (fun z => gradient p z i) = d i p := by
  funext z
  have hh := inner_gradient_right (x := unitVector i) (hp.differentiable (by simp) z)
  simpa only [unitVector,EuclideanSpace.inner_single_left, starRingEnd_apply,
    star_trivial,one_mul,d] using hh

lemma grad_comm (hp : ContDiff ℝ ∞ p) (hg : SP (gradient p)) (i j : Fin 3) :
    (fun z => (D i (gradient p) z) j) = (fun z => (D j (gradient p) z) i) := by
  funext z
  rw [← D_coord hg, ← D_coord hg, grad_coord hp, grad_coord hp]
  exact commute hp j i z

lemma grad_div (hp : ContDiff ℝ ∞ p) (hg : SP (gradient p)) (i : Fin 3) (z : Space) :
    d i (divergenceAt (gradient p)) z =
      π₃ i (∑ j, D j (D j (gradient p)) z) := by
  change d i (fun x => ∑ j, (D j (gradient p) x) j) z = _
  rw [scalar_sum (fun j => D j (gradient p)) hg.directional, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [D_comm hg,← D_coord (hg.directional i),grad_comm hp hg i j]
  exact D_coord (hg.directional j) j i z

def transport (u : Space → Space) (x : Space) := ∑ k, D k (U k u) x

lemma SP.transport (hu : SP u) : SP (Mild.transport u) :=
  SP.sum (fun k => (hu.tensor k).directional k)

lemma poisson_scalar (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T) :
    divergenceAt (gradient (f.p · s)) =
      (fun z => -divergenceAt (transport (f.v · s)) z) := by
  let v := (f.v · s)
  let p := (f.p · s)
  let L (x : Space) := ∑ j, D j (D j v) x
  have hs' : s ∈ Ico 0 f.T := ⟨hs.1.le,hs.2⟩
  have hv : SP v := sp_v f hs'
  have hg : SP (gradient p) := sp_p f hs'
  have hd (x) : divergenceAt v x = 0 :=
    (FirstRecordBridge.divergence_eq v x).trans (f.eqn.2.1 x s hs')
  have hl (j) := (hv.directional j).directional j
  have hL : SP L := SP.sum hl
  have hdiv (x) : divergenceAt L x = 0 := by
    unfold L
    rw [div_sum _ hl]
    exact Finset.sum_eq_zero fun j _ =>
      solenoidal_D (hv.directional j) (solenoidal_D hv hd j) j x
  have he : (dt f · s) = fun z => L z - gradient p z - transport v z := by
    funext z
    rw [dt_eq f z hs]
    change Δ v z - gradient p z - fderiv ℝ v z (v z) = _
    rw [sum₂ z hv, sumU z hv (hd z)]
    rfl
  funext z
  have h := div_dt f hs z
  rw [he, div_sub (hL.sub hg) hv.transport, div_sub hL hg, hdiv] at h
  change divergenceAt (gradient p) z = -divergenceAt (transport v) z
  linarith

lemma transport_div (hu : SP u) (i : Fin 3) (z : Space) :
    d i (divergenceAt (transport u)) z =
      ∑ j, ∑ k, (D i (D j (D k (U k u))) z) j := by
  change d i (fun x => ∑ j, (D j (transport u) x) j) z = _
  rw [scalar_sum (fun j => D j (transport u)) hu.transport.directional]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h (k) := (hu.tensor k).directional k
  have he : D j (transport u) = fun x => ∑ k, D j (D k (U k u)) x :=
    funext (D_sum _ h j)
  rw [he,D_sum _ (fun k => (h k).directional j)]
  change π₃ j (∑ k, D i (D j (D k (U k u))) z) = _
  rw [map_sum]
  rfl

theorem poisson (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T) (z : Space) :
    (∑ l, D l (D l (gradient (f.p · s))) z) =
      -∑ i, ∑ j, ∑ k, (D i (D j (D k (U k (f.v · s)))) z) j • unitVector i := by
  have h : s ∈ Ico 0 f.T := ⟨hs.1.le,hs.2⟩
  have hp : ContDiff ℝ ∞ (f.p · s) := contDiffOn_univ.mp
    (f.eqn.2.2.2.2.1.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hz => ⟨hz,h⟩))
  refine (vec_eq _).symm.trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := grad_div hp (sp_p f h) i z
  rw [poisson_scalar f hs] at he
  have he' : d i (fun x => -divergenceAt (transport (f.v · s)) x) z =
      -d i (divergenceAt (transport (f.v · s))) z := by
    unfold d
    rw [fderiv_fun_neg]
    rfl
  rw [he',transport_div (sp_v f h)] at he
  change π₃ i (∑ l, D l (D l (gradient (f.p · s))) z) • unitVector i = _
  rw [← he, neg_smul]
  simp only [Finset.sum_smul]

end
end Mild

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

set_option maxHeartbeats 1500000 in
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

/-!
# Large heat times

Integration by parts puts the derivative on the Gaussian. Boundedness
of the pressure on a single periodic slice suffices.
-/

namespace Pressure
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open Breakdown.FarField.Internal.KernelL1 InnerProductSpace Mild
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
open scoped ContDiff
noncomputable section

lemma uniform_bound {u : Space → Space} (hu : SP u) : ∃ B, 0 ≤ B ∧ ∀ z, ‖u z‖ ≤ B := by
  obtain ⟨B,hB⟩ := compact_cell.exists_bound_of_continuousOn hu.smooth.continuous.continuousOn
  refine ⟨max 0 B,le_max_left _ _, fun z => ?_⟩
  obtain ⟨x,hx,he⟩ := cell_rep hu.per z
  exact he ▸ (hB x hx).trans (le_max_right _ _)

lemma decay {u : Space → Space} (hu : SP u) (y : Space) (i : Fin 3) :
    Tendsto (fun ρ => ∫ z, K ρ y z • D i u z) atTop (𝓝 0) := by
  obtain ⟨B,hB,h⟩ := uniform_bound hu
  obtain ⟨C,hC⟩ := heatKernelBounds_holds
  let J := ∫ z : Space, (1 + ‖z‖) ^ (-(4 : ℝ))
  have hl := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop).const_mul (C*J*B)
  rw [mul_zero] at hl
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hl)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with ρ hρ
  have hr := sqrt_pos_of_pos hρ
  rw [ibp y i hu hρ, norm_neg]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := ((integrable_bound C hr).comp_sub_left y).mul_const B
  refine (integral_mono (hu.smul (K₁int y i hρ)).norm hi (fun z => ?_)).trans ?_
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul ((hC ρ hρ (y-z)).2.1 i) (h z) (norm_nonneg _)
      ((abs_nonneg _).trans ((hC ρ hρ (y-z)).2.1 i))
  · rw [integral_mul_const, integral_sub_left_eq_self (fun z : Space => C / (‖z‖ + √ρ)^4)
      volume y, integral_bound C hr]
    change C*J*(√ρ)⁻¹*B ≤ C*J*B*(√ρ)⁻¹
    exact le_of_eq (by ring)

theorem limit (f : Slab.Solution) {s : ℝ} (hs : s ∈ Ioo 0 f.T)
    (y : Space) (i : Fin 3) : Tendsto (q f s y i) atTop (𝓝 0) := by
  have hs' : s ∈ Ico 0 f.T := ⟨hs.1.le,hs.2⟩
  let p := (f.p · s)
  let v (j : Fin 3) (z : Space) := p z • unitVector j
  have hp : ContDiff ℝ ∞ p := f.eqn.2.2.2.2.1.comp_contDiff
    (contDiff_id.prodMk contDiff_const) (fun z => ⟨mem_univ _,hs'⟩)
  have hv (j : Fin 3) : SP (v j) :=
    ⟨hp.smul contDiff_const, fun z k => congrArg (· • unitVector j) (f.eqn.2.2.2.2.2.2 s hs' z k)⟩
  have he (z : Space) : gradient p z = ∑ j : Fin 3, D j (v j) z := by
    rw [← FirstRecordBridge.gradient_eq p z (hp.differentiable (by simp) z), gradientAt]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd := ((hp.differentiable (by simp) z).hasFDerivAt).smul_const (unitVector j)
    unfold D v
    rw [hd.fderiv]
    simp
  have ht : Tendsto (fun ρ => ∑ j : Fin 3, ∫ z, K ρ y z • D j (v j) z)
      atTop (𝓝 0) := by
    simpa using tendsto_finset_sum Finset.univ (fun j _ => decay (hv j) y j)
  have hvlim : Tendsto (fun ρ => ∫ z, K ρ y z • gradient p z) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with ρ hρ
    simp_rw [he,Finset.smul_sum]
    exact (integral_finset_sum _ (fun j _ => ((hv j).directional j).smul (Kint y hρ))).symm
  exact (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).continuousAt.tendsto.comp hvlim

theorem pair (f : Slab.Solution) (h : PoissonTest f) : PressurePair f := by
  intro s τ hs hτ y
  simp_rw [← scalar f h hs hτ y _ (limit f hs y _)]
  exact (vec_eq _).symm

end
end Pressure

/-!
# Three integrations by parts for the mixed spatial derivatives

All derivatives are in the integration variable z, so the third derivative
has the opposite sign from the one used in the Leray kernel.
-/

namespace Pressure
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open Breakdown.FarField.Internal.KernelL1 InnerProductSpace Mild
noncomputable section

def mixed (a : ℝ) (y : Space) (i j : Fin 3) (z : Space) :=
  (y-z) i / (2*a) * K₁ a y j z - (if i = j then 1 else 0) / (2*a) * K a y z

variable {a : ℝ} (y : Space) (i j k : Fin 3)

lemma coord_deriv (z : Space) :
    HasFDerivAt (fun z : Space => (y-z) i / (2*a))
      (-(2*a)⁻¹ • EuclideanSpace.proj (𝕜 := ℝ) i) z := by
  have hd := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub y)
  have he : (fun z : Space => (y-z) i / (2*a)) =
      (fun z => (EuclideanSpace.proj (𝕜 := ℝ) i ∘ (fun z => y-z)) z * (2*a)⁻¹) := by
    funext w
    simp [div_eq_mul_inv]
  rw [he]
  convert hd.mul_const ((2*a)⁻¹) using 1
  ext w
  simp [mul_comm]

lemma mixed_diff : Differentiable ℝ (mixed a y i j) :=
  fun z => ((coord_deriv y i z).differentiableAt.mul (K₁diff y j z)).sub
    ((Kdiff y z).const_mul _)

lemma first (z : Space) :
    fderiv ℝ (K₁ a y i) z (unitVector j) = mixed a y i j z := by
  have hd := (coord_deriv (a := a) y i z).mul ((Kdiff (a := a) y z).hasFDerivAt)
  unfold K₁
  erw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, dK]
  simp [mixed, unitVector, EuclideanSpace.single_apply, div_eq_mul_inv]
  split_ifs <;> ring

set_option maxHeartbeats 1500000 in
lemma second (z : Space) :
    fderiv ℝ (mixed a y i j) z (unitVector k) = -heatKernelThird i j k a (y-z) := by
  have hd := ((coord_deriv (a := a) y i z).mul ((K₁diff (a := a) y j z).hasFDerivAt)).sub
    (((Kdiff (a := a) y z).hasFDerivAt).const_mul ((if i = j then 1 else 0) / (2*a)))
  unfold mixed
  erw [hd.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, first, dK]
  simp [mixed,K₁,K,unitVector,EuclideanSpace.single_apply,heatKernelThird,div_eq_mul_inv]
  split_ifs <;> ring

lemma mixed_int (ha : 0 < a) : Integrable (mixed a y i j) := by
  have hm := (((K₂int y i ha).add (K₂int y j ha)).add ((Kint y ha).const_mul (2/a)))
  refine hm.mono' (mixed_diff y i j).continuous.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  have hk : 0 < K a y z := by
    unfold K
    rw [← sq_sqrt ha.le]
    exact Heat.heat_pos (sqrt_pos_of_pos ha) _
  change |mixed a y i j z| ≤ K₂ a y i z + K₂ a y j z + 2/a * K a y z
  have hp := mul_pos ha hk
  unfold mixed K₁ K₂
  rw [abs_le]
  split_ifs <;> constructor <;> field_simp <;>
    nlinarith [mul_nonneg (sq_nonneg ((y-z) i - (y-z) j)) hk.le,
      mul_nonneg (sq_nonneg ((y-z) i + (y-z) j)) hk.le,
      mul_nonneg (sq_nonneg ((y-z) i)) hk.le, mul_nonneg (sq_nonneg ((y-z) j)) hk.le]

lemma third_int (ha : 0 < a) :
    Integrable (fun z => heatKernelThird i j k a (y-z)) := by
  obtain ⟨C,hC⟩ := heatKernelBounds_holds
  have hp : 0 ≤ C := by
    have hu := (abs_nonneg _).trans ((hC 1 zero_lt_one 0).2.2 i j k)
    simpa using hu
  have hm : Continuous (fun z => heatKernelThird i j k a (y-z)) := by
    unfold heatKernelThird heatKernel
    split_ifs <;> fun_prop
  have hr := sqrt_pos_of_pos ha
  refine (((integrable_bound C hr).comp_sub_left y).mul_const a⁻¹).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  refine ((hC a ha (y-z)).2.2 i j k).trans ?_
  have hd : 0 < ‖y-z‖ + √a := by positivity
  have he : a ≤ (‖y-z‖ + √a)^2 := by nlinarith [sq_sqrt ha.le, norm_nonneg (y-z)]
  field_simp
  exact mul_le_mul_of_nonneg_left he hp

theorem ibp₃ {u : Space → Space} (hu : SP u) (ha : 0 < a) :
    (∫ z, K a y z • D i (D j (D k u)) z) =
      (∫ z, heatKernelThird i j k a (y-z) • u z) := by
  rw [ibp y i ((hu.directional k).directional j) ha]
  have h₁ : (∫ z, K₁ a y i z • D j (D k u) z) = -(∫ z, mixed a y i j z • D k u z) := by
    simp_rw [← first]
    exact integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (by simp_rw [first]; exact (hu.directional k).smul (mixed_int y i j ha))
      (((hu.directional k).directional j).smul (K₁int y i ha))
      ((hu.directional k).smul (K₁int y i ha)) (K₁diff y i) (hu.directional k).diff
  rw [h₁, neg_neg]
  have h₂ : (∫ z, mixed a y i j z • D k u z) =
      -(∫ z, fderiv ℝ (mixed a y i j) z (unitVector k) • u z) :=
    integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
      (by simp_rw [second,neg_smul]; exact (hu.smul (third_int y i j k ha)).neg)
      ((hu.directional k).smul (mixed_int y i j ha)) (hu.smul (mixed_int y i j ha))
      (mixed_diff y i j) hu.diff
  simp_rw [h₂, second, neg_smul, integral_neg, neg_neg]

end
end Pressure

/-!
# Testing the pressure equation at a positive heat time
-/
namespace Pressure
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open InnerProductSpace Mild
noncomputable section

theorem transfer (f : Slab.Solution) {s a : ℝ} (hs : s ∈ Ioo 0 f.T)
    (ha : 0 < a) (y : Space) (i : Fin 3) :
    π₃ i (∫ z, K a y z • (∑ l, D l (D l (gradient (f.p · s))) z)) =
      -(∑ j, ∑ k, ∫ z, term f s y i j k a z) := by
  have hs' : s ∈ Ico 0 f.T := ⟨hs.1.le,hs.2⟩
  let v := (f.v · s)
  let W (j k : Fin 3) := D i (D j (D k (U k v)))
  let P := gradient (f.p · s)
  have hu : SP v := sp_v f hs'
  have hp : SP P := sp_p f hs'
  have hW (j k : Fin 3) : SP (W j k) := (((hu.tensor k).directional k).directional j).directional i
  have hi : Integrable (fun z => K a y z • (∑ l, D l (D l P) z)) := by
    simp_rw [Finset.smul_sum]
    exact integrable_finset_sum _ (fun l _ => ((hp.directional l).directional l).smul (Kint y ha))
  have he (z : Space) :
      π₃ i (K a y z • (∑ l, D l (D l P) z)) =
        -(∑ j, ∑ k, π₃ j (K a y z • W j k z)) := by
    unfold P
    rw [poisson f hs, map_smul, map_neg, smul_neg]
    simp only [map_sum, map_smul, Finset.smul_sum]
    have hj (l : Fin 3) : π₃ i (unitVector l) = if i = l then 1 else 0 := by
      simp [π₃,unitVector,EuclideanSpace.single_apply]
    simp only [hj,smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rfl
  have h₁ (j k : Fin 3) := (π₃ j).integrable_comp ((hW j k).smul (Kint y ha))
  have h₂ (j : Fin 3) := integrable_finset_sum Finset.univ (fun k _ => h₁ j k)
  rw [← (π₃ i).integral_comp_comm hi]
  simp_rw [he, integral_neg]
  rw [integral_finset_sum _ (fun j _ => h₂ j)]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ (fun k _ => h₁ j k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(π₃ j).integral_comp_comm ((hW j k).smul (Kint y ha))]
  unfold W
  rw [ibp₃ y i j k (hu.tensor k) ha,
    ← (π₃ j).integral_comp_comm ((hu.tensor k).smul (third_int y i j k ha))]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    change heatKernelThird i j k a (y-z) * (v z k * v z j) =
      heatKernelThird i j k a (y-z) * (v z j * v z k)
    rw [mul_comm (v z k)])

end
end Pressure

/-!
# Unconditional short-time integral formula for a smooth periodic flow
-/
namespace Pressure
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open InnerProductSpace Mild
noncomputable section

theorem test (f : Slab.Solution) : PoissonTest f := by
  intro s hs y i a ha
  have hd := (π₃ i).hasFDerivAt.comp_hasDerivAt a
    (heat_deriv (sp_p f ⟨hs.1.le,hs.2⟩) ha y)
  exact hd.congr_deriv (transfer f hs ha y i)

theorem identity (f : Slab.Solution) : PressurePair f := pair f (test f)

theorem derivative (f : Slab.Solution) : BackwardDerivative f :=
  backward_of_projection f (projected f (identity f))

theorem formula (f : Slab.Solution) : Slab.OnFlow f FirstRecordConclusion.signedKernel :=
  onFlow f (identity f) (Heat.endLimits f)

end
end Pressure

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
  obtain ⟨_,hk⟩ := kernelL1 heatKernelBounds_holds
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

end FirstDifference

theorem OMA.solution : OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2.H1 :=
  FirstDifference.first_record_H1
