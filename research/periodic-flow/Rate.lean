import Direct

/-!
Only the lower inequality in the torus estimate (1.7) of Alpöge and Buckmaster
is used below. It is an explicit hypothesis, not a theorem about existence.
-/
namespace Direct
open Breakdown MeasureTheory Set Real
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

/-- It is enough to see the rate along a sequence, with any fixed positive constant. -/
def RecurrentRate (f : Slab.Solution) : Prop :=
  ∃ c > (0:ℝ), ∀ d > (0:ℝ), ∃ t ∈ Ico (f.T/2) f.T, f.T - t < d ∧
    c * (f.T - t)^(-(1/4:ℝ)) ≤ √(energy f t)

lemma rate_forces_growth (f : Slab.Solution) (h : RecurrentRate f) :
    ∀ A : ℝ, ∃ t ∈ Ico (f.T/2) f.T, A < energy f t := by
  obtain ⟨c,hc,rate⟩ := h
  intro A
  let L := max 1 (√A)
  have hl : 0 < L := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨t,ht,hd,hq⟩ := rate ((c/L)^4) (by positivity)
  have ht0 : 0 < f.T - t := sub_pos.mpr ht.2
  have hroot : (f.T-t)^(1/4:ℝ) < c/L := by
    have hh := Real.rpow_lt_rpow ht0.le hd (show (0:ℝ) < 1/4 by norm_num)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ c/L),
      show (↑(4:ℕ) : ℝ) * (1/4) = 1 by norm_num,Real.rpow_one] at hh
    exact hh
  have h₁ : L < c * (f.T - t)^(-(1/4:ℝ)) := by
    rw [Real.rpow_neg ht0.le, ← div_eq_mul_inv, lt_div_iff₀ (by positivity), mul_comm]
    exact (lt_div_iff₀ hl).mp hroot
  have hk : √A < √(energy f t) := (le_max_right _ _).trans_lt (h₁.trans_le hq)
  exact ⟨t,ht,lt_of_not_ge (fun h => hk.not_ge (sqrt_le_sqrt h))⟩

/-- The first inequality of (1.7) on its own suffices. -/
theorem of_lower_bound (f : Slab.Solution) (c : ℝ) (hc : 0 < c)
    (lower : ∀ t ∈ Ico 0 f.T, c * (f.T-t)^(-(1/4:ℝ)) ≤ √(energy f t)) :
    ¬ H2 := by
  apply refute_of_energy f
  apply rate_forces_growth f
  refine ⟨c,hc,fun d hd => ?_⟩
  let r := min (f.T/2) (d/2)
  have hr : 0 < r := lt_min (half_pos f.pos) (half_pos hd)
  have ha : f.T/2 ≤ f.T-r := by linarith [show r ≤ f.T/2 from min_le_left _ _]
  have hb : f.T-r < f.T := sub_lt_self _ hr
  have he : f.T - (f.T-r) < d := by linarith [show r ≤ d/2 from min_le_right _ _]
  exact ⟨_,⟨ha,hb⟩,he,lower _ ⟨(half_pos f.pos).le.trans ha,hb⟩⟩

end Direct
#check Direct.of_lower_bound
#print axioms Direct.rate_forces_growth
#print axioms Direct.of_lower_bound
