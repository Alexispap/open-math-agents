import CloseFlow
import Direct
import Transverse
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Two sufficient conditions for failure of the first-record H2.
Both require an actual infinite family of approximations.
The comparison with the Fourier scheme is an explicit hypothesis.
-/
namespace PointBridge
open Grid CloseFlow CompactJets Breakdown Set Filter Topology
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
noncomputable section

/-- At each target height one fixed space-time point must work as the mesh
is refined. A bounded error in the value, in unit-torus coordinates, suffices. -/
def Peaks (A L : ℕ) (S : ℝ) (u : CloseFlow.Field E) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ t ∈ Ico 0 S, ∃ x : E, ∃ i : Fin 3,
    ∀ᶠ n in atTop, ∃ b : Data, Good A L n b ∧ R < |observation L n b| ∧
      |2*Real.pi*observation L n b - u n (x,t) i| ≤ 1

/-- One integer increment of the second mean component. Under the
period change, -4π² L times the scaled difference corresponds to a
spatial derivative on the unit torus. Comparison is required only at
the selected observation, allowing any permutation of the axes. -/
def Sensitivity (A L : ℕ) (S : ℝ) (u : CloseFlow.Field E) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ t ∈ Ico (S/2) S, ∃ x : E, ∃ i j : Fin 3, i ≠ j ∧
    ∀ᶠ n in atTop, ∃ b : Data, Transverse.Admissible A L n 1 b ∧
      R < (n : ℝ)*Transverse.gap L n 1 b ∧
      |4*Real.pi^2*L*((n : ℝ)*(observation L n (Transverse.shift b 1) - observation L n b)) +
        D u n (x,t) (vector j) i| ≤ 1

variable {A L : ℕ} {S : ℝ} {a : E → E} {u : CloseFlow.Field E} {p : CloseFlow.Field ℝ}

theorem Peaks.grid (g : Peaks A L S u) : Grid.Fails := by
  refine ⟨A,L,fun R => ?_⟩
  obtain ⟨t,_,x,i,h⟩ := g (max R 1) (zero_lt_one.trans_le (le_max_right _ _))
  obtain ⟨n,b,hb,hr,_⟩ := h.exists
  exact ⟨n,b,hb,(le_max_left R 1).trans_lt hr⟩

theorem Sensitivity.grid (g : Sensitivity A L S u) : Transverse.Unit := by
  refine ⟨A,L,fun R hr => ?_⟩
  obtain ⟨t,_,x,i,j,_,h⟩ := g R hr
  obtain ⟨B,hB⟩ := eventually_atTop.1 h
  refine ⟨B,fun n hn => ?_⟩
  obtain ⟨b,hb,hg,_⟩ := hB n hn
  exact ⟨b,hb,hg⟩

private lemma observe {r z c : ℝ} (hc : 1 ≤ c) (h : |c*z-r| ≤ 1) :
    |z| ≤ |r|+1 := by
  have b : |z| ≤ |c*z| := by
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hc)]
    exact le_mul_of_one_le_left (abs_nonneg _) hc
  have b' := abs_add_le (c*z-r) r
  rw [sub_add_cancel] at b'
  linarith

theorem Peaks.refute (g : Peaks A L S u) (hS : 0 < S)
    (c : Consistent a S u p) : ¬ H2 := by
  intro h
  have sol := c.solution hS
  have ha := LocalSlab.initial sol hS
  obtain ⟨B,hB⟩ := FirstRecord.h2_iff_bounded.mp h a ha S hS (path u) (path p)
    ⟨sol.mom,sol.div,sol.init,sol.vel,sol.pres,sol.per,sol.pper⟩
  obtain ⟨t,ht,x,i,high⟩ := g (|B|+2) (by positivity)
  have hc := (c.velocity.conv (show (x,t) ∈ strip S from ⟨mem_univ _,inside ht⟩)).norm
  have lower : |B|+1 ≤ ‖path u x t‖ := by
    apply ge_of_tendsto hc
    filter_upwards [high.filter_mono sub_top] with n hn
    obtain ⟨b,_,h₁,h₂⟩ := hn
    have q := observe (by linarith [Real.pi_gt_three]) h₂
    have w : |u n (x,t) i| ≤ ‖u n (x,t)‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ _
    linarith
  linarith [hB x t ht, le_abs_self B]

theorem Sensitivity.refute (g : Sensitivity A L S u) (hS : 0 < S)
    (c : Consistent a S u p) : ¬ H2 := by
  intro h
  have sol := c.solution hS
  have ha := LocalSlab.initial sol hS
  obtain ⟨B,hB⟩ := FirstRecord.h2_iff_bounded.mp h a ha S hS (path u) (path p)
    ⟨sol.mom,sol.div,sol.init,sol.vel,sol.pres,sol.per,sol.pper⟩
  obtain ⟨K,hK,grad⟩ := Direct.derivative_bound (Slab.ofSolution ha hS sol) hB
  obtain ⟨t,ht,x,i,j,_,high⟩ := g (K+2) (by positivity)
  have ht0 : t ∈ Ico 0 S := ⟨(half_pos hS).le.trans ht.1,ht.2⟩
  have hz : (x,t) ∈ strip S := ⟨mem_univ _,inside ht0⟩
  have hc := (applied (c.velocity.derivative.conv hz) (tendsto_const_nhds (x := vector j))).norm
  have lower : K+1 ≤ ‖fderiv ℝ (path u · t) x (unitVector j)‖ := by
    rw [sliceD c.velocity ht0]
    apply ge_of_tendsto hc
    filter_upwards [high.filter_mono sub_top] with n hn
    obtain ⟨b,hb,h₁,h₂⟩ := hn
    have hl : (1:ℝ) ≤ L := by exact_mod_cast hb.2.1.2.1
    have hp : (1:ℝ) ≤ 4*Real.pi^2*L := one_le_mul_of_one_le_of_one_le
      (by nlinarith [Real.pi_gt_three]) hl
    rw [← sub_neg_eq_add] at h₂
    have q := observe hp h₂
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n), abs_neg] at q
    have w : |D u n (x,t) (vector j) i| ≤ ‖D u n (x,t) (vector j)‖ := by
      rw [← Real.norm_eq_abs]
      exact PiLp.norm_apply_le _ _
    unfold Transverse.gap at h₁
    linarith
  have upper : ‖fderiv ℝ (path u · t) x (unitVector j)‖ ≤ K := by
    have hw : ‖fderiv ℝ (path u · t) x‖ ≤ K := grad t ht x
    simpa [unitVector] using ContinuousLinearMap.le_of_opNorm_le _ hw (unitVector j)
  linarith

end
end PointBridge
#print axioms PointBridge.Peaks.grid
#print axioms PointBridge.Sensitivity.grid
#print axioms PointBridge.Peaks.refute
#print axioms PointBridge.Sensitivity.refute
