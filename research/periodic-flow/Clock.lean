import Speed
import Exact

/-!
# Sampling a candidate at prescribed times

Only the location and the coordinate can depend on the target n.
The same location and coordinate must work through all sufficiently fine
approximations at the preassigned time S - d / (n+1)^2.
-/
namespace Clock
open CompactJets Breakdown NavierStokes FirstRecordBridge Filter Set Topology ContDiff Metric
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
noncomputable section

def tick (S d : ℝ) (n : ℕ) := S - d / ((n : ℝ)+1)^2

def Certificate : Prop :=
  ∃ S > (0:ℝ), ∃ d > (0:ℝ), d ≤ S/2 ∧
  ∃ (a : CloseFlow.E → CloseFlow.E) (u : CloseFlow.Field CloseFlow.E) (p : CloseFlow.Field ℝ),
    CloseFlow.Consistent a S u p ∧
    ∀ n : ℕ, ∃ x : CloseFlow.E, ∃ i : Fin 3,
      ∀ᶠ m in atTop, (n : ℝ)+1 < |u m (x,tick S d n) i|

open CloseFlow

lemma tick_mem {S d : ℝ} (hd : 0 < d) (hs : d ≤ S/2) (n : ℕ) :
    tick S d n ∈ Ico (S/2) S := by
  have hn : (1:ℝ) ≤ ((n : ℝ)+1)^2 := one_le_pow₀ (by simp)
  have he := (div_le_self hd.le hn).trans hs
  unfold tick
  exact ⟨by linarith, sub_lt_self _ (by positivity)⟩

lemma high_coordinate (v : E) (r : ℝ) (h : 3*r < ‖v‖) :
    ∃ i : Fin 3, r < |v i| := by
  by_contra! hle
  apply h.not_ge
  calc
    ‖v‖ = ‖∑ j : Fin 3, (v j) • unitVector j‖ := congrArg norm (Mild.vec_eq v).symm
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 3, r := Finset.sum_le_sum fun i _ => by
      simpa [norm_smul,unitVector,Real.norm_eq_abs] using hle i
    _ = _ := by simp

theorem of_certificate (h : Clock.Certificate) : ¬ H2 := by
  obtain ⟨S,pos,d,hd,hs,a,u,p,c,peaks⟩ := h
  intro hh
  have sol := c.solution pos
  obtain ⟨B,hB⟩ := FirstRecord.h2_iff_bounded.mp hh a (LocalSlab.initial sol pos) S pos
    (path u) (path p) ⟨sol.mom,sol.div,sol.init,sol.vel,sol.pres,sol.per,sol.pper⟩
  obtain ⟨n,hn⟩ := exists_nat_gt B
  obtain ⟨x,i,hx⟩ := peaks n
  have ht := tick_mem hd hs n
  have ht0 : tick S d n ∈ Ico 0 S := ⟨(half_pos pos).le.trans ht.1,ht.2⟩
  have hl : (n : ℝ)+1 ≤ ‖path u x (tick S d n)‖ := by
    refine ge_of_tendsto (c.velocity.conv (show (x,tick S d n) ∈ strip S from
      ⟨mem_univ _,inside ht0⟩)).norm ?_
    filter_upwards [hx.filter_mono sub_top] with m hm
    rw [← Real.norm_eq_abs] at hm
    exact hm.le.trans (PiLp.norm_apply_le _ _)
  linarith [hB x _ ht0]

theorem certificate_of_failure (h : ¬ H2) : Clock.Certificate := by
  obtain ⟨f⟩ := FirstRecord.not_h2_iff_unbounded.mp h
  obtain ⟨δ,hδ,lower⟩ := Speed.lower f
  have sol : Restart.Solves f.u₀ (Ico 0 f.T) f.v f.p :=
    ⟨f.eqn.1,f.eqn.2.1,f.eqn.2.2.1,f.eqn.2.2.2.1,f.eqn.2.2.2.2.1,
      f.eqn.2.2.2.2.2.1,f.eqn.2.2.2.2.2.2⟩
  let b := f.T/2
  have hb : b ∈ Ico 0 f.T := ⟨(half_pos f.pos).le,half_lt_self f.pos⟩
  let S := f.T-b
  have pos : 0 < S := sub_pos.mpr hb.2
  have g := LocalSlab.gauge sol
  have shifted := (LocalSlab.translate g hb).1
  have maps : MapsTo (fun z : X => (z.1,b+z.2)) (strip S) (univ ×ˢ Ico 0 f.T) := by
    intro z hz
    have hy : z.2 ∈ Ioo (-(f.T-b)) (f.T-b) := hz.2
    exact ⟨mem_univ _,by dsimp [b] at hy ⊢; linarith [hy.1],by linarith [hy.2]⟩
  have cv := g.1.vel.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn maps
  have cp := g.1.pres.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn maps
  let d := min (S/2) (δ/9)
  have hd : 0 < d := lt_min (half_pos pos) (by positivity)
  have hs : d ≤ S/2 := min_le_left _ _
  refine ⟨S,pos,d,hd,hs,_,_,_,consistent_of_solution shifted cv cp,?_⟩
  intro n
  have ht := tick_mem hd hs n
  have hy : b + tick S d n ∈ Ico 0 f.T := by
    have hc : S = f.T-b := rfl
    exact ⟨by linarith [hb.1,ht.1],by linarith [ht.2]⟩
  have he : (f.T - (b + tick S d n)) * (3*((n:ℝ)+1))^2 ≤ δ := by
    have hdiff : f.T - (b + tick S d n) = d / ((n:ℝ)+1)^2 := by
      unfold tick S
      ring
    rw [hdiff, mul_pow, ← mul_assoc, mul_right_comm, div_mul_cancel₀ _ (by positivity)]
    nlinarith [show d ≤ δ/9 from min_le_right _ _]
  obtain ⟨x,hx⟩ := lower (3*((n:ℝ)+1)) (by linarith [Nat.cast_nonneg (α := ℝ) n]) _ hy he
  obtain ⟨i,hi⟩ := Clock.high_coordinate _ _ hx
  exact ⟨x,i,Eventually.of_forall fun _ => hi⟩

theorem exact : ¬ H2 ↔ Clock.Certificate :=
  ⟨Clock.certificate_of_failure,Clock.of_certificate⟩

end
end Clock
#print axioms Clock.tick_mem
#print axioms Clock.of_certificate
#print axioms Clock.certificate_of_failure
#print axioms Clock.exact
