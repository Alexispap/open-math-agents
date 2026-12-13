import CloseFlow

/-!
The continuous approximation certificate is necessary as well as sufficient.
A fixed coordinate of the approximate velocity suffices. The sample location
and time can depend on the target level, but must be fixed through refinement.
No statement about convergence of the particular integer integrator is needed.
-/
namespace CloseFlow
open CompactJets Breakdown NavierStokes FirstRecordBridge Filter Set Topology ContDiff Metric
open OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2
noncomputable section

def Certificate : Prop :=
  ∃ (S : ℝ) (a : E → E) (u : Field E) (p : Field ℝ), 0 < S ∧ Consistent a S u p ∧
  ∃ i : Fin 3, ∀ R : ℝ, ∃ t ∈ Ico (S/2) S, ∃ x : E, ∀ᶠ n in atTop, R < |u n (x,t) i|

theorem of_certificate (h : Certificate) : ¬ H2 := by
  obtain ⟨S,a,u,p,pos,c,i,peaks⟩ := h
  intro hh
  have sol := c.solution pos
  obtain ⟨B,hB⟩ := FirstRecord.h2_iff_bounded.mp hh a (LocalSlab.initial sol pos) S pos
    (path u) (path p) ⟨sol.mom,sol.div,sol.init,sol.vel,sol.pres,sol.per,sol.pper⟩
  obtain ⟨t,ht,x,hx⟩ := peaks (B+1)
  have ht0 : t ∈ Ico 0 S := ⟨(half_pos pos).le.trans ht.1,ht.2⟩
  have hl : B+1 ≤ ‖path u x t‖ := by
    refine ge_of_tendsto (c.velocity.conv (show (x,t) ∈ strip S from
      ⟨mem_univ _,inside ht0⟩)).norm ?_
    filter_upwards [hx.filter_mono sub_top] with n hn
    rw [← Real.norm_eq_abs] at hn
    exact hn.le.trans (PiLp.norm_apply_le _ _)
  linarith [hB x t ht0]

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Set X}

lemma stationary {v : X → Y} (hs : IsOpen s) (hv : ContDiffOn ℝ ∞ v s) :
    Bounds s (fun _ => v) := by
  intro k
  induction k generalizing Y with
  | zero =>
    change Local s (fun _ => v)
    intro x hx
    have hc := (hv.contDiffAt (hs.mem_nhds hx)).continuousAt
    have he : ∀ᶠ y in 𝓝 x, y ∈ s ∧ ‖v y‖ < ‖v x‖+1 :=
      (show ∀ᶠ y in 𝓝 x, y ∈ s from hs.mem_nhds hx).and
        (hc.norm.eventually (gt_mem_nhds (by linarith : ‖v x‖ < ‖v x‖+1)))
    obtain ⟨r,hr,hb⟩ := Metric.eventually_nhds_iff_ball.mp he
    refine ⟨r,hr,‖v x‖+1,by positivity,Eventually.of_forall fun n y hy => ?_⟩
    exact ⟨(hv.contDiffAt (hs.mem_nhds (hb y hy).1)).differentiableAt (by simp),
      (hb y hy).2.le⟩
  | succ k ih =>
    have hv' : ContDiffOn ℝ (∞+1) v s := by simpa using hv
    exact ih ((contDiffOn_succ_iff_fderiv_of_isOpen hs).mp hv').2.2

omit [NormedSpace ℝ Y] in
lemma const_limit (v : X → Y) : limit (fun _ => v) = v := by
  funext x
  exact (tendsto_const_nhds (f := U) (x := v x)).limUnder_eq

lemma consistent_of_solution {a : E → E} {S : ℝ} {v : E → ℝ → E} {p : E → ℝ → ℝ}
    (sol : Restart.Solves a (Ico 0 S) v p)
    (hv : ContDiffOn ℝ ∞ (↿v) (strip S)) (hp : ContDiffOn ℝ ∞ (↿p) (strip S)) :
    Consistent a S (fun _ => ↿v) (fun _ => ↿p) := by
  have hu := stationary (op S) hv
  have hq := stationary (op S) hp
  have hv' : path (fun _ => ↿v) = v := by unfold path; rw [const_limit]; rfl
  have hp' : path (fun _ => ↿p) = p := by unfold path; rw [const_limit]; rfl
  have dv : limit (D (fun _ => ↿v)) = fderiv ℝ (↿v) := const_limit _
  have dp : limit (D (fun _ => ↿p)) = fderiv ℝ (↿p) := const_limit _
  have dvv : limit (D (D (fun _ => ↿v))) = fderiv ℝ (fderiv ℝ (↿v)) := by
    exact const_limit (fderiv ℝ (fderiv ℝ (↿v)))
  refine ⟨hu,hq,fun x => ?_,fun t ht _ => sol.per t ht,fun t ht _ => sol.pper t ht,?_,?_⟩
  · rw [← sol.init x]
    exact tendsto_const_nhds
  · intro x t ht
    have he := sol.div x t ht
    rw [← hv',← divergence_eq,divergenceAt] at he
    simp_rw [sliceD hu ht] at he
    rw [dv] at he
    rw [← he]
    exact tendsto_const_nhds
  · intro x t ht
    have he := sol.mom x t ht
    have per : IsOnePeriodic (path (fun _ => ↿v) · t) := hv'.symm ▸ sol.per t ht
    have hd := ((smoothSlice hq ht).differentiable (by simp)) x
    rw [← hv',← hp',pathD hu ht,sliceD hu ht,lapD hu ht x per,
      ← gradient_eq _ _ hd,gradientAt] at he
    simp_rw [sliceD hq ht] at he
    rw [dv,dp,dvv,hv'] at he
    rw [← sub_eq_zero.mpr he]
    exact tendsto_const_nhds

lemma high_coordinate (f : Peak.Flow) :
    ∃ i : Fin 3, ∀ R : ℝ, ∃ t ∈ Ico (f.T/2+f.T/4) f.T, ∃ x, R < |f.v x t i| := by
  by_contra! h
  choose B hB using h
  have ht : f.T/2+f.T/4 ∈ Ico 0 f.T := ⟨by linarith [f.pos],by linarith [f.pos]⟩
  obtain ⟨C,hC⟩ := Heat.bounded_slab (Slab.ofFlow f) ht
  obtain ⟨x,t,hT,hx⟩ := f.unbounded (max C (∑ i, B i))
  rcases le_total t (f.T/2+f.T/4) with he|he
  · exact hx.not_ge ((hC x t ⟨hT.1,he⟩).trans (le_max_left _ _))
  apply hx.not_ge
  refine le_trans ?_ (le_max_right _ _)
  calc
    ‖f.v x t‖ = ‖∑ j : Fin 3, (f.v x t j) • unitVector j‖ :=
      congrArg norm (Mild.vec_eq (f.v x t)).symm
    _ ≤ _ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      simpa [norm_smul,unitVector,Real.norm_eq_abs] using hB i t ⟨he,hT.2⟩ x

theorem certificate_of_failure (h : ¬ H2) : Certificate := by
  obtain ⟨f⟩ := FirstRecord.not_h2_iff_unbounded.mp h
  have sol : Restart.Solves f.u₀ (Ico 0 f.T) f.v f.p :=
    ⟨f.eqn.1,f.eqn.2.1,f.eqn.2.2.1,f.eqn.2.2.2.1,f.eqn.2.2.2.2.1,
      f.eqn.2.2.2.2.2.1,f.eqn.2.2.2.2.2.2⟩
  let d := f.T/2
  have hd : d ∈ Ico 0 f.T := ⟨(half_pos f.pos).le,half_lt_self f.pos⟩
  have g := (LocalSlab.gauge sol)
  have shifted := (LocalSlab.translate g hd).1
  have maps : MapsTo (fun z : X => (z.1,d+z.2)) (strip (f.T-d)) (univ ×ˢ Ico 0 f.T) := by
    intro z hz
    have hy : z.2 ∈ Ioo (-(f.T-d)) (f.T-d) := hz.2
    exact ⟨mem_univ _,by dsimp [d] at *; linarith [hy.1],by linarith [hy.2]⟩
  have cv := g.1.vel.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn maps
  have cp := g.1.pres.comp (contDiff_fst.prodMk (contDiff_const.add contDiff_snd)).contDiffOn maps
  obtain ⟨i,hi⟩ := high_coordinate f
  refine ⟨_,_,_,_,sub_pos.mpr hd.2,consistent_of_solution shifted cv cp,i,?_⟩
  intro R
  obtain ⟨t,ht,x,hx⟩ := hi R
  refine ⟨t-d,⟨by unfold d; linarith [ht.1],sub_lt_sub_right ht.2 d⟩,x,
    Eventually.of_forall fun n => ?_⟩
  change R < |f.v x (d+(t-d)) i|
  rwa [add_sub_cancel]

theorem exact : ¬ H2 ↔ Certificate := ⟨certificate_of_failure, of_certificate⟩

end
end CloseFlow
#print axioms CloseFlow.exact
