import OMAReductions.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2

/-!
Halve the radius after each backward step. The forcing term doubles,
whereas any positive excess over twice the forcing term grows by at
least a factor of four. Linear growth already contradicts boundedness.
-/

open Set

theorem OMA.solution :
    OMA.R_NavierStokes_navier_stokes_existence_and_smoothness_periodic_R2_H2_R2.H3 := by
  intro X F A B U T R hA hB hR hT hBR hb hstep x
  by_contra! h
  let d := F x T - 2*A/R
  have hd : 0 < d := sub_pos.mpr h
  have grow (n : ℕ) : ∃ y, ∃ s ∈ Icc 0 T, ∃ r ∈ Ioc 0 R,
      2 * r^2 ≤ s ∧ 2*A/r + ((n : ℝ)+1)*d ≤ F y s := by
    induction n with
    | zero =>
      have ht : 0 ≤ T := (by positivity : 0 ≤ 2 * R^2).trans hT
      exact ⟨x,T,⟨ht,le_rfl⟩,R,⟨hR,le_rfl⟩,hT,by simp [d]⟩
    | succ n ih =>
      obtain ⟨y,s,hs,r,hr,hrs,hf⟩ := ih
      obtain ⟨z,u,hu,hz⟩ := hstep y s hs r hr hrs
      have hu' : u ∈ Icc 0 T := ⟨by linarith [hu.1, sq_nonneg r], hu.2.trans hs.2⟩
      have hc : B*r ≤ 1/4 := by
        linarith [mul_le_mul_of_nonneg_left hr.2 hB]
      have hq := mul_le_mul_of_nonneg_right hc (hb z u hu').1
      refine ⟨z,u,hu',r/2,⟨half_pos hr.1,(half_le_self hr.1.le).trans hr.2⟩,
        by linarith [hu.1,sq_nonneg r],?_⟩
      rw [show 2*A/(r/2) = 2*(2*A/r) by ring, Nat.cast_succ]
      have hnd : 0 ≤ (n : ℝ) * d := by positivity
      rw [mul_div_assoc] at hf
      rw [mul_div_assoc]
      linarith
  obtain ⟨n,hn⟩ := exists_nat_gt (U/d)
  obtain ⟨y,s,hs,r,hr,_,hf⟩ := grow n
  have hp : 0 ≤ 2*A/r := div_nonneg (by positivity) hr.1.le
  linarith [(div_lt_iff₀ hd).mp hn, (hb y s hs).2]
