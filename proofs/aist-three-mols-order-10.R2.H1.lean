import OMAReductions.R_aist_three_mols_order_10_R2

-- The missing pair is recovered in each projection by summing both coordinates.
-- Credit: @Alexispap

theorem OMA.solution : OMA.R_aist_three_mols_order_10_R2.H1 := by
  classical
  intro R I A _ _ _ hsize C hinj
  dsimp only
  intro i j hij
  let f : R → A × A := fun r => (C r i, C r j)
  have hc : Fintype.card R + 1 = Fintype.card (A × A) := by
    rw [Fintype.card_prod, hsize]
  have hns : ¬ Function.Surjective f := by
    intro hs
    have := Fintype.card_le_of_surjective f hs
    omega
  obtain ⟨p, hp⟩ := not_forall.mp hns
  have miss (r : R) : f r ≠ p := fun h => hp ⟨r,h⟩
  let g : Option R → A × A := fun r =>
    match r with
    | none => p
    | some x => f x
  have hg : Function.Bijective g := by
    apply (Fintype.bijective_iff_injective_and_card g).mpr
    refine ⟨?_, by rw [Fintype.card_option, hc]⟩
    rintro (_|x) (_|y) h
    · rfl
    · exact (miss y h.symm).elim
    · exact (miss x h).elim
    · exact congrArg some (hinj i j hij h)
  let e := Equiv.ofBijective g hg
  have hp₁ : p.1 + (∑ x : R, C x i) = Fintype.card A • (∑ a : A, a) := by
    have h := e.sum_comp (fun a : A × A => a.1)
    rw [Fintype.sum_option, Fintype.sum_prod_type_right] at h
    simpa [e, g, f] using h
  have hp₂ : p.2 + (∑ x : R, C x j) = Fintype.card A • (∑ a : A, a) := by
    have h := e.sum_comp (fun a : A × A => a.2)
    rw [Fintype.sum_option, Fintype.sum_prod_type] at h
    simpa [e, g, f] using h
  let D : Option R → I → A := fun r k =>
    match r with
    | none => Fintype.card A • (∑ a : A, a) - ∑ x : R, C x k
    | some x => C x k
  have he : (fun r => (D r i, D r j)) = g := by
    funext r
    cases r with
    | none => exact Prod.ext (eq_sub_of_add_eq hp₁).symm (eq_sub_of_add_eq hp₂).symm
    | some x => rfl
  change Function.Bijective (fun r => (D r i, D r j))
  rw [he]
  exact hg
