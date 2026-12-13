import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Scalar continuation argument for the horizontal gradient estimate.
The differential and integral bounds in Horizontal.md remain paper inputs.
On each compact time interval one can extend the control function constantly
on either side, so that it is continuous on the real line.
-/

open Set

namespace Horizontal

/-- e = ‖∇a‖₂/N, p = ‖φ₀‖∞/N and w = ‖ψ‖₄/√N.
The input on w² is the normalized bound from (3) after integration of (5). -/
theorem improved {e p w : ℝ} (he : e^2 ≤ (1/256:ℝ)^2) (hp : p ≤ 1/256)
    (hw : w^2 ≤ (1/256:ℝ)^2 + 588*(1/256:ℝ)^4) :
    60*e + 12*p + 18*w < 1/2 := by
  have he' : e ≤ 1/256 := by nlinarith
  have hw' : w ≤ 2/256 := by nlinarith
  linarith

/-- A first hit of the threshold would give a strict improvement at that hit. -/
theorem continuation {T : ℝ} (e w : ℝ → ℝ) (p : ℝ)
    (hp : p ≤ 1/256)
    (hc : Continuous (fun t => 60*e t + 12*p + 18*w t))
    (h0 : 60*e 0 + 12*p + 18*w 0 < 1/2)
    (estimate : ∀ t ∈ Icc 0 T,
      (∀ s ∈ Icc 0 t, 60*e s + 12*p + 18*w s ≤ 1/2) →
      (e t)^2 ≤ (1/256:ℝ)^2 ∧
      (w t)^2 ≤ (1/256:ℝ)^2 + 588*(1/256:ℝ)^4) :
    ∀ t ∈ Icc 0 T, 60*e t + 12*p + 18*w t < 1/2 := by
  let f := fun t => 60*e t + 12*p + 18*w t
  change Continuous f at hc
  change f 0 < 1/2 at h0
  intro t ht
  change f t < 1/2
  by_contra! h
  let B := Icc 0 t ∩ {s | f s = 1/2}
  have hb : B.Nonempty := by
    obtain ⟨s,hs,he⟩ := intermediate_value_Icc ht.1 hc.continuousOn
      (show (1/2:ℝ) ∈ Icc (f 0) (f t) from ⟨h0.le,h⟩)
    exact ⟨s,hs,he⟩
  have hcomp : IsCompact B :=
    isCompact_Icc.inter_right (isClosed_eq hc continuous_const)
  obtain ⟨r,hr,hmin⟩ := hcomp.exists_isLeast hb
  have hrt : r ∈ Icc 0 T := ⟨hr.1.1, hr.1.2.trans ht.2⟩
  have earlier : ∀ s ∈ Icc 0 r, f s ≤ 1/2 := by
    intro s hs
    by_contra! hx
    obtain ⟨y,hy,he⟩ := intermediate_value_Icc hs.1 hc.continuousOn
      (show (1/2:ℝ) ∈ Icc (f 0) (f s) from ⟨h0.le,hx.le⟩)
    have hmem : y ∈ B := ⟨⟨hy.1, hy.2.trans (hs.2.trans hr.1.2)⟩,he⟩
    have eq : y = s := le_antisymm hy.2 (hs.2.trans (hmin hmem))
    exact (ne_of_gt hx) (eq ▸ he)
  obtain ⟨he,hw⟩ := estimate r hrt earlier
  exact (ne_of_lt (improved he hp hw)) hr.2

#print axioms improved
#print axioms continuation

end Horizontal
