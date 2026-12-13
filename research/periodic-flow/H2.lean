import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
## H2. Zwischenschritte für echte Lösungen und Fourier-Näherungen

Die Rechnung verknüpft die punktweise Tensoridentität mit mehreren
Skalarlemmata unter den im Papier hergeleiteten Voraussetzungen. Die Integrationen nach Teilen und die Fourierabschätzungen
stehen im begleitenden Papier. Diese Datei beweist weder H2 noch deren Negation.
-/

open Set Real
noncomputable section
namespace H2Estimate

/-- Rotation der Koordinaten auf die Achse z = (0,0,x).
S hat Diagonale (a,d,−a−d) und obere Einträge b,c,e. Die Wirbelstärke
hat Komponenten f,g,h. Das ist die punktweise Summenidentität. -/
theorem tensor (a b c d e f g h x t : ℝ) :
    x^2 * ((-b-t*h/3)^2 + (b-t*h/3)^2 + (2*t*h/3)^2 +
      2*(((a-d)/2)^2 + ((-e+t*f)/2)^2 + ((c+t*g)/2)^2)) +
    3/2*x^2*((c-t*g/3)^2 + (e+t*f/3)^2 + (-a-d)^2) =
    x^2*(a^2+d^2+(-a-d)^2+2*(b^2+c^2+e^2)+2/3*t^2*(f^2+g^2+h^2)) := by
  ring

/-- Das Gewicht für die kubische Spur. Endpunkte und innere
    Extremstellen nach Reduktion auf eine Eigenrichtung. -/
theorem endpoints (y : ℝ) (hy : 0 ≤ y) :
    (1-2*y)^2 ≤ (1+y)^2*(1+y/4) := by
  linarith only [mul_nonneg hy (sq_nonneg (y-5))]

theorem stationary (x y : ℝ) (hy : 0 ≤ y) (hx : x^2 ≤ 1) (he : 12*x^2 = 3+2*y) :
    (4*x^3-3*x-2*y*x)^2 ≤ (1+y)^2*(1+y/4) := by
  have hh : y ≤ 9/2 := by linarith
  have h : 0 ≤ 27+18*y-5*y^2 := by
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hh)]
  calc
    _ = (1+2*y/3)^3 := by
      have hyx : y = (12*x^2-3)/2 := by linarith
      rw [hyx]
      ring
    _ ≤ _ := by linarith only [mul_nonneg hy h]

/-- Restglieder für t = 1/2. PP, RR und PR stehen für die Quadrate
    und das Skalarprodukt der beiden orthogonalen Restfelder nach
    Division durch V² E. -/
theorem remainder {u d a b PP RR PR : ℝ}
    (ha : 0 ≤ a) (hp : 0 ≤ PP)
    (hd : d = PP + RR - 2*PR)
    (hab : -a+b/2 = -2*(PP-RR))
    (h : 2/3 - 14/3*u ≥ a+b/6+3/2*(PP-2/3*PR+RR/9)) :
    2/3 - 14/3*u ≥ d/2 + RR/3 := by
  linarith

theorem radial {u d h RR : ℝ}
    (hh : h < 1)
    (h₁ : 2/3 - 14/3*u ≥ d/2 + RR/3)
    (h₂ : u*h ≤ 4*(1-h)*RR)
    (h₃ : 15*u ≤ 3*d+3/2*h) :
    u < 2/17 := by
  by_contra! hlow
  have hc : (1-h)/4 + RR/3 + u/12 > 1/12 := by
    apply lt_of_mul_lt_mul_left _ (sub_pos.mpr hh).le
    linarith only [h₂, hlow, sq_nonneg (1-h-1/6)]
  linarith

theorem ratio_to_stretch {T V E D : ℝ}
    (h : 0 < V^2*E*D) (hu : T^2/(V^2*E*D) < 2/17) :
    17*T^2 ≤ 2*(V^2*E)*D := by
  linarith only [(div_lt_iff₀ h).mp hu]

/-- P = √(AE), B = E²/A. Die Fourierabschätzung lautet
12π F ≤ P(D+3B). Sie wird hier als Eingabe verwendet. -/
theorem product_estimate {b T D F P B pi : ℝ}
    (hd : 0 ≤ D) (hp : 0 ≤ P) (hpi : 0 < pi)
    (ht : b*T^2 ≤ 2*F*D) (hf : 12*pi*F ≤ P*(D+3*B)) :
    16*pi*b/3*T^2 ≤ P*(D+B)^2 := by
  have h₁ := mul_le_mul_of_nonneg_left ht hpi.le
  have h₂ := mul_le_mul_of_nonneg_right hf hd
  linarith only [h₁, h₂, mul_nonneg hp (sq_nonneg (D-3*B))]

theorem barrier {b T D P B pi : ℝ}
    (hb : 0 < b) (hpi : 0 < pi) (hd : 0 < D+B)
    (ht : 16*pi*b/3*T^2 ≤ P*(D+B)^2) (hp : P < 16*pi*b/3) :
    0 < D+B+T := by
  have h₁ := mul_lt_mul_of_pos_right hp (sq_pos_of_pos hd)
  have h₂ := lt_of_mul_lt_mul_left (ht.trans_lt h₁)
    (show (0:ℝ) ≤ 16*pi*b/3 by positivity)
  nlinarith

/-- Wenn AE während eines Intervalls oberhalb der Grenze L² bleibt,
    ergibt die Energiegleichung eine obere Schranke für die Dauer. -/
theorem time_window {s L : ℝ} (hs : 0 ≤ s) (A E : ℝ → ℝ)
    (ha : ContinuousOn A (Icc 0 s))
    (hd : ∀ t ∈ Ioo 0 s, HasDerivAt A (-2*E t) t)
    (hh : ∀ t ∈ Ioo 0 s, L^2 ≤ A t * E t) :
    A s ^ 2 + 4*L^2*s ≤ A 0 ^ 2 := by
  let f := fun t => A t * A t + 4*L^2*t
  have hm : AntitoneOn f (Icc 0 s) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t =>
      -2 * E t * A t + A t * (-2 * E t) + 4*L^2 * 1) (convex_Icc 0 s)
    · exact (ha.mul ha).add (continuousOn_const.mul continuousOn_id)
    · rw [interior_Icc]
      intro t ht
      exact (((hd t ht).mul (hd t ht)).add
        ((hasDerivAt_id' t).const_mul (4*L^2))).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      linarith only [hh t ht]
  have hend := hm (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  dsimp [f] at hend
  linarith only [hend]

variable {b : ℝ}

theorem enstrophy (hpos : 0 < b) {T D F E' : ℝ} (hd : 0 ≤ D) (hf : 0 ≤ F)
    (ht : b*T^2 ≤ 2*F*D) (he : E' = -2*(D+T)) :
    b*E' ≤ F ∧ b*(E'+D) ≤ 2*F := by
  rcases hd.eq_or_lt with h|h
  · have hT : T = 0 := by
      by_contra hn
      have hh := mul_pos hpos (sq_pos_of_ne_zero hn)
      rw [← h] at ht
      linarith
    rw [he, ← h, hT]
    constructor <;> linarith
  rw [he]
  constructor
  · apply le_of_mul_le_mul_right _ h
    linarith only [ht, mul_nonneg hpos.le (sq_nonneg (T+2*D))]
  · apply le_of_mul_le_mul_right _ h
    linarith only [ht, mul_nonneg hpos.le (sq_nonneg (T+D))]

/-- Aus der Differentialungleichung folgt die obere Schranke für E.
    J ist das Zeitintegral der quadrierten Geschwindigkeit. -/
theorem growth (hpos : 0 < b) {s : ℝ} (hs : 0 ≤ s) (E J E' J' : ℝ → ℝ)
    (hE : ContinuousOn E (Icc 0 s)) (hJ : ContinuousOn J (Icc 0 s))
    (h₀ : J 0 = 0)
    (hEd : ∀ t ∈ Ioo 0 s, HasDerivAt E (E' t) t)
    (hJd : ∀ t ∈ Ioo 0 s, HasDerivAt J (J' t) t)
    (h : ∀ t ∈ Ioo 0 s, b * E' t ≤ J' t * E t) :
    E s ≤ E 0 * Real.exp (J s / b) := by
  let f := fun t => E t * Real.exp (-(J t / b))
  have hm : AntitoneOn f (Icc 0 s) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t =>
      E' t * Real.exp (-(J t / b)) +
      E t * (Real.exp (-(J t / b)) * -(J' t / b))) (convex_Icc 0 s)
    · exact hE.mul (Real.continuous_exp.comp_continuousOn (hJ.div_const b).neg)
    · rw [interior_Icc]
      intro t ht
      exact ((hEd t ht).mul (((hJd t ht).div_const b).neg.exp)).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have he := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h t ht))
        (Real.exp_pos (-(J t / b))).le
      apply le_of_mul_le_mul_left _ hpos
      have hb := hpos.ne'
      rw [mul_zero, mul_add, ← mul_assoc, ← mul_assoc, mul_comm b (E t),
          mul_assoc (E t) b, ← mul_assoc b (Real.exp _), mul_comm b (Real.exp _),
          mul_assoc (Real.exp _) b, mul_neg, mul_div_cancel₀ _ hb]
      linarith only [he]
  have hend := hm (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  dsimp [f] at hend
  rw [h₀, zero_div, neg_zero, Real.exp_zero, mul_one, Real.exp_neg, ← div_eq_mul_inv] at hend
  exact (div_le_iff₀ (Real.exp_pos _)).mp hend

/-- Vergleich mit der aufintegrierten Fehlerquelle R einschließlich X(0).
    Q ist die Konstante vor exp(9J/17). Die Schlussabschätzung gilt
    auch an den Punkten, wo J' verschwindet. -/
theorem transfer {s Q : ℝ} (hs : 0 ≤ s) (hq : 0 ≤ Q)
    (X R J X' R' J' : ℝ → ℝ)
    (hx : ContinuousOn X (Icc 0 s)) (hr : ContinuousOn R (Icc 0 s))
    (hj : ContinuousOn J (Icc 0 s)) (hj0 : J 0 = 0) (hx0 : X 0 = R 0)
    (hxd : ∀ t ∈ Ioo 0 s, HasDerivAt X (X' t) t)
    (hrd : ∀ t ∈ Ioo 0 s, HasDerivAt R (R' t) t)
    (hjd : ∀ t ∈ Ioo 0 s, HasDerivAt J (J' t) t)
    (hjn : ∀ t ∈ Ioo 0 s, 0 ≤ J' t)
    (he : ∀ t ∈ Ioo 0 s, X' t ≤ 13/25 * J' t * X t + R' t)
    (hb : ∀ t ∈ Icc 0 s, R t ≤ Q * Real.exp (9/17 * J t)) :
    X s ≤ 225/4 * Q * Real.exp (9/17 * J s) := by
  let Z := fun t => X t - R t - 221/4 * Q * Real.exp (9/17 * J t)
  let Z' := fun t => X' t - R' t - 221/4 * Q * (Real.exp (9/17 * J t) * (9/17 * J' t))
  have hz : ContinuousOn Z (Icc 0 s) :=
    (hx.sub hr).sub (continuousOn_const.mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hj)))
  have hd : ∀ t ∈ Ioo 0 s, HasDerivAt Z (Z' t) t := by
    intro t ht
    exact ((hxd t ht).sub (hrd t ht)).sub
      ((((hjd t ht).const_mul (9/17)).exp).const_mul (221/4*Q))
  have hi : ∀ t ∈ Ioo 0 s, 25/13 * Z' t ≤ J' t * Z t := by
    intro t ht
    dsimp [Z, Z']
    linarith only [he t ht, mul_le_mul_of_nonneg_left (hb t (Ioo_subset_Icc_self ht)) (hjn t ht)]
  have g := growth (by norm_num : (0:ℝ) < 25/13) hs Z J Z' J' hz hj hj0 hd hjd hi
  have hn : Z 0 ≤ 0 := by
    dsimp [Z]
    rw [hx0, sub_self]
    exact sub_nonpos.mpr (by positivity)
  have last := g.trans (mul_nonpos_of_nonpos_of_nonneg hn (Real.exp_pos _).le)
  dsimp [Z] at last
  linarith only [last, hb s (right_mem_Icc.mpr hs)]

/-- Logarithmische Schranke beim ersten Erreichen der Fehlerschwelle. -/
theorem obstruction (hpos : 0 < b) {K J C : ℝ} (hk : 0 < K) (hc : 0 < C)
    (h : K^10 ≤ C * (Real.exp (J / b))^10) :
    b * Real.log K - b / 10 * Real.log C ≤ J := by
  have hlog := Real.log_le_log (pow_pos hk 10) h
  rw [Real.log_mul hc.ne' (pow_pos (Real.exp_pos _) _).ne',
      Real.log_pow, Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  have hb := hpos.ne'
  have step := mul_le_mul_of_nonneg_left hlog hpos.le
  rw [mul_add, mul_left_comm b 10 (J / b), mul_div_cancel₀ _ hb] at step
  linarith only [step]

#print axioms tensor
#print axioms endpoints
#print axioms stationary
#print axioms remainder
#print axioms radial
#print axioms ratio_to_stretch
#print axioms product_estimate
#print axioms barrier
#print axioms time_window
#print axioms enstrophy
#print axioms growth
#print axioms transfer
#print axioms obstruction
end H2Estimate
