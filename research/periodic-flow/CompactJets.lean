import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-!
A fixed free ultrafilter extracts a simultaneous smooth limit of locally
bounded jets on an open set. There is no assumed convergence of derivatives.
-/
namespace CompactJets
open Filter Set Metric Topology ContDiff
noncomputable section

def U : Filter ℕ := (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
instance : U.NeBot := by unfold U; infer_instance

theorem sub_top : U ≤ atTop := Ultrafilter.of_le _

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def limit (f : ℕ → X → Y) (x : X) := limUnder U (fun n => f n x)

def D (f : ℕ → X → Y) := fun n => fderiv ℝ (f n)

def Local (s : Set X) (f : ℕ → X → Y) : Prop :=
  ∀ x ∈ s, ∃ r > (0:ℝ), ∃ M ≥ (0:ℝ), ∀ᶠ n in atTop,
    ∀ y ∈ ball x r, DifferentiableAt ℝ (f n) y ∧ ‖f n y‖ ≤ M

def order (s : Set X) : ℕ → {Z : Type} → [NormedAddCommGroup Z] →
    [NormedSpace ℝ Z] → (ℕ → X → Z) → Prop
  | 0, _, _, _, f => Local s f
  | k+1, _, _, _, f => order s k (D f)

def Bounds (s : Set X) (f : ℕ → X → Y) := ∀ k, order s k f

variable {s : Set X} {f : ℕ → X → Y}

lemma Bounds.localBound (h : Bounds s f) : Local s f := h 0
lemma Bounds.derivative (h : Bounds s f) : Bounds s (D f) := fun k => h (k+1)

lemma Bounds.diff (h : Bounds s f) {x : X} (hx : x ∈ s) :
    ∀ᶠ n in U, DifferentiableAt ℝ (f n) x := by
  obtain ⟨r,hr,M,_,b⟩ := h.localBound x hx
  filter_upwards [b.filter_mono sub_top] with n hn
  exact (hn x (mem_ball_self hr)).1

lemma Bounds.conv [FiniteDimensional ℝ Y] (h : Bounds s f) {x : X} (hx : x ∈ s) :
    Tendsto (fun n => f n x) U (𝓝 (limit f x)) := by
  letI : ProperSpace Y := FiniteDimensional.proper_real Y
  obtain ⟨r,hr,M,_,b⟩ := h.localBound x hx
  let V := (Ultrafilter.of (atTop : Filter ℕ)).map (fun n => f n x)
  have he : closedBall (0:Y) M ∈ V := by
    change ∀ᶠ n in U, f n x ∈ closedBall (0:Y) M
    filter_upwards [b.filter_mono sub_top] with n hn
    simpa [mem_closedBall, dist_zero_right] using (hn x (mem_ball_self hr)).2
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall (0:Y) M).ultrafilter_le_nhds' V he
  exact tendsto_nhds_limUnder ⟨y,hy⟩

lemma applied {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {a : ℕ → Y →L[ℝ] Z} {b : ℕ → Y} {p : Y →L[ℝ] Z} {q : Y}
    (ha : Tendsto a U (𝓝 p)) (hb : Tendsto b U (𝓝 q)) :
    Tendsto (fun n => a n (b n)) U (𝓝 (p q)) := by
  have hc : Continuous (fun z : (Y →L[ℝ] Z) × Y => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact (hc.tendsto (p,q)).comp (ha.prodMk_nhds hb)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem Bounds.hasD (h : Bounds s f) (hs : IsOpen s) {x : X} (hx : x ∈ s) :
    HasFDerivAt (limit f) (limit (D f) x) x := by
  obtain ⟨r,hr,_,_,b⟩ := h.localBound x hx
  obtain ⟨u,hu,_,_,b'⟩ := h.derivative.localBound x hx
  obtain ⟨v,hv,M,hM,b''⟩ := h.derivative.derivative.localBound x hx
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hsmall : ∀ᶠ z : X in 𝓝 0, M * ‖z‖ < ε :=
    (continuous_const.mul continuous_norm).continuousAt.eventually
      (gt_mem_nhds (by simpa using hε))
  have hxs : ∀ᶠ z : X in 𝓝 0, x + z ∈ s :=
    (continuous_const.add continuous_id).continuousAt.eventually
      (hs.mem_nhds (by simpa using hx))
  filter_upwards [hsmall,hxs,ball_mem_nhds (0:X) hr,ball_mem_nhds (0:X) hu,
    ball_mem_nhds (0:X) hv] with z hz hsz zr zu zv
  refine le_of_tendsto (((h.conv hsz).sub (h.conv hx)).sub
    (applied (h.derivative.conv hx) tendsto_const_nhds)).norm ?_
  filter_upwards [b.filter_mono sub_top,b'.filter_mono sub_top,b''.filter_mono sub_top]
    with n hn hn' hn''
  let B := closedBall x ‖z‖
  have cx : x ∈ B := mem_closedBall_self (norm_nonneg _)
  have cy : x+z ∈ B := by simp [B, mem_closedBall, dist_eq_norm]
  have sub {ρ : ℝ} (hρ : z ∈ ball (0:X) ρ) : B ⊆ ball x ρ :=
    closedBall_subset_ball (by simpa [mem_ball,dist_zero_right] using hρ)
  have bound (y : X) (hy : y ∈ B) : ‖D f n y - D f n x‖ ≤ ε := by
    have est := (convex_closedBall x ‖z‖).norm_image_sub_le_of_norm_fderiv_le
      (f := D f n) (𝕜 := ℝ) (fun w hw => (hn' w (sub zu hw)).1)
      (fun w hw => (hn'' w (sub zv hw)).2) cx hy
    exact est.trans ((mul_le_mul_of_nonneg_left (by simpa [B, mem_closedBall,
      dist_eq_norm] using hy : ‖y-x‖ ≤ ‖z‖) hM).trans hz.le)
  have d (y : X) (hy : y ∈ B) :
      HasFDerivWithinAt (fun w => f n w - D f n x w) (D f n y - D f n x) B y :=
    (((hn y (sub zr hy)).1.hasFDerivAt).sub (D f n x).hasFDerivAt).hasFDerivWithinAt
  have est := (convex_closedBall x ‖z‖).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f' := fun y => D f n y - D f n x) d bound cx cy
  simp only [map_add,add_sub_cancel_left] at est
  convert est using 2
  abel

theorem Bounds.smooth (h : Bounds s f) (hs : IsOpen s) :
    ContDiffOn ℝ ∞ (limit f) s := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing Y with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (h.hasD hs hx).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun x hx => (h.hasD hs hx).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · simp
    · exact (ih h.derivative).congr fun x hx => (h.hasD hs hx).fderiv

end
end CompactJets
#print axioms CompactJets.Bounds.conv
#print axioms CompactJets.Bounds.hasD
#print axioms CompactJets.Bounds.smooth
