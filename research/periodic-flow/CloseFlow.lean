import CompactJets
import Finite

/-!
Recover an admissible, smooth unforced solution from a sequence of
approximations. Only locally bounded derivatives and pointwise consistency
are used. There is no assumption of smoothness or existence for the limit.
-/
namespace CloseFlow
open CompactJets Breakdown NavierStokes FirstRecordBridge Filter Set Topology ContDiff
open scoped Laplacian
noncomputable section

abbrev X := Space × ℝ
abbrev E := Space
abbrev Field (Y : Type) := ℕ → X → Y
def strip (S : ℝ) : Set X := univ ×ˢ Ioo (-S) S
lemma op (S : ℝ) : IsOpen (strip S) := isOpen_univ.prod isOpen_Ioo
lemma inside {S t : ℝ} (ht : t ∈ Ico 0 S) : t ∈ Ioo (-S) S :=
  ⟨by linarith [ht.1,ht.2], ht.2⟩

def vector (i : Fin 3) : X := (unitVector i,0)
def div (J : X →L[ℝ] E) : ℝ := ∑ i : Fin 3, J (vector i) i
def lap (H : X →L[ℝ] X →L[ℝ] E) : E := ∑ i : Fin 3, H (vector i) (vector i)
def grad (P : X →L[ℝ] ℝ) : E := ∑ i : Fin 3, P (vector i) • unitVector i
def error (v : E) (J : X →L[ℝ] E) (H : X →L[ℝ] X →L[ℝ] E) (P : X →L[ℝ] ℝ) :=
  J (0,1) + J (v,0) - (lap H - grad P)

structure Consistent (a : E → E) (S : ℝ) (u : Field E) (p : Field ℝ) : Prop where
  velocity : Bounds (strip S) u
  pressure : Bounds (strip S) p
  start : ∀ x, Tendsto (fun n => u n (x,0)) atTop (𝓝 (a x))
  periodic : ∀ t ∈ Ico 0 S, ∀ n, IsOnePeriodic (fun x => u n (x,t))
  periodicP : ∀ t ∈ Ico 0 S, ∀ n, IsOnePeriodic (fun x => p n (x,t))
  divergence : ∀ x, ∀ t ∈ Ico 0 S,
    Tendsto (fun n => div (D u n (x,t))) atTop (𝓝 0)
  momentum : ∀ x, ∀ t ∈ Ico 0 S,
    Tendsto (fun n => error (u n (x,t)) (D u n (x,t)) (D (D u) n (x,t))
      (D p n (x,t))) atTop (𝓝 0)

def path {Y : Type} [NormedAddCommGroup Y] (f : Field Y) (x : E) (t : ℝ) :=
  limit f (x,t)

variable {S : ℝ} {a : E → E} {u : Field E} {p : Field ℝ}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {f : Field Y}

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
lemma period {t : ℝ}
    (per : ∀ n, IsOnePeriodic (fun x => f n (x,t))) :
    IsOnePeriodic (path f · t) := by
  intro x i
  have he : (fun n => f n (x+unitVector i,t)) = (fun n => f n (x,t)) :=
    funext fun n => per n x i
  exact congrArg (limUnder U) he

lemma sliceD (h : Bounds (strip S) f) {t : ℝ} (ht : t ∈ Ico 0 S) (x v : E) :
    fderiv ℝ (path f · t) x v = limit (D f) (x,t) (v,0) := by
  have hx : (x,t) ∈ strip S := ⟨mem_univ _,inside ht⟩
  have hd := (h.hasD (op S) hx).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x))
  exact congrArg (fun l : E →L[ℝ] Y => l v) hd.fderiv

lemma pathD (h : Bounds (strip S) f) {t : ℝ} (ht : t ∈ Ico 0 S) (x : E) :
    derivWithin (path f x) (Ici 0) t = limit (D f) (x,t) (0,1) := by
  have hx : (x,t) ∈ strip S := ⟨mem_univ _,inside ht⟩
  have hd := (h.hasD (op S) hx).comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id' t))
  exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht.1)

lemma smoothSlice (h : Bounds (strip S) f) {t : ℝ} (ht : t ∈ Ico 0 S) :
    ContDiff ℝ ∞ (path f · t) := by
  apply contDiffOn_univ.mp
  exact (h.smooth (op S)).comp (contDiff_id.prodMk contDiff_const).contDiffOn
    (fun _ _ => ⟨mem_univ _, inside ht⟩)

lemma lapD (h : Bounds (strip S) u) {t : ℝ} (ht : t ∈ Ico 0 S) (x : E)
    (per : IsOnePeriodic (path u · t)) :
    Δ (path u · t) x = lap (limit (D (D u)) (x,t)) := by
  rw [Mild.sum₂ x ⟨smoothSlice h ht,per⟩, lap]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : Mild.D i (path u · t) = fun z => limit (D u) (z,t) (vector i) :=
    funext fun z => sliceD h ht z _
  have hx : (x,t) ∈ strip S := ⟨mem_univ _,inside ht⟩
  have hd := (h.derivative.hasD (op S) hx).comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const t x))
  have hd' := hd.clm_apply (hasFDerivAt_const (vector i) x)
  rw [he]
  unfold Mild.D
  erw [hd'.fderiv]
  simp [vector]

lemma Consistent.div_zero (c : Consistent a S u p) (x : E) {t : ℝ} (ht : t ∈ Ico 0 S) :
    NavierStokes.divergence (path u · t) x = 0 := by
  have hx : (x,t) ∈ strip S := ⟨mem_univ _,inside ht⟩
  have hj := c.velocity.derivative.conv hx
  have conv : Tendsto (fun n => div (D u n (x,t))) U (𝓝 (div (limit (D u) (x,t)))) := by
    unfold div
    apply tendsto_finset_sum
    intro i _
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).tendsto _).comp
      (applied hj (tendsto_const_nhds (x := vector i)))
  rw [← divergence_eq, divergenceAt]
  simp_rw [sliceD c.velocity ht]
  exact tendsto_nhds_unique conv ((c.divergence x t ht).mono_left sub_top)

lemma Consistent.mom (c : Consistent a S u p) (x : E) {t : ℝ} (ht : t ∈ Ico 0 S) :
    derivWithin (path u x) (Ici 0) t + fderiv ℝ (path u · t) x (path u x t) =
       Δ (path u · t) x - gradient (path p · t) x := by
  have hx : (x,t) ∈ strip S := ⟨mem_univ _,inside ht⟩
  have hv := c.velocity.conv hx
  have hj := c.velocity.derivative.conv hx
  have hh := c.velocity.derivative.derivative.conv hx
  have hp := c.pressure.derivative.conv hx
  have hL : Tendsto (fun n => lap (D (D u) n (x,t))) U
      (𝓝 (lap (limit (D (D u)) (x,t)))) := by
    unfold lap
    exact tendsto_finset_sum _ (fun i _ =>
      applied (applied hh tendsto_const_nhds) tendsto_const_nhds)
  have hP : Tendsto (fun n => grad (D p n (x,t))) U (𝓝 (grad (limit (D p) (x,t)))) := by
    unfold grad
    exact tendsto_finset_sum _ (fun i _ => (applied hp tendsto_const_nhds).smul tendsto_const_nhds)
  have hc : Tendsto (fun n => error (u n (x,t)) (D u n (x,t)) (D (D u) n (x,t))
      (D p n (x,t))) U (𝓝 (error (limit u (x,t)) (limit (D u) (x,t))
        (limit (D (D u)) (x,t)) (limit (D p) (x,t)))) :=
    ((applied hj tendsto_const_nhds).add
      (applied hj (hv.prodMk_nhds tendsto_const_nhds))).sub (hL.sub hP)
  have hz := sub_eq_zero.mp (tendsto_nhds_unique hc ((c.momentum x t ht).mono_left sub_top))
  have hd := ((smoothSlice c.pressure ht).differentiable (by simp)) x
  rw [pathD c.velocity ht, sliceD c.velocity ht, lapD c.velocity ht x
    (period (f := u) (t := t) (c.periodic t ht)), ← gradient_eq _ _ hd, gradientAt]
  simp_rw [sliceD c.pressure ht]
  exact hz

theorem Consistent.solution (c : Consistent a S u p) (hS : 0 < S) :
    Restart.Solves a (Ico 0 S) (path u) (path p) where
  mom x _ ht := c.mom x ht
  div x _ ht := c.div_zero x ht
  init x := tendsto_nhds_unique (c.velocity.conv (show (x,(0:ℝ)) ∈ strip S from
    ⟨mem_univ _,neg_lt_zero.mpr hS,hS⟩)) ((c.start x).mono_left sub_top)
  vel := (c.velocity.smooth (op S)).mono fun _ hz => ⟨hz.1,inside hz.2⟩
  pres := (c.pressure.smooth (op S)).mono fun _ hz => ⟨hz.1,inside hz.2⟩
  per t ht := period (f := u) (t := t) (c.periodic t ht)
  pper t ht := period (f := p) (t := t) (c.periodicP t ht)

end
end CloseFlow
#print axioms CloseFlow.Consistent.solution
