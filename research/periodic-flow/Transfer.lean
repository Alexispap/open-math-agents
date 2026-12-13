import Mixed
import MildPoisson

/-!
# Testing the pressure equation at a positive heat time
-/
namespace Pressure
open Breakdown Breakdown.FarField HeatKernelEstimate.Internal MeasureTheory Set Real Topology Filter
open InnerProductSpace Mild
noncomputable section

theorem transfer (f : Slab.Solution) {s a : ℝ} (hs : s ∈ Ioo 0 f.T)
    (ha : 0 < a) (y : Space) (i : Fin 3) :
    π₃ i (∫ z, K a y z • (∑ l, D l (D l (gradient (f.p · s))) z)) =
      -(∑ j, ∑ k, ∫ z, term f s y i j k a z) := by
  have hs' : s ∈ Ico 0 f.T := ⟨hs.1.le,hs.2⟩
  let v := (f.v · s)
  let W (j k : Fin 3) := D i (D j (D k (U k v)))
  let P := gradient (f.p · s)
  have hu : SP v := sp_v f hs'
  have hp : SP P := sp_p f hs'
  have hW (j k : Fin 3) : SP (W j k) := (((hu.tensor k).partial k).partial j).partial i
  have hi : Integrable (fun z => K a y z • (∑ l, D l (D l P) z)) := by
    simp_rw [Finset.smul_sum]
    exact integrable_finset_sum _ (fun l _ => ((hp.partial l).partial l).smul (Kint y ha))
  have he (z : Space) :
      π₃ i (K a y z • (∑ l, D l (D l P) z)) =
        -(∑ j, ∑ k, π₃ j (K a y z • W j k z)) := by
    unfold P
    rw [poisson f hs, map_smul, map_neg, smul_neg]
    simp only [map_sum, map_smul, Finset.smul_sum]
    have hj (l : Fin 3) : π₃ i (unitVector l) = if i = l then 1 else 0 := by
      simp [π₃,unitVector,EuclideanSpace.single_apply]
    simp only [hj,smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]
    rfl
  have h₁ (j k : Fin 3) := (π₃ j).integrable_comp ((hW j k).smul (Kint y ha))
  have h₂ (j : Fin 3) := integrable_finset_sum Finset.univ (fun k _ => h₁ j k)
  rw [← (π₃ i).integral_comp_comm hi]
  simp_rw [he, integral_neg]
  rw [integral_finset_sum _ (fun j _ => h₂ j)]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finset_sum _ (fun k _ => h₁ j k)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(π₃ j).integral_comp_comm ((hW j k).smul (Kint y ha))]
  unfold W
  rw [ibp₃ y i j k (hu.tensor k) ha,
    ← (π₃ j).integral_comp_comm ((hu.tensor k).smul (third_int y i j k ha))]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    change heatKernelThird i j k a (y-z) * (v z k * v z j) =
      heatKernelThird i j k a (y-z) * (v z j * v z k)
    rw [mul_comm (v z k)])

end
end Pressure
#print axioms Pressure.transfer
