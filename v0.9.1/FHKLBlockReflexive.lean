import FHKLSmoothBadBlocks
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2

open Filter Set Real NormedSpace FHKL.NormMarkov
open scoped ENNReal Topology
noncomputable section
set_option maxHeartbeats 1300000
namespace FHKL.MarkovV091

section Transfer
variable {ι : Type*} {E F : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedAddCommGroup (F i)]

private theorem lp2_mem (x : lp E 2) : Summable (fun i => ‖x i‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    (lp.memℓp x).summable (show 0 < (2:ℝ≥0∞).toReal by norm_num)

private theorem lp2_sq (x : lp E 2) : ‖x‖^2 = ∑' i, ‖x i‖^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.norm_rpow_eq_tsum (show 0 < (2:ℝ≥0∞).toReal by norm_num) x

private def lp2FamilyFun (f : ∀ i, E i → F i) {C : ℝ} (_hC : 0 ≤ C)
    (hf : ∀ i x, ‖f i x‖ ≤ C*‖x‖) (x : lp E 2) : lp F 2 :=
  ⟨fun i => f i (x i), by
    apply (memℓp_gen_iff (p:=2) (by norm_num : 0 < (2:ℝ≥0∞).toReal)).2
    simp only [ENNReal.toReal_ofNat,Real.rpow_two]
    apply ((lp2_mem x).mul_left (C^2)).of_nonneg_of_le
    · intro i
      positivity
    · intro i
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hf i (x i)) 2⟩

private theorem lp2FamilyFun_bound (f : ∀ i, E i → F i) {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ i x, ‖f i x‖ ≤ C*‖x‖) (x : lp E 2) :
    ‖lp2FamilyFun f hC hf x‖ ≤ C*‖x‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg hC (norm_nonneg _))
  rw [lp2_sq,mul_pow,lp2_sq,← tsum_mul_left]
  apply (lp2_mem (lp2FamilyFun f hC hf x)).tsum_le_tsum _
    ((lp2_mem x).mul_left (C^2))
  intro i
  change ‖f i (x i)‖^2 ≤ C^2 * ‖x i‖^2
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hf i (x i)) 2

variable [∀ i, NormedSpace ℝ (E i)] [∀ i, NormedSpace ℝ (F i)]

/-- Uniformly bounded block equivalences give an equivalence of their Hilbertian sums. -/
def lp2FamilyEquiv (e : ∀ i, E i ≃ₗ[ℝ] F i) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (he : ∀ i x, ‖e i x‖ ≤ C*‖x‖) (hi : ∀ i x, ‖(e i).symm x‖ ≤ D*‖x‖) :
    lp E 2 ≃L[ℝ] lp F 2 :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := lp2FamilyFun (fun i => e i) hC he
      invFun := lp2FamilyFun (fun i => (e i).symm) hD hi
      left_inv := by intro x; apply Subtype.ext; funext i; exact (e i).symm_apply_apply _
      right_inv := by intro x; apply Subtype.ext; funext i; exact (e i).apply_symm_apply _
      map_add' := by intro x y; apply Subtype.ext; funext i; exact map_add (e i) _ _
      map_smul' := by intro a x; apply Subtype.ext; funext i; exact map_smul (e i) _ _ }
    C D (lp2FamilyFun_bound (fun i => e i) hC he) (lp2FamilyFun_bound (fun i => (e i).symm) hD hi)

end Transfer
section Blocks
variable (p : ℕ → ℝ≥0∞) [∀ n, Fact (1 ≤ p n)]

private theorem twoCoordinate_norm_le {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : 1 ≤ q.toReal)
    (z : PiLp q (fun _ : Fin 2 => ℝ)) : ‖z‖ ≤ |z 0|+|z 1| := by
  have hq0 := zero_lt_one.trans_le hq
  have hpos : 0 ≤ |z 0|+|z 1| := by positivity
  rw [PiLp.norm_eq_sum hq0,Fin.sum_univ_two,norm_eq_abs,norm_eq_abs]
  refine (rpow_le_rpow (add_nonneg (rpow_nonneg (abs_nonneg _) _) (rpow_nonneg (abs_nonneg _) _))
    (add_rpow_le_rpow_add (abs_nonneg _) (abs_nonneg _) hq) (by positivity)).trans_eq ?_
  rw [← rpow_mul hpos,mul_one_div_cancel hq0.ne',rpow_one]

private def blockEuclideanCoord (n : ℕ) :
    PowerBlock p n ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := WithLp.toLp 2 (fun i => z i)
  invFun z := WithLp.toLp (p n) (fun i => z i)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem powerBlockSum_reflexive (hp : ∀ n, 1 < (p n).toReal) : IsReflexiveReal (PowerBlockSum p) := by
  let H := lp (fun _ : ℕ => EuclideanSpace ℝ (Fin 2)) 2
  have hH : IsReflexiveReal H := real_hilbert_reflexive H
  apply reflexive_of_continuous_equiv _ hH
  refine lp2FamilyEquiv (blockEuclideanCoord p) 2 2 (by norm_num) (by norm_num) ?_ ?_
  · intro n x
    refine (twoCoordinate_norm_le (by norm_num) (blockEuclideanCoord p n x)).trans ?_
    change |x 0|+|x 1| ≤ _
    have ha := PiLp.norm_apply_le x 0
    have hb := PiLp.norm_apply_le x 1
    rw [norm_eq_abs] at ha hb
    linarith only [ha,hb]
  · intro n x
    refine (twoCoordinate_norm_le (hp n).le ((blockEuclideanCoord p n).symm x)).trans ?_
    change |x 0|+|x 1| ≤ _
    have ha := PiLp.norm_apply_le x 0
    have hb := PiLp.norm_apply_le x 1
    rw [norm_eq_abs] at ha hb
    linarith only [ha,hb]

/-- Smooth reflexive ℓ² sums with the exact finite constants from the nonsmooth plane. -/
theorem paper_smooth_reflexive_bad (hp : ∀ n, 1 < (p n).toReal)
    (hlim : Tendsto (fun n => (p n).toReal) atTop (𝓝 1)) :
    NormSmooth (PowerBlockSum p) ∧ IsReflexiveReal (PowerBlockSum p) ∧
    (∀ d k, markovConstant (PowerBlockSum p) d k = FHKL.MOrder d k) ∧
    ∀ k : ℕ, Tendsto (fun d : ℕ => markovConstant (PowerBlockSum p) d k/(NormMarkov.scale d)^k)
      atTop (𝓝 ((2/π)^k)) := by
  refine ⟨powerBlockSum_smooth p hp,powerBlockSum_reflexive p hp,powerBlockSum_markov_eq p hp hlim,?_⟩
  intro k
  simp_rw [powerBlockSum_markov_eq p hp hlim]
  exact (FHKL.Completion.paper_main k).2

end Blocks
end FHKL.MarkovV091
