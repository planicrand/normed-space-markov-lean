import FHKLFiniteDimensionalCorollary
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.lpSpace

open Filter Set Real FHKL.NormGeometry
open scoped Topology ENNReal
noncomputable section
set_option maxHeartbeats 1500000
namespace FHKL.MarkovV091

theorem normSmooth_of_differentiable_slices {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (h : ∀ (x y : X), ‖x‖ = 1 → DifferentiableAt ℝ (fun t : ℝ => ‖x+t • y‖) 0) :
    NormSmooth X := by
  intro x hx f g hf hg
  ext y
  let F (t : ℝ) := ‖x+t • y‖
  let v := deriv F 0
  have hD : HasDerivAt F v 0 := (h x y hx).hasDerivAt
  obtain ⟨hm,hp⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hD
  have aux (u : X →L[ℝ] ℝ) (hu : Norms u x) : u y = v := by
    apply le_antisymm
    · apply ge_of_tendsto hp
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : 0 < t := ht
      have hh := (abs_le.mp (abs_apply_le u hu.1 (x+t • y))).2
      rw [map_add,map_smul,smul_eq_mul,hu.2] at hh
      rw [slope_def_field]
      simp only [F,zero_smul,add_zero,sub_zero]
      exact (le_div_iff₀ ht').2 (by linarith only [hh])
    · apply le_of_tendsto hm
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : t < 0 := ht
      have hh := (abs_le.mp (abs_apply_le u hu.1 (x+t • y))).2
      rw [map_add,map_smul,smul_eq_mul,hu.2] at hh
      rw [slope_def_field]
      simp only [F,zero_smul,add_zero,sub_zero]
      exact (div_le_iff_of_neg ht').2 (by linarith only [hh])
  exact (aux f hf).trans (aux g hg).symm

variable {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)]

private theorem lp2_summable_sq (x : lp E 2) : Summable (fun i => ‖x i‖^2) := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    (lp.memℓp x).summable (show 0 < (2:ℝ≥0∞).toReal by norm_num)

private theorem lp2_norm_sq (x : lp E 2) : ‖x‖^2 = ∑' i, ‖x i‖^2 := by
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
    lp.norm_rpow_eq_tsum (show 0 < (2:ℝ≥0∞).toReal by norm_num) x

variable [∀ i, NormedSpace ℝ (E i)]

/-- A dominated difference quotient transfers differentiability of squared block
norms to their Hilbertian direct sum, without requiring a common modulus. -/
theorem lp2_squared_slice_differentiable
    (h : ∀ (i : ι) (x y : E i), DifferentiableAt ℝ (fun t : ℝ => ‖x+t • y‖^2) 0)
    (x y : lp E 2) :
    DifferentiableAt ℝ (fun t : ℝ => ‖x+t • y‖^2) 0 := by
  let F (i : ι) (t : ℝ) := ‖x i+t • y i‖^2
  let L (i : ι) := deriv (F i) 0
  let D (i : ι) := ‖x i‖^2+2*‖y i‖^2
  have hD : Summable D := (lp2_summable_sq x).add ((lp2_summable_sq y).mul_left 2)
  have hpoint (i : ι) : Tendsto (fun t : ℝ => (F i t-F i 0)/t) (𝓝[≠] 0) (𝓝 (L i)) := by
    have hh := hasDerivAt_iff_tendsto_slope.mp (h i (x i) (y i)).hasDerivAt
    convert hh using 1
    funext t
    rw [slope_def_field,sub_zero]
  have hsmall : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < 1 := by
    have hball : ∀ᶠ t : ℝ in 𝓝 0, t ∈ Metric.ball 0 1 :=
      Metric.ball_mem_nhds (0:ℝ) zero_lt_one
    exact (hball.filter_mono nhdsWithin_le_nhds).mono
      (fun t ht => by simpa only [Metric.mem_ball,Real.dist_eq,sub_zero] using ht)
  have hbd : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i, ‖(F i t-F i 0)/t‖ ≤ D i := by
    filter_upwards [hsmall,self_mem_nhdsWithin] with t hsmall ht i
    have ht' : t ≠ 0 := ht
    have h₁ : |‖x i+t • y i‖-‖x i‖| ≤ |t| * ‖y i‖ := by
      have hh := abs_norm_sub_norm_le (x i+t • y i) (x i)
      simpa only [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] using hh
    have h₂ : ‖x i+t • y i‖+‖x i‖ ≤ 2*‖x i‖+‖y i‖ := by
      have hh := norm_add_le (x i) (t • y i)
      rw [norm_smul,Real.norm_eq_abs] at hh
      linarith only [hh,mul_le_of_le_one_left (norm_nonneg (y i)) hsmall.le]
    have h₃ : ‖y i‖*(2*‖x i‖+‖y i‖) ≤ D i := by
      unfold D
      nlinarith only [sq_nonneg (‖x i‖-‖y i‖)]
    rw [Real.norm_eq_abs,abs_div]
    apply (div_le_iff₀ (abs_pos.mpr ht')).2
    dsimp only [F]
    rw [zero_smul,add_zero,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    rw [mul_comm (‖x i+t • y i‖+‖x i‖)]
    exact (mul_le_mul h₁ h₂ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)).trans
      (by calc
        _ = (‖y i‖*(2*‖x i‖+‖y i‖))*|t| := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (abs_nonneg _))
  have hlim := tendsto_tsum_of_dominated_convergence hD hpoint hbd
  have hEq (t : ℝ) : (∑' i, (F i t-F i 0)/t) =
      ((‖x+t • y‖:ℝ)^2-‖x‖^2)/t := by
    have hA : Summable (fun i => F i t) := lp2_summable_sq (x+t • y)
    have hB : Summable (fun i => F i 0) := by simpa [F] using lp2_summable_sq x
    rw [tsum_div_const,hA.tsum_sub hB,lp2_norm_sq (x+t • y),lp2_norm_sq x]
    simp only [F,zero_smul,add_zero]
    rfl
  have hh : HasDerivAt (fun t : ℝ => ‖x+t • y‖^2) (∑' i, L i) 0 := by
    apply hasDerivAt_iff_tendsto_slope.mpr
    convert hlim using 1
    funext t
    rw [hEq,slope_def_field,sub_zero,zero_smul,add_zero]
  exact hh.differentiableAt

theorem lp2_normSmooth_of_block_slices
    (h : ∀ (i : ι) (x y : E i), DifferentiableAt ℝ (fun t : ℝ => ‖x+t • y‖^2) 0) :
    NormSmooth (lp E 2) := by
  apply normSmooth_of_differentiable_slices
  intro x y hx
  have hD := lp2_squared_slice_differentiable h x y
  have hQ : 0 < ‖x+(0:ℝ) • y‖^2 := by simp [hx]
  have hh := hD.rpow_const (p:=(1/2:ℝ)) (Or.inl hQ.ne')
  simp only [← Real.sqrt_eq_rpow] at hh
  have he : (fun t : ℝ => sqrt (‖x+t • y‖^2)) = fun t : ℝ => ‖x+t • y‖ := by
    funext t
    exact sqrt_sq (norm_nonneg _)
  rwa [he] at hh

end FHKL.MarkovV091
