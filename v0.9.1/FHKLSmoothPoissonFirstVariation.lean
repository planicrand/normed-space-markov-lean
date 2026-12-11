import FHKLSmoothPoissonLimit
import FHKLSmoothPoissonAffine

open Filter Set MeasureTheory FHKL.Completion
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000
namespace FHKL.MarkovV091

def smoothBeta (Q : ℝ → ℝ) (x a δ : ℝ) : ℝ :=
  (1/Real.pi) * ∫ t : ℝ, smoothPoissonRemainder Q x a δ t/t^2

theorem smooth_remainder_local {Q : ℝ → ℝ} {x a δ C α : ℝ}
    (hrem : ∀ t, |t| ≤ δ → |centeredWeight Q x t-a*t| ≤ C*|t|^(1+α)) :
    ∀ t, |t| ≤ δ → |smoothPoissonRemainder Q x a δ t| ≤ C*|t|^(1+α) := by
  intro t ht
  simpa only [smoothPoissonRemainder,clippedAffine,indicator_of_mem (show t ∈ Icc (-δ) δ from abs_le.mp ht)] using hrem t ht

theorem clipped_affine_integral {a δ c h : ℝ} (hδ : 0 < δ) :
    (∫ t, unitKernel c h t*clippedAffine a δ t) =
      a*(∫ t in -δ..δ, unitKernel c h t*t) := by
  have hh : (fun t => unitKernel c h t*clippedAffine a δ t) =
      (Icc (-δ) δ).indicator (fun t => a*(unitKernel c h t*t)) := by
    funext t
    unfold clippedAffine
    by_cases ht : t ∈ Icc (-δ) δ
    · simp only [indicator_of_mem ht]; ring
    · simp only [indicator_of_notMem ht,mul_zero]
  rw [hh,integral_indicator measurableSet_Icc,integral_const_mul,
    intervalIntegral.integral_of_le (show -δ ≤ δ by linarith only [hδ]),integral_Icc_eq_integral_Ioc]

/-- The first variation of the actual Poisson extension, on any fixed ray into the upper half-plane. -/
theorem smooth_poisson_first_variation {Q : ℝ → ℝ} (hQ : poissonH1 Q)
    {x a δ C α u v : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hα : 0 < α) (hv : 0 < v)
    (hrem : ∀ t, |t| ≤ δ → |centeredWeight Q x t-a*t| ≤ C*|t|^(1+α))
    {e : ℕ → ℝ} (he : ∀ n, 0 < e n) (h₀ : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun n => (generalPoisson Q (x+e n*u) (e n*v)-Q x)/e n)
      atTop (𝓝 (a*u+smoothBeta Q x a δ*v)) := by
  let B := smoothPoissonRemainder Q x a δ
  let R := max 1 (max |u| v)
  have hB : poissonH1 B := smoothPoissonRemainder_H1 hQ x a δ
  have hremB : ∀ t, |t| ≤ δ → |B t| ≤ C*|t|^(1+α) := smooth_remainder_local hrem
  have hI := integrable_remainder_over_sq hB hδ hC hα hremB
  have hh (n : ℕ) : 0 < e n*v := mul_pos (he n) hv
  have hremT := poisson_remainder_first_variation hB hI hδ hC hα (le_max_left 1 (max |u| v))
    hremB (c:=fun n => e n*u) (h:=fun n => e n*v) he h₀
    (fun n => by
      rw [abs_mul,abs_of_pos (he n),mul_comm R]
      exact mul_le_mul_of_nonneg_left ((le_max_left |u| v).trans (le_max_right 1 _)) (he n).le)
    hh
    (fun n => by
      rw [mul_comm R]
      exact mul_le_mul_of_nonneg_left ((le_max_right |u| v).trans (le_max_right 1 _)) (he n).le)
  have hrem' : Tendsto (fun n => (∫ t, unitKernel (e n*u) (e n*v) t*B t)/e n -
      smoothBeta Q x a δ*v) atTop (𝓝 0) := by
    apply hremT.congr'
    exact Eventually.of_forall fun n => by
      dsimp only
      unfold smoothBeta
      field_simp [(he n).ne',Real.pi_ne_zero]
      ring
  have hrem'' := hrem'.add_const (smoothBeta Q x a δ*v)
  simp only [sub_add_cancel,zero_add] at hrem''
  have hAff := (affine_kernel_first_variation (u:=u) hδ hv he h₀).const_mul a
  apply (hAff.add hrem'').congr'
  exact Eventually.of_forall fun n => by
    dsimp only
    rw [centeredWeight_Poisson hQ x _ _ (hh n)]
    have hi (W : ℝ → ℝ) (hW : poissonH1 W) :
        Integrable (fun t => unitKernel (e n*u) (e n*v) t*W t) := by
      simpa only [unitKernel,mul_assoc] using
        (kernel_integrable_of_H1 hW (e n*u) (e n*v) (hh n)).const_mul (1/Real.pi)
    have hSplit : (fun t => unitKernel (e n*u) (e n*v) t*centeredWeight Q x t) =
        fun t => unitKernel (e n*u) (e n*v) t*clippedAffine a δ t+
          unitKernel (e n*u) (e n*v) t*B t := by
      funext t
      unfold B smoothPoissonRemainder
      ring
    rw [hSplit,integral_add (hi _ (clippedAffine_H1 a δ)) (hi _ hB),
        clipped_affine_integral hδ,add_div,mul_div_assoc]
end FHKL.MarkovV091
