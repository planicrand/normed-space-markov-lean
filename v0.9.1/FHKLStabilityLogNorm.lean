import FHKLStabilityTangent
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Basis.Fin

open Filter Set Module
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace FHKL.MarkovV091.Spectral

def expLogProfile (f : ℝ → ℝ) (t : ℝ) := Real.exp (f (Real.log t))

theorem expLogProfile_hasDerivAt {f p : ℝ → ℝ} (h : ∀ u, HasDerivAt f (p u) u)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (expLogProfile f) (expLogProfile f t*p (Real.log t)/t) t := by
  have hs := ((h (Real.log t)).comp t (Real.hasDerivAt_log ht.ne')).exp
  convert hs using 1
  unfold expLogProfile
  simp only [Function.comp_apply]
  ring

theorem expLogProfile_second {f p q : ℝ → ℝ} (h : ∀ u, HasDerivAt f (p u) u)
    (hp : ∀ u, HasDerivAt p (q u) u) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (expLogProfile f))
      (expLogProfile f t/t^2*(q (Real.log t)-p (Real.log t)*(1-p (Real.log t)))) t := by
  have ha := expLogProfile_hasDerivAt h ht
  have hb := (hp (Real.log t)).comp t (Real.hasDerivAt_log ht.ne')
  have hh := (ha.mul hb).div (hasDerivAt_id t) ht.ne'
  have he : HasDerivAt (fun x => expLogProfile f x*p (Real.log x)/x)
      (expLogProfile f t/t^2*(q (Real.log t)-p (Real.log t)*(1-p (Real.log t)))) t := by
    convert hh using 1
    simp only [id_eq,Function.comp_apply,Pi.mul_apply,mul_one]
    field_simp [ht.ne']
    ring
  apply he.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds ht] with x hx
  exact (expLogProfile_hasDerivAt h hx).deriv

private theorem positiveProfile_asymptotes {f : ℝ → ℝ}
    (h₀ : Tendsto f atBot (𝓝 0))
    (hInf : Tendsto (fun u => f u-u) atTop (𝓝 0)) :
    Tendsto (expLogProfile f) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun t => expLogProfile f t/t) atTop (𝓝 1) := by
  have hlog : Tendsto Real.log (𝓝[>] (0:ℝ)) atBot :=
    Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono _ (fun _ ht => ne_of_gt ht))
  constructor
  · simpa only [expLogProfile,Real.exp_zero,Function.comp_def] using
      (Real.continuous_exp.continuousAt (x:=0)).tendsto.comp (h₀.comp hlog)
  · have hh := (Real.continuous_exp.continuousAt (x:=0)).tendsto.comp
      (hInf.comp Real.tendsto_log_atTop)
    rw [Real.exp_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    change Real.exp (f (Real.log t)-Real.log t) = _
    rw [Real.exp_sub,Real.exp_log ht]
    rfl

/-- The differential inequality which ensures convexity after exponentiating
and changing variables is sufficient to realize the log-profile by a
normalized sign-invariant norm. -/
theorem support_realization_of_log_profile {f p q : ℝ → ℝ}
    (h : ∀ u, HasDerivAt f (p u) u) (hp : ∀ u, HasDerivAt p (q u) u)
    (hb : ∀ u, p u ∈ Icc (0:ℝ) 1)
    (hc : ∀ u, p u*(1-p u) ≤ q u)
    (h₀ : Tendsto f atBot (𝓝 0))
    (hInf : Tendsto (fun u => f u-u) atTop (𝓝 0)) :
    ∃ S : SupportingLines (Ioi (0:ℝ)), ∀ t, 0 < t →
      supportNorm S (1,t) = expLogProfile f t := by
  let W := expLogProfile f
  let s (t : ℝ) := W t*p (Real.log t)/t
  have hD (t : ℝ) (ht : 0 < t) : HasDerivAt W (s t) t := expLogProfile_hasDerivAt h ht
  have h₂ (t : ℝ) (ht : 0 < t) := expLogProfile_second h hp ht
  have hC : ConvexOn ℝ (Ioi 0) W := by
    apply convexOn_of_deriv2_nonneg' (convex_Ioi _)
      (fun t ht => (hD t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (h₂ t ht).differentiableAt.differentiableWithinAt)
    intro t ht
    change 0 ≤ deriv (deriv W) t
    rw [(h₂ t ht).deriv]
    exact mul_nonneg (by unfold expLogProfile; positivity) (sub_nonneg.mpr (hc (Real.log t)))
  obtain ⟨hW₀,hWInf⟩ := positiveProfile_asymptotes h₀ hInf
  apply exists_supportingLines_of_tangents hC hD _ hW₀ hWInf
  intro t ht
  have hWt : 0 ≤ W t := Real.exp_nonneg _
  refine ⟨div_nonneg (mul_nonneg hWt (hb _).1) ht.le,?_⟩
  unfold s
  rw [div_mul_cancel₀ _ ht.ne',← mul_one_sub]
  exact mul_nonneg hWt (sub_nonneg.mpr (hb _).2)

end FHKL.MarkovV091.Spectral
