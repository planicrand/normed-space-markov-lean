import MarkovNormSublinearUpper
import MarkovNormSublinearLower

open Filter
open scoped Topology

namespace FHKL.MarkovV091

open FHKL.NormGeometry FHKL.NormMarkov

/-- The normed-space limit in Theorem 1.5 for the diverging-order sublinear regime. -/
theorem normed_sublinear_limit_diverging_orders (X : Type*) [NormedAddCommGroup X]
    [NormedSpace ℝ X] {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)
    (hsub : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => (markovConstant X d (k d)) ^ ((k d : ℝ)⁻¹) /
      ((d : ℝ) * Real.log ((d : ℝ) / (k d : ℝ)))) atTop
      (𝓝 (2 * initialSlope X / Real.pi)) := by
  let c := 2 * initialSlope X / Real.pi
  have hp : ∀ᶠ d in atTop, 0 < k d := hk.eventually (eventually_gt_atTop 0)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    change a < c at ha
    have he := FHKL.MarkovV09.eventually_normed_sublinear_lower X hp hsub
      (ε := (c-a)/2) (by linarith)
    filter_upwards [he] with d hd
    change c - (c-a)/2 ≤ _ at hd
    linarith
  · intro a ha
    change c < a at ha
    have he := FHKL.MarkovV09.eventually_normed_sublinear_upper X hk hsub
      (ε := (a-c)/2) (by linarith)
    filter_upwards [he] with d hd
    change _ ≤ c + (a-c)/2 at hd
    linarith

end FHKL.MarkovV091

#print axioms FHKL.MarkovV091.normed_sublinear_limit_diverging_orders
