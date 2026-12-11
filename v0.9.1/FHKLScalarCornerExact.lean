import FHKLCompletion

open FHKL FHKL.Completion
namespace FHKL.MarkovV091

/-- Uniform corner estimate with the original normalization, including the
real boundary. The remainder is expressed with explicit O constants. -/
theorem paper_scalar_corner :
    ∀ R : ℝ, 0 < R → ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ η → ∀ w : ℂ, ‖w‖ ≤ R → 0 ≤ w.im →
        |poisson (1 + (ε:ℂ)*w) -
          (ε*w.im/Real.pi)*Real.log (1/ε)| ≤ C*ε := by
  intro R hR
  obtain ⟨C,η,hC,hη,h⟩ := corner_scaling R hR
  refine ⟨C,η,hC,hη,?_⟩
  intro ε hε hεη w hw hi
  simpa only [one_div, abs_of_nonneg hi] using h ε hε hεη w hw

end FHKL.MarkovV091
