import FHKLCotAsymptotic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.NumberTheory.ZetaValues

open Complex Filter Finset Set
open scoped BigOperators
noncomputable section
namespace FHKL.MarkovV091

private theorem real_mem_integerComplement {s : ℝ} (hs : 0 < s) (h₁ : s < 1) :
    (s:ℂ) ∈ Complex.integerComplement := by
  rw [Complex.integerComplement.mem_iff]
  rintro ⟨n,hn⟩
  have hn' := congrArg Complex.re hn
  simp only [Complex.intCast_re, Complex.ofReal_re] at hn'
  have hn0 : (0:ℤ) < n := by exact_mod_cast (hn'.symm ▸ hs)
  have hn1 : n < (1:ℤ) := by exact_mod_cast (hn'.symm ▸ h₁)
  omega

private def cotRealTerm (s : ℝ) (n : ℕ) : ℝ :=
  2*s/(s^2-((n:ℝ)+1)^2)

private theorem cotRealTerm_hasSum {s : ℝ} (hs : 0 < s) (h₁ : s < 1) :
    HasSum (cotRealTerm s) (Real.pi*Real.cot (Real.pi*s)-1/s) := by
  have hm := real_mem_integerComplement hs h₁
  have he (n : ℕ) : cotTerm (s:ℂ) n = (cotRealTerm s n : ℂ) := by
    rw [cotTerm_identity hm]
    unfold cotRealTerm
    push_cast
    rw [show ((s:ℂ)+((n:ℂ)+1))*((s:ℂ)-((n:ℂ)+1)) = (s:ℂ)^2-((n:ℂ)+1)^2 by ring]
    ring
  have h := (Summable_cotTerm hm).hasSum_iff_tendsto_nat.mpr (tendsto_logDeriv_euler_cot_sub hm)
  have H := Complex.hasSum_re h
  simp only [he, Complex.ofReal_re] at H
  rw [← Complex.ofReal_mul,← Complex.ofReal_cot,← Complex.ofReal_mul,
      ← Complex.ofReal_one, ← Complex.ofReal_div,← Complex.ofReal_sub,Complex.ofReal_re] at H
  exact H

/-- Sharp chord estimate for cot(t)-1/t, from the Mittag-Leffler series.
Each denominator is monotone in t², so the endpoint bound is termwise. -/
theorem cotRemainder_linear_lower {x : ℝ} (hx : 0 < x) (hx' : x ≤ Real.pi/2) :
    -(4*x/Real.pi^2) ≤ FHKL.cotRemainder x := by
  let s := x/Real.pi
  have hs : 0 < s := div_pos hx Real.pi_pos
  have hs₁ : s ≤ 1/2 := by dsimp [s]; rw [div_le_iff₀ Real.pi_pos]; linarith
  have hT := cotRealTerm_hasSum hs (by linarith : s < 1)
  have hH := cotRealTerm_hasSum (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1)
  rw [show Real.pi*(1/2)=Real.pi/2 by ring, Real.cot_eq_cos_div_sin,
    Real.cos_pi_div_two,zero_div,mul_zero,zero_sub] at hH
  norm_num at hH
  have hM (n : ℕ) : (2*s)*cotRealTerm (1/2) n ≤ cotRealTerm s n := by
    let c := (n:ℝ)+1
    have hc : 1 ≤ c := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hden₁ : (1/2:ℝ)^2-c^2 < 0 := by nlinarith [sq_nonneg (c-1)]
    have hden₂ : s^2-c^2 < 0 := by
      have hsq := pow_le_pow_left₀ hs.le hs₁ 2
      linarith
    have h_inv := (inv_le_inv_of_neg hden₁ hden₂).mpr (by
      have hsq := pow_le_pow_left₀ hs.le hs₁ 2
      linarith)
    simpa only [cotRealTerm, c, show (2:ℝ)*2⁻¹ = 1 by norm_num, div_eq_mul_inv, one_mul] using
      mul_le_mul_of_nonneg_left h_inv (show 0 ≤ 2*s by positivity)
  have hsum := (hH.summable.mul_left (2*s)).tsum_le_tsum hM hT.summable
  rw [tsum_mul_left,hH.tsum_eq,hT.tsum_eq] at hsum
  have he : Real.pi*s = x := by dsimp [s]; field_simp [Real.pi_ne_zero]
  rw [he] at hsum
  have he' : 1/s = Real.pi/x := by dsimp [s]; field_simp [hx.ne',Real.pi_ne_zero]
  rw [he'] at hsum
  apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
  have hR : Real.pi * FHKL.cotRemainder x = Real.pi * Real.cot x - Real.pi / x := by
    unfold FHKL.cotRemainder
    rw [Real.cot_eq_cos_div_sin]
    ring
  rw [hR]
  convert hsum using 1
  dsimp [s]
  field_simp [Real.pi_ne_zero]
  all_goals ring

end FHKL.MarkovV091
