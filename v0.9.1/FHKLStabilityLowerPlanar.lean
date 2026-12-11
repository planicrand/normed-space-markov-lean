import FHKLStabilityOscMass
import FHKLStabilityPlaneLink

open Filter Set MeasureTheory Module
open scoped Topology
noncomputable section
set_option maxHeartbeats 3200000
namespace FHKL.MarkovV091.Spectral

private theorem spectralInf_of_uniform_pressure {P Q : ℝ → ℝ} {a ε : ℝ}
    (hP : BddBelow (range (fun u => P u-a*u)))
    (hQ : BddBelow (range (fun u => Q u-a*u)))
    (h : ∀ u, |P u-Q u| ≤ ε) :
    |Spectrum.spectrum P a-Spectrum.spectrum Q a| ≤ ε := by
  have h₁ : Spectrum.spectrum P a-ε ≤ Spectrum.spectrum Q a := by
    apply le_csInf (range_nonempty _)
    rintro _ ⟨u,rfl⟩
    have h' := csInf_le hP (mem_range_self u)
    change Spectrum.spectrum P a ≤ P u-a*u at h'
    linarith only [h',(abs_le.mp (h u)).2]
  have h₂ : Spectrum.spectrum Q a-ε ≤ Spectrum.spectrum P a := by
    apply le_csInf (range_nonempty _)
    rintro _ ⟨u,rfl⟩
    have h' := csInf_le hQ (mem_range_self u)
    change Spectrum.spectrum Q a ≤ Q u-a*u at h'
    linarith only [h',(abs_le.mp (h u)).1]
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

private theorem two_profiles_for_oscillation :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ≥ 1,
      ∃ S T : SupportingLines (Ioi (0:ℝ)), ∀ u,
        logSlopeDiff (supportBasis S) (supportBasis T) u =
          (2*δ)*stabilityOscillation l u := by
  obtain ⟨C,hC,hMass⟩ := stabilityOscillation_uniform_mass_tails
  let δ := (16*(1+3*C))⁻¹
  have hδ : 0 < δ := inv_pos.mpr (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro l hl
  let g := stabilityOscillation l
  let g₁ := stabilityOscillationD l
  let g₂ := stabilityOscillationD2 l
  let Q (t : ℝ) := |g₂ t|
  let m := stabilityOscillationMass l
  let P := leftMass Q
  let A := hingedPrimitive Q
  obtain ⟨hi,hmI,hm0,hmC,hP0,hP1⟩ := hMass l hl
  obtain ⟨hg,hg1,hg2c⟩ := stabilityOscillation_explicit_derivatives l
  obtain ⟨⟨hgb,hgt⟩,hg1b,hg1t⟩ := stabilityOscillation_endpoint_limits hl
  have hP (t : ℝ) : HasDerivAt P (|g₂ t|) t := leftMass_hasDerivAt hg2c.abs hi.abs t
  have hA (t : ℝ) : HasDerivAt A (P t) t := hinged_hasDerivAt hg2c.abs hi.abs hmI t
  have hAb := hinged_atBot hg2c.abs hmI
  have hAt := hinged_atTop hg2c.abs hi.abs hmI
    (fun t => congrArg abs (stabilityOscillationD2_even l t))
  have hδm : δ*m ≤ 1/16 := by
    unfold δ
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hmC,hC]
  have hδC : δ*(2*C+m) ≤ 1/8 := by
    unfold δ
    rw [← div_eq_inv_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hmC,hC]
  have hTail (u : ℝ) : |g₁ u| ≤ P u ∧ |g₁ u| ≤ m-P u :=
    leftMass_bounds_signed_primitive hi hg1 hg1b hg1t u
  have hbuild {s : ℝ} (hs : |s| ≤ 1) :=
    compensated_log_profile (f₀:=stabilityLogisticPrimitive) (p₀:=stabilityLogistic)
      (A:=A) (P:=P) (g:=g) (g₁:=g₁) (g₂:=g₂) (m:=m) (C:=C) (δ:=δ)
      hm0 hC.le hδ hδm hδC stabilityLogisticPrimitive_hasDerivAt stabilityLogistic_hasDerivAt
      hA hP hg hg1 stabilityLogisticBounds hP0 hP1 (fun u => (hTail u).1) (fun u => (hTail u).2)
      stabilityLogisticPrimitive_atBot stabilityLogisticPrimitive_atTop hAb hAt hgb hgt hs
  obtain ⟨S,hS⟩ := hbuild (s:=1) (by norm_num)
  obtain ⟨T,hT⟩ := hbuild (s:= -1) (by norm_num)
  refine ⟨S,T,fun u => ?_⟩
  unfold logSlopeDiff profileDifference
  rw [support_log_profile_eq S hS,support_log_profile_eq T hT]
  ring

/-- Matching logarithmic lower bound witnessed by two actual, normalized,
sign-invariant planar normed spaces. -/
theorem paper_planar_stability_lower :
    ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ S T : SupportingLines (Ioi (0:ℝ)),
        (∀ a ∈ Ioo (0:ℝ) 1,
          |Spectrum.spectrum (sechPressure (planarWeight (supportBasis S))) a -
            Spectrum.spectrum (sechPressure (planarWeight (supportBasis T))) a| ≤ ε) ∧
        c/Real.log (1/ε) ≤
          |Real.log (supportNorm S (1,1)/supportNorm T (1,1))| := by
  obtain ⟨δ,hδ,hBuild⟩ := two_profiles_for_oscillation
  obtain ⟨C,hC,hHidden⟩ := stabilityOscillation_hidden
  let D := max 1 (2*δ*C)
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  let Z := max 1 (Real.log D)
  have hZ : 1 ≤ Z := le_max_left _ _
  refine ⟨δ/32,Real.exp (-Z),by positivity,Real.exp_pos _,?_⟩
  intro ε hε hε₀
  have heLog := Real.log_le_log hε hε₀
  rw [Real.log_exp] at heLog
  let L := Real.log (1/ε)
  have hL : Z ≤ L := by unfold L; rw [one_div,Real.log_inv]; linarith only [heLog]
  have hL0 : 0 < L := zero_lt_one.trans_le (hZ.trans hL)
  let l := 32 * Real.log (D/ε)
  have hlEq : l = 32*(Real.log D+L) := by
    unfold l L
    rw [Real.log_div hD.ne' hε.ne',one_div,Real.log_inv,sub_eq_add_neg]
  have hDlog : 0 ≤ Real.log D := Real.log_nonneg (le_max_left _ _)
  have hl : 1 ≤ l := by rw [hlEq]; linarith only [hZ,hL,hDlog]
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  have hlUp : l ≤ 64*L := by
    rw [hlEq]
    linarith only [(le_max_right 1 (Real.log D)).trans hL]
  have hExp : Real.exp (-l/32) = ε/D := by
    have he : -l/32 = -Real.log (D/ε) := by unfold l; ring
    rw [he,Real.exp_neg,Real.exp_log (div_pos hD hε),inv_div]
  obtain ⟨S,T,hST⟩ := hBuild l hl
  let e := supportBasis S
  let f := supportBasis T
  have hNorme := support_basis_normalized S
  have hNormf := support_basis_normalized T
  have he (t : ℝ) : planarWeight e (-t) = planarWeight e t := support_basis_even S t
  have hf (t : ℝ) : planarWeight f (-t) = planarWeight f t := support_basis_even T t
  have hPr (u : ℝ) : |sechPressure (planarWeight e) u-sechPressure (planarWeight f) u| ≤ ε := by
    rw [← planar_sech_difference e f he hf]
    change |stabilityConv sechKernel (logSlopeDiff (supportBasis S) (supportBasis T)) u| ≤ ε
    simp_rw [show logSlopeDiff (supportBasis S) (supportBasis T) =
      (fun t => (2*δ)*stabilityOscillation l t) from funext hST]
    unfold stabilityConv
    have heq (t : ℝ) : sechKernel t*(2*δ*stabilityOscillation l (u-t)) =
        (2*δ)*(sechKernel t*stabilityOscillation l (u-t)) := by ring
    simp only [heq,integral_const_mul,abs_mul,abs_of_nonneg (show 0 ≤ 2*δ by positivity)]
    have hh := hHidden l hl u
    rw [hExp] at hh
    refine (mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*δ by positivity)).trans ?_
    have hCD : (2*δ*C)/D ≤ 1 := (div_le_one hD).mpr (le_max_right _ _)
    have hL : l⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hl
    have hCL : (2*δ*C)/D*l⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hL (by positivity)).trans (by simpa only [mul_one] using hCD)
    have h' := mul_le_of_le_one_left hε.le hCL
    convert h' using 1
    · ring
  refine ⟨S,T,?_,?_⟩
  · intro a ha
    exact spectralInf_of_uniform_pressure (planar_obj_bdd e hNorme.1 hNorme.2 he ha)
      (planar_obj_bdd f hNormf.1 hNormf.2 hf ha) hPr
  · have hlog : Real.log (supportNorm S (1,1)/supportNorm T (1,1)) =
      (2*δ)*l⁻¹ := by
      rw [← support_basis_weight,← support_basis_weight]
      rw [Real.log_div (norm_pos_iff.mpr (planar_slice_ne_zero e 1)).ne'
        (norm_pos_iff.mpr (planar_slice_ne_zero f 1)).ne']
      have h := hST 0
      unfold logSlopeDiff profileDifference at h
      rw [Real.exp_zero,stabilityOscillation_zero] at h
      exact h
    rw [hlog,abs_of_pos (show 0 < (2*δ)*l⁻¹ by positivity)]
    change δ/32/L ≤ (2*δ)*l⁻¹
    rw [← div_eq_mul_inv]
    apply (div_le_div_iff₀ hL0 hl0).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlUp hδ.le]

end FHKL.MarkovV091.Spectral
