import FHKLStabilityLogNorm

open Filter Set
open scoped Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace FHKL.MarkovV091.Spectral

/-- Compensation for the absolute curvature of an oscillation. The assumptions
are stated for primitives, so the same calculus works with any integrable
oscillation envelope and a logistic background. -/
theorem compensated_log_profile {f₀ p₀ A P g g₁ g₂ : ℝ → ℝ}
    {m C δ : ℝ} (hm : 0 ≤ m) (_hC : 0 ≤ C) (hδ : 0 < δ)
    (hδm : δ*m ≤ 1/16) (hδC : δ*(2*C+m) ≤ 1/8)
    (h0 : ∀ t, HasDerivAt f₀ (p₀ t) t)
    (h01 : ∀ t, HasDerivAt p₀ (2*p₀ t*(1-p₀ t)) t)
    (hA : ∀ t, HasDerivAt A (P t) t)
    (hP : ∀ t, HasDerivAt P (|g₂ t|) t)
    (hg : ∀ t, HasDerivAt g (g₁ t) t) (hg₁ : ∀ t, HasDerivAt g₁ (g₂ t) t)
    (hp : ∀ t, p₀ t ∈ Icc (0:ℝ) 1)
    (hP₀ : ∀ t, P t ≤ C*p₀ t) (hP₁ : ∀ t, m-P t ≤ C*(1-p₀ t))
    (hTail₀ : ∀ t, |g₁ t| ≤ P t) (hTail₁ : ∀ t, |g₁ t| ≤ m-P t)
    (hF₀ : Tendsto f₀ atBot (𝓝 0))
    (hFInf : Tendsto (fun t => f₀ t-t) atTop (𝓝 0))
    (hA₀ : Tendsto A atBot (𝓝 0))
    (hAInf : Tendsto (fun t => A t-m*t) atTop (𝓝 0))
    (hg₀ : Tendsto g atBot (𝓝 0)) (hgInf : Tendsto g atTop (𝓝 0))
    {s : ℝ} (hs : |s| ≤ 1) :
    let f := fun t => (1-δ*m)*f₀ t + δ*(A t+s*g t)
    ∃ S : SupportingLines (Ioi (0:ℝ)), ∀ t, 0 < t →
      supportNorm S (1,t) = expLogProfile f t := by
  let f (t : ℝ) := (1-δ*m)*f₀ t+δ*(A t+s*g t)
  let p (t : ℝ) := (1-δ*m)*p₀ t+δ*(P t+s*g₁ t)
  let q (t : ℝ) := (1-δ*m)*(2*p₀ t*(1-p₀ t))+δ*(|g₂ t|+s*g₂ t)
  have hF (t : ℝ) : HasDerivAt f (p t) t :=
    ((h0 t).const_mul _).add (((hA t).add ((hg t).const_mul s)).const_mul δ)
  have hpD (t : ℝ) : HasDerivAt p (q t) t :=
    ((h01 t).const_mul _).add (((hP t).add ((hg₁ t).const_mul s)).const_mul δ)
  have hpos : 0 ≤ 1-δ*m := by linarith only [hδm]
  have hs_abs (t : ℝ) : |s*g₁ t| ≤ |g₁ t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  have hpn (t : ℝ) : p t ∈ Icc 0 1 := by
    have hleft := (abs_le.mp ((hs_abs t).trans (hTail₀ t))).1
    have hright := (abs_le.mp ((hs_abs t).trans (hTail₁ t))).2
    constructor
    · exact add_nonneg (mul_nonneg hpos (hp t).1) (mul_nonneg hδ.le (by linarith only [hleft]))
    · have hbase := mul_le_mul_of_nonneg_left (hp t).2 hpos
      have hres := mul_le_mul_of_nonneg_left (show P t+s*g₁ t ≤ m by linarith only [hright]) hδ.le
      unfold p
      linarith only [hbase,hres]
  have hpUp (t : ℝ) : p t ≤ (9/8:ℝ)*p₀ t := by
    have hu := (abs_le.mp ((hs_abs t).trans (hTail₀ t))).2
    have hh := mul_le_mul_of_nonneg_left
      (show P t+s*g₁ t ≤ (2*C)*p₀ t by linarith only [hu,hP₀ t]) hδ.le
    have htemp : δ*(2*C) ≤ 1/8 := by
      nlinarith only [hδC,mul_nonneg hδ.le hm]
    have hb := mul_le_mul_of_nonneg_right (show 0 ≤ δ*m from mul_nonneg hδ.le hm) (hp t).1
    have hb' := mul_le_mul_of_nonneg_right htemp (hp t).1
    unfold p
    nlinarith only [hh,hb,hb']
  have hqUp (t : ℝ) : 1-p t ≤ (9/8:ℝ)*(1-p₀ t) := by
    have hu := (abs_le.mp ((hs_abs t).trans (hTail₁ t))).1
    have hh := mul_le_mul_of_nonneg_left
      (show m-P t-s*g₁ t ≤ (2*C)*(1-p₀ t) by linarith only [hu,hP₁ t]) hδ.le
    have htemp : δ*(2*C) ≤ 1/8 := by
      nlinarith only [hδC,mul_nonneg hδ.le hm]
    have hb := mul_le_mul_of_nonneg_right (show 0 ≤ δ*m from mul_nonneg hδ.le hm) (sub_nonneg.mpr (hp t).2)
    have hb' := mul_le_mul_of_nonneg_right htemp (sub_nonneg.mpr (hp t).2)
    unfold p
    nlinarith only [hh,hb,hb']
  have hqp (t : ℝ) : p t*(1-p t) ≤ q t := by
    have hg2 : |s*g₂ t| ≤ |g₂ t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hs
    have hG := mul_nonneg hδ.le
      (show 0 ≤ |g₂ t|+s*g₂ t by linarith only [(abs_le.mp hg2).1])
    have hZ : 0 ≤ p₀ t*(1-p₀ t) := mul_nonneg (hp t).1 (sub_nonneg.mpr (hp t).2)
    have hq' := mul_le_mul (hpUp t) (hqUp t) (sub_nonneg.mpr (hpn t).2)
      (mul_nonneg (by norm_num) (hp t).1)
    have hh := mul_le_mul_of_nonneg_right hδm hZ
    unfold q
    nlinarith only [hG,hq',hh,hZ]
  have hfBot : Tendsto f atBot (𝓝 0) := by
    simpa only [f,mul_zero,zero_add,add_zero] using
      (hF₀.const_mul (1-δ*m)).add ((hA₀.add (hg₀.const_mul s)).const_mul δ)
  have hfTop : Tendsto (fun t => f t-t) atTop (𝓝 0) := by
    have hh := (hFInf.const_mul (1-δ*m)).add ((hAInf.add (hgInf.const_mul s)).const_mul δ)
    simp only [mul_zero,add_zero] at hh
    apply hh.congr
    intro t
    unfold f
    ring
  exact support_realization_of_log_profile hF hpD hpn hqp hfBot hfTop

end FHKL.MarkovV091.Spectral
