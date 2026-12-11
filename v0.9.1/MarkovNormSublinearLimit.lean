import MarkovNormSublinearUpper
import MarkovNormSublinearLower
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.Finite

open Filter
open scoped Topology

noncomputable section

namespace FHKL.MarkovV09
open FHKL.NormMarkov FHKL.NormGeometry

/-- The normalization in the full sublinear theorem. -/
def normalizedSublinearMarkov (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (d k : ℕ) : ℝ :=
  (markovConstant X d k) ^ ((k : ℝ)⁻¹) /
    ((d : ℝ) * Real.log ((d : ℝ) / (k : ℝ)))

private theorem fixed_sublinear_scale_ratio {k : ℕ} (hk : 0 < k) :
    Tendsto (fun d : ℕ => FHKL.NormMarkov.scale d /
      ((d : ℝ) * Real.log ((d : ℝ) / (k : ℝ)))) atTop (𝓝 1) := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hlogd : Tendsto (fun d : ℕ => Real.log (d : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiff : Tendsto (fun d : ℕ => 1 - Real.log (k : ℝ) / Real.log (d : ℝ)) atTop (𝓝 1) := by
    have h : Tendsto (fun d : ℕ => Real.log (k : ℝ) / Real.log (d : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using
        (tendsto_inv_atTop_zero.comp hlogd).const_mul (Real.log (k : ℝ))
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h
  have hi : Tendsto (fun d : ℕ => (1 - Real.log (k : ℝ) / Real.log (d : ℝ))⁻¹) atTop (𝓝 1) :=
    by simpa using hdiff.inv₀ one_ne_zero
  refine hi.congr' ?_
  filter_upwards [eventually_gt_atTop k, eventually_gt_atTop (1 : ℕ)] with d hd h1
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hk.trans hd
  have hl : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast h1)
  have hl' : 0 < Real.log ((d : ℝ) / (k : ℝ)) :=
    Real.log_pos ((one_lt_div hkR).mpr (by exact_mod_cast hd))
  rw [FHKL.NormMarkov.scale, Real.log_div hdR.ne' hkR.ne']
  rw [Real.log_div hdR.ne' hkR.ne'] at hl'
  have hs : 1 - Real.log (k : ℝ) / Real.log (d : ℝ) ≠ 0 := by
    have hh := (div_lt_one hl).mpr (by linarith)
    exact sub_ne_zero.mpr (ne_of_gt hh)
  field_simp [hdR.ne',hl.ne',hl'.ne',hs]

theorem normalizedSublinearMarkov_fixed (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ} (hk : 0 < k) :
    Tendsto (fun d : ℕ => normalizedSublinearMarkov X d k) atTop
      (𝓝 (2 * initialSlope X / Real.pi)) := by
  let c := 2 * initialSlope X / Real.pi
  have hc : 0 ≤ c := by dsimp [c]; have := initialSlope_nonneg X; positivity
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hroot :=
    ((Real.continuous_rpow_const (inv_nonneg.mpr hkr.le)).tendsto (c ^ k)).comp
      (markov_asymptotic X k hk)
  have hcp : (c ^ k) ^ ((k : ℝ)⁻¹) = c := by
    rw [← Real.rpow_natCast_mul hc, mul_inv_cancel₀ hkr.ne', Real.rpow_one]
  change Tendsto
    (fun d : ℕ => (markovConstant X d k / (FHKL.NormMarkov.scale d)^k) ^ ((k : ℝ)⁻¹))
    atTop (𝓝 ((c^k)^((k : ℝ)⁻¹))) at hroot
  rw [hcp] at hroot
  have hm := hroot.mul (fixed_sublinear_scale_ratio hk)
  rw [mul_one] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
  have hs : 0 < FHKL.NormMarkov.scale d := FHKL.NormMarkov.scale_pos hd
  have hμ : 0 ≤ markovConstant X d k :=
    le_csSup (bounded_derivativeValues X d k) (Set.mem_insert _ _)
  rw [Real.div_rpow hμ (pow_nonneg hs.le _) _, ← Real.rpow_natCast_mul hs.le,
    mul_inv_cancel₀ hkr.ne',Real.rpow_one,normalizedSublinearMarkov]
  field_simp [hs.ne']

theorem eventually_normed_sublinear_upper_all (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ → ℕ} (hk : ∀ᶠ d in atTop, 0 < k d)
    (hsub : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d in atTop, normalizedSublinearMarkov X d (k d) ≤ 2 * initialSlope X / Real.pi + ε := by
  obtain ⟨K,hK⟩ := eventually_normed_sublinear_upper_large_orders X hk hsub hε
  have hfin : ∀ᶠ d in atTop, ∀ j : Fin K, 0 < j.val →
      normalizedSublinearMarkov X d j.val ≤ 2 * initialSlope X / Real.pi + ε := by
    apply Filter.eventually_all.mpr
    intro j
    by_cases hj : 0 < j.val
    · have hf := (tendsto_order.mp (normalizedSublinearMarkov_fixed X hj)).2
        (2 * initialSlope X / Real.pi + ε) (by linarith)
      exact hf.mono (fun _ hd _ => hd.le)
    · exact Eventually.of_forall (fun _ h => (hj h).elim)
  filter_upwards [hk,hK,hfin] with d hkd hlarge hsmall
  by_cases hl : K ≤ k d
  · exact hlarge hl
  · exact hsmall ⟨k d,lt_of_not_ge hl⟩ hkd

/-- The full sharp sublinear asymptotic for the actual optimal directional
Markov constants, for every eventually positive k=o(d) on any real normed space. -/
theorem normed_markov_sublinear_tendsto (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ → ℕ} (hk : ∀ᶠ d in atTop, 0 < k d)
    (hsub : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => normalizedSublinearMarkov X d (k d)) atTop
      (𝓝 (2 * initialSlope X / Real.pi)) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    let ε := (2 * initialSlope X / Real.pi - a) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [eventually_normed_sublinear_lower X hk hsub hε] with d hd
    exact (show a < 2 * initialSlope X / Real.pi - ε by dsimp [ε]; linarith).trans_le hd
  · intro a ha
    let ε := (a - 2 * initialSlope X / Real.pi) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    filter_upwards [eventually_normed_sublinear_upper_all X hk hsub hε] with d hd
    exact hd.trans_lt (show 2 * initialSlope X / Real.pi + ε < a by dsimp [ε]; linarith)

end FHKL.MarkovV09

#print axioms FHKL.MarkovV09.normalizedSublinearMarkov_fixed
#print axioms FHKL.MarkovV09.eventually_normed_sublinear_upper_all
#print axioms FHKL.MarkovV09.normed_markov_sublinear_tendsto

