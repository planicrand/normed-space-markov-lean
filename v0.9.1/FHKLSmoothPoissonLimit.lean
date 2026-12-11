import FHKLGeneralCornerExact
import FHKLCircleLaplace
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

open Filter Set MeasureTheory FHKL.Completion
open scoped Topology
noncomputable section
set_option maxHeartbeats 1600000
namespace FHKL.MarkovV091

private theorem tail_inverse_le {c h t : ℝ} (ht : 0 < |t|) (hc : |c| ≤ |t|/2) :
    (((t-c)^2+h^2))⁻¹ ≤ 4/t^2 := by
  have hnorm : |t|/2 ≤ |t-c| := by
    have h := abs_sub_abs_le_abs_sub t c
    exact (by linarith only [hc] : |t|/2 ≤ |t|-|c|).trans h
  have hd := pow_le_pow_left₀ (show 0 ≤ |t|/2 by positivity) hnorm 2
  rw [div_pow,sq_abs,sq_abs] at hd
  change _ ≤ _
  rw [show (4:ℝ)/t^2 = (t^2/4)⁻¹ by ring]
  exact inv_anti₀ (div_pos (sq_pos_of_ne_zero (abs_pos.mp ht)) (by norm_num)) (by nlinarith only [hd,sq_nonneg h])

private theorem scale_rpow_div_tendsto_zero {e : ℕ → ℝ} (he : ∀ n, 0 < e n)
    (hlim : Tendsto e atTop (𝓝 0)) {A α : ℝ} (hA : 0 ≤ A) (hα : 0 < α) :
    Tendsto (fun n => (A*e n)^(1+α)/e n) atTop (𝓝 0) := by
  have h := (((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.comp hlim).const_mul
    (A^(1+α)))
  rw [Real.zero_rpow hα.ne',mul_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun n => by
    change A^(1+α)*(e n)^α = (A*e n)^(1+α)/e n
    rw [Real.mul_rpow hA (he n).le,add_comm 1 α,Real.rpow_add_one (he n).ne',
      mul_div_assoc,mul_div_cancel_right₀ _ (he n).ne'])

/-- The remainder contribution to the Poisson first variation. The cutoff
allows the imaginary part to tend to zero faster than the other parameters. -/
theorem poisson_remainder_first_variation {B : ℝ → ℝ} (hB : poissonH1 B)
    (hI : Integrable fun t : ℝ => B t/t^2)
    {δ C α R : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hα : 0 < α) (hR : 1 ≤ R)
    (hrem : ∀ t, |t| ≤ δ → |B t| ≤ C*|t|^(1+α))
    {e c h : ℕ → ℝ} (he : ∀ n, 0 < e n) (h₀ : Tendsto e atTop (𝓝 0))
    (hc : ∀ n, |c n| ≤ R*e n) (hh : ∀ n, 0 < h n) (hhR : ∀ n, h n ≤ R*e n) :
    Tendsto (fun n : ℕ => (∫ t : ℝ, unitKernel (c n) (h n) t*B t)/(e n) -
      h n/(e n*Real.pi)*(∫ t : ℝ, B t/t^2)) atTop (𝓝 0) := by
  let r (n : ℕ) := 2*R*e n
  let S (n : ℕ) : Set ℝ := {t | |t| ≤ r n}
  let U (n : ℕ) (t : ℝ) := unitKernel (c n) (h n) t*B t
  let V (n : ℕ) (t : ℝ) :=
    (S n)ᶜ.indicator (fun t => B t/((t-c n)^2+(h n)^2)) t
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hr : Tendsto r atTop (𝓝 0) := by simpa [r] using h₀.const_mul (2*R)
  have hRe : Tendsto (fun n => R*e n) atTop (𝓝 0) := by
    simpa only [mul_zero] using h₀.const_mul R
  have hcn : Tendsto c atTop (𝓝 0) := by
    have hne : Tendsto (fun n => -(R*e n)) atTop (𝓝 0) := by simpa only [neg_zero] using hRe.neg
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hne hRe
    · exact Eventually.of_forall (fun n => (abs_le.mp (hc n)).1)
    · exact Eventually.of_forall (fun n => (abs_le.mp (hc n)).2)
  have hhn : Tendsto h atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hRe
    · exact Eventually.of_forall (fun n => (hh n).le)
    · exact Eventually.of_forall hhR
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_le continuous_abs.measurable measurable_const
  have hU (n : ℕ) : Integrable (U n) := by
    simpa only [U,unitKernel,mul_assoc] using
      (kernel_integrable_of_H1 hB (c n) (h n) (hh n)).const_mul (1/Real.pi)
  have hV : Tendsto (fun n => ∫ t, V n t) atTop (𝓝 (∫ t, B t/t^2)) := by
    apply tendsto_integral_filter_of_dominated_convergence (bound:=fun t : ℝ => 4*|B t/t^2|)
    · apply Eventually.of_forall
      intro n
      exact ((hB.1.div (by fun_prop : Measurable (fun t : ℝ => (t-c n)^2+(h n)^2))).indicator
        (hSm n).compl).aestronglyMeasurable
    · apply Eventually.of_forall
      intro n
      apply Eventually.of_forall
      intro t
      by_cases ht : t ∈ (S n)ᶜ
      · have ht' : r n < |t| := lt_of_not_ge ht
        have htp : 0 < |t| := (show 0 < r n from mul_pos (mul_pos (by norm_num) hRp) (he n)).trans ht'
        have hc' : |c n| ≤ |t|/2 := (hc n).trans (by dsimp [r] at ht'; linarith only [ht'])
        dsimp only [V]; rw [indicator_of_mem ht,Real.norm_eq_abs,abs_div,
          abs_of_nonneg (by positivity : 0 ≤ (t-c n)^2+(h n)^2),abs_div,
          abs_of_nonneg (sq_nonneg t),div_eq_mul_inv]
        have hb := mul_le_mul_of_nonneg_left (tail_inverse_le (h:=h n) htp hc') (abs_nonneg (B t))
        refine hb.trans_eq ?_
        ring
      · dsimp only [V]; rw [indicator_of_notMem ht,norm_zero]
        positivity
    · exact hI.abs.const_mul _
    · have ht0 : ∀ᵐ t : ℝ, t ≠ 0 := by simpa using (Set.countable_singleton (0:ℝ)).ae_notMem volume
      filter_upwards [ht0] with t ht
      have hv : Tendsto (fun n => B t/((t-c n)^2+(h n)^2)) atTop (𝓝 (B t/t^2)) := by
        have hz := ((tendsto_const_nhds (x:=t)).sub hcn).pow 2
        have hy := hhn.pow 2
        have hd := hz.add hy
        apply Tendsto.div tendsto_const_nhds _ (pow_ne_zero 2 ht)
        simpa only [sub_zero,zero_pow (by decide : (2:ℕ)≠0),add_zero] using hd
      apply hv.congr'
      have hr' := (tendsto_order.mp hr).2 |t| (abs_pos.mpr ht)
      exact hr'.mono (fun n hn => by
        dsimp only [V]; rw [indicator_of_mem (show t ∈ (S n)ᶜ from not_le.mpr hn)])
  have hNear : Tendsto (fun n => (∫ t in S n, U n t)/(e n)) atTop (𝓝 0) := by
    have hlim := (scale_rpow_div_tendsto_zero he h₀ (A:=2*R) (by positivity) hα).const_mul C
    rw [mul_zero] at hlim
    apply squeeze_zero_norm' _ hlim
    have hs := (tendsto_order.mp hr).2 δ hδ
    filter_upwards [hs] with n hn
    have hnr : 0 ≤ r n := (mul_pos (mul_pos (by norm_num : 0 < (2:ℝ)) hRp) (he n)).le
    have hCₙ : 0 ≤ C*(r n)^(1+α) := mul_nonneg hC (Real.rpow_nonneg hnr _)
    have hkI := unitKernel_mass (c:=c n) (hh n)
    have hd : ‖∫ t in S n, U n t‖ ≤ C*(r n)^(1+α) := by
      have hbound : ∀ᵐ t ∂volume.restrict (S n), ‖U n t‖ ≤
          (C*(r n)^(1+α))*unitKernel (c n) (h n) t := by
        filter_upwards [ae_restrict_mem (μ:=volume) (hSm n)] with t ht
        have ht' : |t| ≤ r n := ht
        dsimp only [U]; rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (unitKernel_nonneg (hh n) t),mul_comm]
        refine mul_le_mul_of_nonneg_right ((hrem t (ht'.trans hn.le)).trans ?_)
          (unitKernel_nonneg (hh n) t)
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) ht' (by linarith)) hC
      refine (norm_integral_le_of_norm_le (hkI.1.integrableOn.const_mul _) hbound).trans ?_
      rw [integral_const_mul]
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (unitKernel_set_mass (c:=c n) (hh n) (S n)) hCₙ
    rw [norm_div,Real.norm_eq_abs (e n),abs_of_pos (he n)]
    exact (div_le_div_of_nonneg_right hd (he n).le).trans_eq (by dsimp [r]; ring)
  have hFar (n : ℕ) :
      (∫ t in (S n)ᶜ, U n t)/(e n) = h n/(e n*Real.pi)*(∫ t, V n t) := by
    unfold V
    rw [integral_indicator (hSm n).compl]
    have heq (t : ℝ) : U n t =
        (h n/Real.pi)*(B t/((t-c n)^2+(h n)^2)) := by unfold U unitKernel kernel; ring
    simp_rw [heq,integral_const_mul]
    ring
  have hDiff : Tendsto (fun n => (∫ t, V n t)-(∫ t : ℝ, B t/t^2)) atTop (𝓝 0) := by
    let J : ℝ := ∫ t : ℝ, B t/t^2
    have hh := (show Tendsto _ atTop (𝓝 J) from hV).sub_const J
    rw [sub_self] at hh
    exact hh
  have hProd : Tendsto (fun n : ℕ => h n/(e n*Real.pi)*((∫ t, V n t)-(∫ t : ℝ, B t/t^2)))
      atTop (𝓝 0) := by
    have hh' := hDiff.abs.const_mul (R/Real.pi)
    rw [abs_zero,mul_zero] at hh'
    apply squeeze_zero_norm' _ hh'
    apply Eventually.of_forall
    intro n
    have hden : 0 < e n*Real.pi := mul_pos (he n) Real.pi_pos
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (div_pos (hh n) hden)]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (div_le_iff₀ hden).mpr
    convert hhR n using 1
    field_simp [Real.pi_ne_zero]
  apply (by simpa only [add_zero] using hNear.add hProd :
    Tendsto (fun n => (∫ t in S n, U n t)/e n+
      h n/(e n*Real.pi)*((∫ t, V n t)-(∫ t : ℝ, B t/t^2))) atTop (𝓝 0)).congr'
  apply Eventually.of_forall
  intro n
  change _ = (∫ t, U n t)/e n-_
  rw [← integral_add_compl (hSm n) (hU n),add_div,hFar]
  ring

end FHKL.MarkovV091
