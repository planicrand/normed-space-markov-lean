import FHKLAnalytic

open Polynomial Finset Filter MeasureTheory
open scoped Topology BigOperators
noncomputable section
namespace FHKL.Completion

private theorem cotrem_hasDeriv {x : ℝ} (hx : 0 < x) (hπ : x < Real.pi) :
    HasDerivAt cotRemainder ((x^2)⁻¹ - (Real.sin x ^ 2)⁻¹) x := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hx hπ
  have h := ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hs.ne').sub
    ((hasDerivAt_id x).inv hx.ne')
  convert h using 1
  simp only [id_eq]
  rw [show -Real.sin x * Real.sin x - Real.cos x * Real.cos x = -1 by
    nlinarith only [Real.sin_sq_add_cos_sq x]]
  field_simp [hx.ne',hs.ne']
  ring

private theorem cotrem_upper {x : ℝ} (hx : 0 < x) (hxπ : x ≤ Real.pi/2) :
    cotRemainder x ≤ 0 := by
  rcases eq_or_lt_of_le hxπ with h | h
  · rw [h]
    unfold cotRemainder
    rw [Real.cos_pi_div_two, zero_div, zero_sub]
    exact neg_nonpos.mpr (by positivity)
  have hc : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h⟩
  have hs := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos] : x < Real.pi)
  have ht := Real.le_tan hx.le h
  rw [Real.tan_eq_sin_div_cos] at ht
  unfold cotRemainder
  rw [sub_nonpos, ← one_div]
  apply (div_le_div_iff₀ hs hx).2
  simpa only [one_mul, mul_comm] using (le_div_iff₀ hc).1 ht

private theorem cotrem_antitone : AntitoneOn cotRemainder (Set.Icc 0 (Real.pi/2)) := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hd (x : ℝ) (hx : x ∈ Set.Ioc 0 (Real.pi/2)) :=
    cotrem_hasDeriv hx.1 (by linarith [hx.2] : x < Real.pi)
  have hA : AntitoneOn cotRemainder (Set.Ioc 0 (Real.pi/2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have h := interior_subset hx
    rw [(hd x h).deriv, sub_nonpos]
    have hs := Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2] : x < Real.pi)
    exact inv_anti₀ (sq_pos_of_pos hs) (pow_le_pow_left₀ hs.le (Real.sin_le h.1.le) 2)
  intro x hx y hy hxy
  by_cases h0 : x = 0
  · subst x
    rcases eq_or_lt_of_le hy.1 with hy0 | hy0
    · simp [← hy0]
    · simpa [cotRemainder] using cotrem_upper hy0 hy.2
  · exact hA ⟨lt_of_le_of_ne hx.1 (Ne.symm h0),hx.2⟩
      ⟨lt_of_lt_of_le (lt_of_le_of_ne hx.1 (Ne.symm h0)) hxy,hy.2⟩ hxy

private theorem cotrem_bounds {x : ℝ} (hx : x ∈ Set.Icc 0 (Real.pi/2)) :
    -(2 / Real.pi) ≤ cotRemainder x ∧ cotRemainder x ≤ 0 := by
  have hπ : 0 ≤ Real.pi / 2 := by positivity
  have hleft := cotrem_antitone hx ⟨hπ,le_rfl⟩ hx.2
  have hright := cotrem_antitone ⟨le_rfl,hπ⟩ hx hx.1
  constructor
  · simpa [cotRemainder, Real.cos_pi_div_two, inv_div] using hleft
  · simpa [cotRemainder] using hright

private theorem cotrem_integral :
    (∫ x in (0:ℝ)..Real.pi/2, cotRemainder x) = Real.log (2 / Real.pi) := by
  have hb : 0 < Real.pi / 2 := by positivity
  have hi : IntervalIntegrable cotRemainder volume 0 (Real.pi/2) := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hb.le]
    exact cotrem_antitone
  let F := fun x : ℝ => Real.log (Real.sin x / x)
  have hD (x : ℝ) (hx : x ∈ Set.Ioo 0 (Real.pi/2)) : HasDerivAt F (cotRemainder x) x := by
    have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2] : x < Real.pi)
    have h := ((Real.hasDerivAt_sin x).div (hasDerivAt_id x) hx.1.ne').log
      (div_pos hs hx.1).ne'
    convert h using 1
    unfold cotRemainder
    simp only [id_eq, Pi.div_apply]
    field_simp [hs.ne',hx.1.ne']
  have h0 : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hsin : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    have ht : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      simpa [smul_eq_mul, div_eq_mul_inv, mul_comm] using hsin.tendsto_slope_zero_right
    simpa [F] using (Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp ht
  have h1 : Tendsto F (𝓝[<] (Real.pi/2)) (𝓝 (Real.log (2/Real.pi))) := by
    have hf : ContinuousAt F (Real.pi/2) := by
      apply ContinuousAt.log
      · exact Real.continuous_sin.continuousAt.div continuousAt_id hb.ne'
      · rw [Real.sin_pi_div_two]
        exact (div_pos zero_lt_one hb).ne'
    have hv : F (Real.pi/2) = Real.log (2/Real.pi) := by
      simp [F, Real.sin_pi_div_two, div_div_eq_mul_div]
    rw [← hv]
    exact hf.tendsto.mono_left nhdsWithin_le_nhds
  simpa only [sub_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hb hD hi h0 h1

theorem cot_riemann_proved : CotRiemannEstimate := by
  refine ⟨3 / Real.pi, by positivity, ?_⟩
  intro d hd
  let a := mesh d
  let g := fun x : ℝ => cotRemainder (a*x)
  have ha : 0 < a := mesh_pos d
  have hcut : a * d + a/2 = Real.pi/2 := by
    dsimp [a,mesh]
    field_simp [show (2*(d:ℝ)+1) ≠ 0 by positivity]
  have had : a * (d : ℝ) ≤ Real.pi/2 := by linarith
  have hA : AntitoneOn g (Set.Icc (0:ℝ) (d:ℝ)) := by
    intro x hx y hy hxy
    apply cotrem_antitone
    · exact ⟨mul_nonneg ha.le hx.1, (mul_le_mul_of_nonneg_left hx.2 ha.le).trans had⟩
    · exact ⟨mul_nonneg ha.le hy.1, (mul_le_mul_of_nonneg_left hy.2 ha.le).trans had⟩
    · exact mul_le_mul_of_nonneg_left hxy ha.le
  have hl := AntitoneOn.sum_le_integral (x₀ := 0) (a := d) (by simpa using hA)
  have hu := AntitoneOn.integral_le_sum (x₀ := 0) (a := d) (by simpa using hA)
  simp only [zero_add] at hl hu
  have hconv : a * (∫ x in (0:ℝ)..(d:ℝ), g x) =
      ∫ x in (0:ℝ)..a*d, cotRemainder x := by
    simp [g, intervalIntegral.mul_integral_comp_mul_left]
  have hs : (∑ i ∈ range d, g ((i+1:ℕ):ℝ)) = ∑ j ∈ Icc 1 d, g (j:ℝ) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun i : ℕ => g (i:ℝ)) 0 d (c := 1)]
    simp only [zero_add, Finset.Ico_add_one_right_eq_Icc]
  have hshift : (∑ i ∈ range d, g (i:ℝ)) =
      (∑ i ∈ range d, g ((i+1:ℕ):ℝ)) - g (d:ℝ) := by
    have h := Finset.sum_range_succ (fun i : ℕ => g (i:ℝ)) d
    rw [Finset.sum_range_succ'] at h
    have hg : g 0 = 0 := by simp [g, cotRemainder]
    simpa [hg] using (eq_sub_iff_add_eq.mpr h.symm)
  have h1 := mul_le_mul_of_nonneg_left hl ha.le
  have h2 := mul_le_mul_of_nonneg_left hu ha.le
  rw [hconv,hs] at h1
  rw [hshift,hconv,hs,mul_sub] at h2
  have hgd := (cotrem_bounds (x := a*d) ⟨by positivity,had⟩).1
  have h3 := (mul_le_mul_of_nonneg_left hgd ha.le)
  change a * -(2 / Real.pi) ≤ a * g d at h3
  have integrable (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ Real.pi/2) :
      IntervalIntegrable cotRemainder volume x y := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hxy]
    exact cotrem_antitone.mono (Set.Icc_subset_Icc hx hy)
  have htail1 : -(2/Real.pi) * (a/2) ≤ ∫ x in a*d..Real.pi/2, cotRemainder x := by
    have h := intervalIntegral.integral_mono_on had (by simp)
      (integrable _ _ (by positivity) had le_rfl)
      (fun x hx => (cotrem_bounds ⟨(by positivity : 0 ≤ a*(d:ℝ)).trans hx.1,hx.2⟩).1)
    have he : Real.pi/2 - a*d = a/2 := by linarith
    calc
      _ = (Real.pi/2 - a*d) • (-(2/Real.pi)) := by rw [he]; simp only [smul_eq_mul]; ring
      _ ≤ _ := by simpa only [intervalIntegral.integral_const] using h
  have htail2 : (∫ x in a*d..Real.pi/2, cotRemainder x) ≤ 0 := by
    have h := intervalIntegral.integral_mono_on (g := fun _ => (0:ℝ)) had
      (integrable _ _ (by positivity) had le_rfl) (by simp)
      (fun x hx => (cotrem_bounds ⟨(by positivity : 0 ≤ a*(d:ℝ)).trans hx.1,hx.2⟩).2)
    simpa using h
  have hsum := intervalIntegral.integral_add_adjacent_intervals
    (integrable 0 (a*d) le_rfl (by positivity) had)
    (integrable (a*d) (Real.pi/2) (by positivity) had le_rfl)
  rw [cotrem_integral] at hsum
  unfold cotRemainderSum
  change |a * (∑ j ∈ Icc 1 d, g (j:ℝ)) - Real.log (2/Real.pi)| ≤ 3 / Real.pi * a
  rw [abs_le]
  have hcoef : 3 / Real.pi * a = a * (2 / Real.pi) + a / Real.pi := by ring
  have hcoef' : -(2 / Real.pi) * (a / 2) = -(a / Real.pi) := by ring
  rw [hcoef, hcoef'] at *
  rw [mul_neg] at h3
  constructor <;> linarith only [h1,h2,h3,htail1,htail2,hsum,
    show 0 ≤ a * (2 / Real.pi) by positivity, show 0 ≤ a / Real.pi by positivity]

end FHKL.Completion
