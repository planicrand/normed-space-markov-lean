import FHKLCurvatureCrossingExact

open Module Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

theorem ae_eq_rightContinuous_eq {p q : ℝ → ℝ}
    (hp : ∀ x, ContinuousWithinAt p (Ici x) x)
    (hq : ∀ x, ContinuousWithinAt q (Ici x) x)
    (hae : p =ᵐ[volume] q) (x : ℝ) : p x = q x := by
  by_contra hne
  have hc := ((hp x).sub (hq x)).tendsto
  have hh := hc.eventually (eventually_ne_nhds (sub_ne_zero.mpr hne))
  have hev : ∀ᶠ y in 𝓝[Ici x] x, p y ≠ q y := hh.mono (fun _ h => sub_ne_zero.mp h)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hev
  have hsub : Ioo x (x+δ) ⊆ {y : ℝ | ¬ p y = q y} := by
    intro y hy
    have hb : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hy.1)]
      linarith [hy.2]
    exact hball hb hy.1.le
  have hpos : 0 < volume (Ioo x (x+δ)) := by
    rw [Real.volume_Ioo,add_sub_cancel_left]
    exact ENNReal.ofReal_pos.mpr hδ
  change ∀ᵐ y ∂volume, p y = q y at hae
  rw [ae_iff] at hae
  exact (not_lt_of_ge (hae ▸ measure_mono hsub)) hpos

theorem hasDerivAt_of_profileSlope_continuousAt {f : ℝ → ℝ}
    (hf : ConvexOn ℝ univ f) {x : ℝ} (hc : ContinuousAt (profileSlope f) x) :
    HasDerivAt f (profileSlope f x) x := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := Metric.tendsto_nhds.mp hc.tendsto ε hε
  filter_upwards [mem_nhdsWithin_of_mem_nhds he, self_mem_nhdsWithin] with y hy hne
  have hne' : y ≠ x := hne
  rw [Real.dist_eq,abs_lt] at hy ⊢
  rcases hne'.lt_or_gt with h | h
  · rw [slope_comm]
    have hS := profileSlope_secant hf h
    exact ⟨by linarith [hS.1,hy.1],by linarith [hS.2]⟩
  · have hS := profileSlope_secant hf h
    exact ⟨by linarith [hS.1],by linarith [hS.2,hy.2]⟩

theorem profile_eq_log_diamond_of_ae_slope
    {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f) (hc : Continuous f)
    (hbot : Tendsto f atBot (𝓝 0)) (htop : Tendsto (fun u => f u-u) atTop (𝓝 0))
    {b : ℝ} (hae : profileSlope f =ᵐ[volume] fun t => logistic (t-b)) :
    ∀ t, f t = Real.log (1+Real.exp t) := by
  let g := fun t : ℝ => Real.log (1+Real.exp (t-b))
  have hs : profileSlope f = fun t => logistic (t-b) := funext
    (ae_eq_rightContinuous_eq (profileSlope_rightContinuous hf hc)
      (fun t => (logistic_continuous.comp (continuous_id.sub continuous_const)).continuousAt.continuousWithinAt) hae)
  have hd (t : ℝ) : HasDerivAt f (logistic (t-b)) t := by
    have h : ContinuousAt (fun v : ℝ => logistic (v-b)) t :=
      (logistic_continuous.comp (continuous_id.sub continuous_const)).continuousAt
    have hD := hasDerivAt_of_profileSlope_continuousAt hf (hs.symm ▸ h)
    simpa only [hs] using hD
  have hg (t : ℝ) : HasDerivAt g (logistic (t-b)) t := log_diamond_hasDerivAt b t
  obtain ⟨C,hC⟩ := isOpen_univ.exists_eq_add_of_fderiv_eq isPreconnected_univ
    (show Differentiable ℝ f from fun t => (hd t).differentiableAt).differentiableOn
    (show Differentiable ℝ g from fun t => (hg t).differentiableAt).differentiableOn
    (fun t _ => (hd t).hasFDerivAt.fderiv.trans (hg t).hasFDerivAt.fderiv.symm)
  have ht : Tendsto (fun t : ℝ => t-b) atBot atBot := by
    simpa only [sub_eq_add_neg] using (tendsto_atBot_add_const_right _ (-b)
      (tendsto_id : Tendsto id atBot (atBot : Filter ℝ)))
  have ht' : Tendsto (fun t : ℝ => b-t) atTop atBot := by
    simpa only [sub_eq_add_neg] using tendsto_atBot_add_const_left _ b tendsto_neg_atTop_atBot
  have hlim (A : ℝ → ℝ) {l : Filter ℝ} (hA : Tendsto A l atBot) :
      Tendsto (fun t => Real.log (1+Real.exp (A t))) l (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).add (Real.tendsto_exp_atBot.comp hA)
    rw [add_zero] at h
    simpa only [Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp h
  have hC₀ : C = 0 := by
    have h := (hlim _ ht).add_const C
    rw [zero_add] at h
    exact tendsto_nhds_unique (h.congr (fun t => (hC (mem_univ t)).symm)) hbot
  have heq (t : ℝ) : f t = g t := by simpa only [hC₀,add_zero] using hC (mem_univ t)
  have hb : -b = 0 := by
    have hh := (hlim _ ht').sub_const b
    rw [zero_sub] at hh
    apply tendsto_nhds_unique ?_ htop
    apply hh.congr
    intro t
    rw [heq]
    change Real.log (1+Real.exp (b-t))-b = Real.log (1+Real.exp (t-b))-t
    have he : (1+Real.exp (b-t)) = (1+Real.exp (t-b))/Real.exp (t-b) := by
      rw [show b-t = -(t-b) by ring,Real.exp_neg]
      field_simp [Real.exp_ne_zero]
      ring
    rw [he,Real.log_div (by positivity) (Real.exp_ne_zero _),Real.log_exp]
    ring
  have hb' : b = 0 := neg_eq_zero.mp hb
  intro t
  simpa only [g,hb',sub_zero] using heq t

end FHKL.MarkovV091.Spectral
