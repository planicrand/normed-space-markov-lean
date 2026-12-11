import FHKLSmoothPoissonFirstVariation
import FHKLSmoothEntire
import FHKLDiniCorner

open Filter Set MeasureTheory Polynomial FHKL FHKL.Completion
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000
namespace FHKL.MarkovV091

private theorem smooth_corner_dini {Q : ℝ → ℝ} {x a δ C α : ℝ}
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hC : 0 ≤ C) (hα : 0 < α)
    (hrem : ∀ t, |t| ≤ δ → |centeredWeight Q x t-a*t| ≤ C*|t|^(1+α)) :
    CornerH2 Q x δ a a (fun t => C*t^α) ∧ CornerDini (fun t => C*t^α) δ := by
  constructor
  · refine ⟨hδ,hδ₁,?_,?_,?_⟩
    · intro u hu v _ huv
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (show 0 < u from hu.1).le huv hα.le) hC
    · have hc : ContinuousAt (fun t : ℝ => C*t^α) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const 0 α (Or.inr hα.le))
      simpa only [Real.zero_rpow hα.ne',mul_zero] using
        hc.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    · intro t ht
      have hl : cornerLinear a a t = a*t := by
        unfold cornerLinear
        rcases le_total 0 t with h|h
        · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),mul_zero,sub_zero]
        · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),mul_zero,mul_neg,sub_neg_eq_add,zero_add]
      have he : |t| * |t|^α = |t|^(1+α) := by
        rw [add_comm 1 α]
        by_cases ht₀ : t=0
        · subst t; simp [Real.zero_rpow hα.ne', Real.zero_rpow (show α+1 ≠ 0 by linarith)]
        · rw [Real.rpow_add_one (abs_ne_zero.mpr ht₀),mul_comm]
      change |centeredWeight Q x t-cornerLinear a a t| ≤ |t| * (C*|t|^α)
      rw [hl,mul_left_comm |t| C,he]
      exact hrem t ht
  · unfold CornerDini
    have hi : IntegrableOn (fun t : ℝ => C*t^(α-1)) (Ioc 0 δ) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ.le).1
        (intervalIntegral.intervalIntegrable_rpow' (show -1 < α-1 by linarith))).const_mul C
    apply hi.congr_fun
    · intro t ht
      have ht₀ : 0 < t := ht.1
      change C*t^(α-1) = C*t^α/t
      rw [Real.rpow_sub ht₀,Real.rpow_one,mul_div_assoc]
    · exact measurableSet_Ioc

private theorem smooth_cluster_bound {Q : ℝ → ℝ} (hQ : poissonH1 Q)
    {x a δ C α : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hα : 0 < α)
    (hrem : ∀ t, |t| ≤ δ → |centeredWeight Q x t-a*t| ≤ C*|t|^(1+α))
    {d : ℕ → ℕ} (hd : Tendsto d atTop atTop) (hdp : ∀ n, 0 < d n)
    {p : ℕ → ℝ[X]} (hp : ∀ n, unitAdmissible Q x (d n) (p n))
    {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hL : TendstoLocallyUniformlyOn (fun n => diniScaled x (d n) (p n)) F atTop univ) :
    ∀ w, ‖F w‖ ≤ Real.exp (a*w.re+smoothBeta Q x a δ*|w.im|) := by
  let β := smoothBeta Q x a δ
  let e (n : ℕ) : ℝ := (d n:ℝ)⁻¹
  have he (n : ℕ) : 0 < e n := inv_pos.mpr (by exact_mod_cast hdp n)
  have h₀ : Tendsto e atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hd)
  have ht (w : ℂ) (hw : 0 < w.im) :
      Tendsto (fun n => Real.exp ((generalPoisson Q (x+e n*w.re) (e n*w.im)-Q x)/e n)) atTop
        (𝓝 (Real.exp (a*w.re+β*w.im))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (smooth_poisson_first_variation hQ hδ hC hα hw hrem he h₀)
  have hu (w : ℂ) (hw : 0 < w.im) n :
      ‖diniScaled x (d n) (p n) w‖ ≤ Real.exp ((generalPoisson Q (x+e n*w.re) (e n*w.im)-Q x)/e n) := by
    let v : ℂ := (x:ℂ)+(e n:ℂ)*w
    have hr : v.re = x+e n*w.re := by simp [v,Complex.mul_re]
    have hi : v.im = e n*w.im := by simp [v,Complex.mul_im]
    have hvi : 0 < v.im := hi ▸ mul_pos (he n) hw
    have h := weighted_poisson_unit hQ (hp n) v hvi
    change ‖diniScaled x (d n) (p n) w‖ ≤ _ at h
    rw [hr,hi] at h
    rw [div_eq_mul_inv,show (e n)⁻¹ = (d n:ℝ) by simp [e],mul_comm]
    exact h 
  have hu' (w : ℂ) (hw : 0 < w.im) :
      ‖F w‖ ≤ Real.exp (a*w.re+β*|w.im|) := by
    rw [abs_of_pos hw]
    exact le_of_tendsto_of_tendsto' ((hL.tendsto_at (mem_univ w)).norm) (ht w hw) (hu w hw)
  intro w
  rcases lt_trichotomy w.im 0 with hn|hz|hp'
  · let z := conj w
    have hz : 0 < z.im := by simpa [z] using hn
    have heq (n : ℕ) : diniScaled x (d n) (p n) z = conj (diniScaled x (d n) (p n) w) := by
      unfold diniScaled z
      rw [← complexify_eval_conj]
      simp
    have hh := le_of_tendsto_of_tendsto' ((hL.tendsto_at (mem_univ w)).norm) (ht z hz) (fun n => by
      simpa only [heq,Complex.norm_conj] using hu z hz n)
    simpa only [z,Complex.conj_re,Complex.conj_im,abs_of_neg hn] using hh
  · let b (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
    let z (n : ℕ) : ℂ := w+(b n:ℂ)*Complex.I
    have hb : Tendsto b atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hbt (n : ℕ) : 0 < b n := inv_pos.mpr (by positivity)
    have hz' (n : ℕ) : 0 < (z n).im := by simpa [z,hz,Complex.mul_im] using hbt n
    have hZ : Tendsto z atTop (𝓝 w) := by
      have hc := Complex.continuous_ofReal.continuousAt.tendsto.comp hb
      simpa only [Complex.ofReal_zero,zero_mul,add_zero] using (hc.mul_const Complex.I).const_add w
    have hcont : Continuous (fun z : ℂ => Real.exp (a*z.re+β*|z.im|)) := by fun_prop
    exact le_of_tendsto_of_tendsto'
      ((hF.continuous.norm.continuousAt (x:=w)).tendsto.comp hZ)
      ((hcont.continuousAt (x:=w)).tendsto.comp hZ) (fun n => hu' (z n) (hz' n))
  · exact hu' w hp'

private theorem smooth_eventual_jet {Q : ℝ → ℝ} (hQ : poissonH1 Q)
    {x a δ C α : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hC : 0 ≤ C) (hα : 0 < α)
    (hrem : ∀ t, |t| ≤ δ → |centeredWeight Q x t-a*t| ≤ C*|t|^(1+α))
    (k : ℕ) {L η : ℝ} (hη : L < η)
    (hlimit : ∀ F : ℂ → ℂ, Differentiable ℂ F →
      (∀ w, ‖F w‖ ≤ Real.exp (a*w.re+smoothBeta Q x a δ*|w.im|)) →
        ‖iteratedDeriv k F 0‖ ≤ L) :
    ∀ᶠ d : ℕ in atTop, ∀ p : ℝ[X], unitAdmissible Q x d p →
      ‖iteratedDeriv k (diniScaled x d p) 0‖ ≤ η := by
  by_contra hbad
  have hSeq : ∀ n : ℕ, ∃ d ≥ n+1, ∃ p : ℝ[X], unitAdmissible Q x d p ∧
      η < ‖iteratedDeriv k (diniScaled x d p) 0‖ := by
    intro n
    by_contra! h
    exact hbad (eventually_atTop.mpr ⟨n+1, fun d hd p hp => h d hd p hp⟩)
  choose d hd p hg using hSeq
  let f (n : ℕ) := diniScaled x (d n) (p n)
  have hf (n : ℕ) : Differentiable ℂ (f n) := diniScaled_diff _ _ _
  have hdT : Tendsto d atTop atTop := tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (hd n)) tendsto_id
  obtain ⟨hcorner,hdini⟩ := smooth_corner_dini hδ hδ₁ hC hα hrem
  have hBound (R : ℝ) (hR : 0 < R) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      ∀ w : ℂ, ‖w‖ ≤ R → ‖f n w‖ ≤ B := by
    obtain ⟨B,_,hB⟩ := dini_corner_envelope hQ hcorner hdini hR
    refine ⟨Real.exp B,Real.exp_nonneg _,?_⟩
    filter_upwards [hdT.eventually hB] with n hn
    intro w hw
    simpa only [sub_self,zero_div,zero_mul,zero_add] using hn _ (hg n).1 w hw
  obtain ⟨φ,F,hφ,hF,hL⟩ := normal_family_disk_eventually_bounded f hf hBound
  have hcluster := smooth_cluster_bound hQ hδ hC hα hrem (hdT.comp hφ.tendsto_atTop)
    (fun n => zero_lt_one.trans_le ((Nat.le_add_left 1 (φ n)).trans (hd (φ n))))
    (fun n => (hg (φ n)).1) hF hL
  have hDer := (Weighted.locally_uniform_iteratedDeriv hL (fun n => (hf (φ n)).contDiff) k).tendsto_at
    (mem_univ (0:ℂ))
  obtain ⟨n,hn⟩ := (hDer.norm.eventually (Iio_mem_nhds ((hlimit F hF hcluster).trans_lt hη))).exists
  exact (hg (φ n)).2.not_gt hn

/-- Negative type gives vanishing at every order. Nonnegative type gives the
sharp first order bound and its iterated upper bound. -/
theorem paper_smooth_jet_asymptotics {Q : ℝ → ℝ} (hQ : poissonH1 Q)
    {x a δ C α : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hC : 0 ≤ C) (hα : 0 < α)
    (hrem : ∀ t, |t| ≤ δ → |centeredWeight Q x t-a*t| ≤ C*|t|^(1+α))
    (k : ℕ) :
    let β := smoothBeta Q x a δ
    let J (d : ℕ) := Weighted.jet Q x d k/(Real.exp ((d:ℝ)*Q x)*(d:ℝ)^k)
    (β < 0 → Tendsto J atTop (𝓝 0)) ∧
    (0 ≤ β → ∀ η > (Real.sqrt (a^2+β^2))^k, ∀ᶠ d in atTop, J d ≤ η) := by
  let β := smoothBeta Q x a δ
  let J (d : ℕ) := Weighted.jet Q x d k/(Real.exp ((d:ℝ)*Q x)*(d:ℝ)^k)
  change (β < 0 → Tendsto J atTop (𝓝 0)) ∧
    (0 ≤ β → ∀ η > (Real.sqrt (a^2+β^2))^k, ∀ᶠ d in atTop, J d ≤ η)
  constructor
  · intro hβ
    have hJ (d : ℕ) : 0 ≤ Weighted.jet Q x d k := by
      apply le_csSup (Weighted.jet_bddAbove Q x d k)
      refine ⟨0,⟨by simp,?_⟩,?_⟩
      · intro t; simpa only [Polynomial.eval_zero,abs_zero] using Real.exp_nonneg ((d:ℝ)*Q t)
      · simp only [polyDeriv_zero_poly,Polynomial.eval_zero,abs_zero]
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro v hv
      exact Eventually.of_forall (fun d => hv.trans_le (div_nonneg (hJ d) (by positivity)))
    · intro v hv
      have hlim (F : ℂ → ℂ) (hF : Differentiable ℂ F)
          (hE : ∀ w, ‖F w‖ ≤ Real.exp (a*w.re+β*|w.im|)) :
          ‖iteratedDeriv k F 0‖ ≤ 0 := by
        rw [tilted_entire_eq_zero hF hβ hE]
        have hz (j : ℕ) : iteratedDeriv j (0 : ℂ → ℂ) = 0 := by
          induction j with
          | zero => rw [iteratedDeriv_zero]
          | succ j ih => rw [iteratedDeriv_succ,ih]; ext z; simp
        rw [hz]
        simp
      filter_upwards [smooth_eventual_jet hQ hδ hδ₁ hC hα hrem k (show 0 < v/2 by positivity) hlim,
        eventually_gt_atTop (0:ℕ)] with d hd hd'
      exact (dini_corner_jet_transfer x hd' hd).trans_lt (by linarith)
  · intro hβ η hη
    have hlim (F : ℂ → ℂ) (hF : Differentiable ℂ F)
        (hE : ∀ w, ‖F w‖ ≤ Real.exp (a*w.re+β*|w.im|)) :
        ‖iteratedDeriv k F 0‖ ≤ (Real.sqrt (a^2+β^2))^k := by
      simpa using tilted_iterated_derivative_bound hF hβ hE k 0
    filter_upwards [smooth_eventual_jet hQ hδ hδ₁ hC hα hrem k hη hlim,
      eventually_gt_atTop (0:ℕ)] with d hd hd'
    exact dini_corner_jet_transfer x hd' hd


/-- The manuscript's two limsup inequalities and the vanishing case. -/
theorem paper_smooth_sharp_upper {Q : ℝ → ℝ} (hQ : poissonH1 Q)
    {x a δ C α : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hC : 0 ≤ C) (hα : 0 < α)
    (hrem : ∀ t, |t| ≤ δ → |centeredWeight Q x t-a*t| ≤ C*|t|^(1+α)) :
    let β := smoothBeta Q x a δ
    let J (k d : ℕ) := Weighted.jet Q x d k/(Real.exp ((d:ℝ)*Q x)*(d:ℝ)^k)
    (β < 0 → ∀ k, Tendsto (J k) atTop (𝓝 0)) ∧
    (0 ≤ β → limsup (J 1) atTop ≤ Real.sqrt (a^2+β^2) ∧
      ∀ k, limsup (J k) atTop ≤ (|a|+β)^k) := by
  let β := smoothBeta Q x a δ
  let J (k d : ℕ) := Weighted.jet Q x d k/(Real.exp ((d:ℝ)*Q x)*(d:ℝ)^k)
  refine ⟨fun hβ k => (paper_smooth_jet_asymptotics hQ hδ hδ₁ hC hα hrem k).1 hβ,?_⟩
  intro hβ
  have h (k : ℕ) : limsup (J k) atTop ≤ (Real.sqrt (a^2+β^2))^k := by
    have hUp := (paper_smooth_jet_asymptotics hQ hδ hδ₁ hC hα hrem k).2 hβ
    have hJ (d : ℕ) : 0 ≤ Weighted.jet Q x d k := by
      apply le_csSup (Weighted.jet_bddAbove Q x d k)
      refine ⟨0,⟨by simp,?_⟩,?_⟩
      · intro t; simpa only [Polynomial.eval_zero,abs_zero] using Real.exp_nonneg ((d:ℝ)*Q t)
      · simp only [polyDeriv_zero_poly,Polynomial.eval_zero,abs_zero]
    have hlo : ∀ᶠ d in atTop, 0 ≤ J k d :=
      Eventually.of_forall (fun d => div_nonneg (hJ d) (by positivity))
    have hb : IsBoundedUnder (· ≤ ·) atTop (J k) :=
      ⟨_,hUp _ (lt_add_one _)⟩
    exact (limsup_le_iff' (isCoboundedUnder_le_of_eventually_le atTop hlo) hb).2 hUp
  refine ⟨by simpa only [J,β,pow_one] using h 1,?_⟩
  intro k
  apply (h k).trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) _ _)
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity,?_⟩
  nlinarith only [sq_abs a,mul_nonneg (abs_nonneg a) hβ]
end FHKL.MarkovV091
