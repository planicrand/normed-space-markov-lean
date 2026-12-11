import FHKLScalarExplicitTail

open Set Filter MeasureTheory FHKL FHKL.Completion Polynomial
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
namespace FHKL.MarkovV091

theorem weightLog_H1 : poissonH1 weightLog := by
  refine poissonH1_of_log_bounds weightLog_continuous.measurable ?_
  intro t
  unfold weightLog
  have hn := Real.log_nonneg (show 1 ≤ max 1 |t| from le_max_left _ _)
  refine ⟨by linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)],?_⟩
  exact Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _))
    (max_le (by linarith [abs_nonneg t]) (by linarith))

theorem scalar_local_log_le {t : ℝ} (ht : |t| ≤ 1/2) :
    weightLog (1+t) ≤ max t 0 := by
  have ht' := abs_le.mp ht
  have hp : 0 < 1+t := by linarith [ht'.1]
  unfold weightLog
  rw [abs_of_pos hp]
  rcases le_total 0 t with h | h
  · rw [max_eq_left h,max_eq_right (show 1 ≤ 1+t by linarith)]
    linarith [Real.log_le_sub_one_of_pos hp]
  · rw [max_eq_right h,max_eq_left (show 1+t ≤ 1 by linarith),Real.log_one]

theorem scalar_half_corner_upper {h c e R : ℝ} (hh : 0 < h) (he : 0 < e) (_hR : 1 ≤ R)
    (hc : |c| ≤ R*e) (hhe : h ≤ R*e) (hr : R*e ≤ 1/8) :
    halfCornerIntegral (1/2) c h ≤ h/Real.pi*Real.log (1/e)+e/Real.pi+R*e := by
  let v := Real.sqrt (c^2+h^2)/e
  have hv : 0 < v := div_pos (Real.sqrt_pos.2 (by positivity)) he
  have hvs : (e*v)^2 = c^2+h^2 := by
    have heq : e*v = Real.sqrt (c^2+h^2) := by dsimp [v]; field_simp [he.ne']
    rw [heq,Real.sq_sqrt (by positivity)]
  have hhv : h ≤ e*v := (sq_le_sq₀ hh.le (by positivity)).mp (by nlinarith [sq_nonneg c])
  have hz : (1/2-c)^2+h^2 ≤ 1 := by
    have hc' := abs_le.mp (hc.trans hr)
    have hcs := pow_le_pow_left₀ (by linarith [hc'.2] : 0 ≤ 1/2-c)
      (show 1/2-c ≤ 5/8 by linarith [hc'.1]) 2
    have hhs := pow_le_pow_left₀ hh.le (hhe.trans hr) 2
    nlinarith
  have hZ := Real.log_nonpos (by positivity : 0 ≤ (1/2-c)^2+h^2) hz
  have hw : -(h/Real.pi)*Real.log v ≤ e/Real.pi := by
    rcases le_or_gt 1 v with hv1 | hv1
    · exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg hh.le Real.pi_pos.le))
        (Real.log_nonneg hv1)).trans (by positivity)
    · have hlog : 0 ≤ -Real.log v := neg_nonneg.mpr (Real.log_nonpos hv.le hv1.le)
      have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hv)) hv.le
      rw [Real.log_inv,mul_sub,mul_inv_cancel₀ hv.ne',mul_one] at h1
      have h2 : h*(-Real.log v) ≤ e := by
        have ht := mul_le_mul_of_nonneg_right hhv hlog
        have ht' := mul_le_mul_of_nonneg_left (show v*(-Real.log v) ≤ 1 by linarith) he.le
        nlinarith only [ht,ht']
      convert div_le_div_of_nonneg_right h2 Real.pi_pos.le using 1
      ring
  have hE : -(h/(2*Real.pi))*Real.log (c^2+h^2) =
      h/Real.pi*Real.log (1/e)-(h/Real.pi)*Real.log v := by
    rw [← hvs,Real.log_pow,Real.log_mul he.ne' hv.ne',Real.log_div one_ne_zero he.ne',Real.log_one]
    ring
  have hI₀ : 0 ≤ ∫ t in (0:ℝ)..(1/2), unitKernel c h t :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ => unitKernel_nonneg hh t
  have hI₁ : (∫ t in (0:ℝ)..(1/2), unitKernel c h t) ≤ 1 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    exact unitKernel_set_mass hh _
  have hC : c*(∫ t in (0:ℝ)..(1/2), unitKernel c h t) ≤ R*e :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) hI₀).trans
      (by simpa only [mul_one] using mul_le_mul hc hI₁ hI₀ (le_trans (abs_nonneg c) hc))
  rw [halfCornerIntegral_split hh]
  have hZ' := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ h/(2*Real.pi) by positivity) hZ
  nlinarith only [hZ',hE,hw,hC]

theorem scalar_corner_positive_upper {R e : ℝ} (hR : 1 ≤ R) (he : 0 < e)
    (heR : R*e ≤ 1/8) (w : ℂ) (hw : ‖w‖ ≤ R) (hwi : 0 < w.im) :
    generalPoisson weightLog (1+e*w.re) (e*w.im) ≤
      (e*w.im)/Real.pi*Real.log (1/e)+8*e*(1+R*Real.log R) := by
  let c := e*w.re
  let h := e*w.im
  let q := centeredWeight weightLog 1
  have hQ : poissonH1 q := centeredWeight_H1 weightLog_H1 1
  have hh : 0 < h := mul_pos he hwi
  have hc : |c| ≤ R*e := by
    unfold c
    rw [abs_mul,abs_of_pos he,mul_comm R e]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm w).trans hw) he.le
  have hhe : h ≤ R*e := by
    unfold h
    rw [mul_comm R e]
    exact mul_le_mul_of_nonneg_left ((Complex.im_le_norm w).trans hw) he.le
  have hzero : weightLog 1 = 0 := by simp [weightLog]
  have hcpoisson := centeredWeight_Poisson weightLog_H1 1 c h hh
  rw [hzero,sub_zero] at hcpoisson
  have hI : Integrable (fun t => unitKernel c h t*q t) := by
    unfold unitKernel
    simpa only [mul_assoc] using (kernel_integrable_of_H1 hQ c h hh).const_mul (1/Real.pi)
  let S := Icc (-(1/2):ℝ) (1/2)
  have hlocal : (∫ t in S, unitKernel c h t*q t) ≤ halfCornerIntegral (1/2) c h := by
    unfold S
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ) ≤ 1/2)]
    have hcomp := intervalIntegral.integral_mono_on (by norm_num : (-(1/2):ℝ) ≤ 1/2)
      hI.intervalIntegrable ((unitKernel_continuous hh).mul (cornerLinear_continuous 1 0) |>.intervalIntegrable _ _)
      (fun t ht => by
        apply mul_le_mul_of_nonneg_left _ (unitKernel_nonneg hh t)
        unfold q centeredWeight cornerLinear
        rw [hzero,sub_zero,one_mul,zero_mul,sub_zero]
        exact scalar_local_log_le (abs_le.mpr ht))
    exact hcomp.trans_eq (by rw [integral_cornerLinear (by norm_num) hh,one_mul,zero_mul,sub_zero])
  have hfar : (∫ t in Sᶜ, unitKernel c h t*q t) ≤ (4*h/Real.pi)*5 := by
    have hdom : ∀ᵐ t ∂volume.restrict Sᶜ,
        unitKernel c h t*q t ≤ (4*h/Real.pi)*logTailEven t := by
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc.compl] with t ht
      have hta : 1/2 < |t| := by
        by_contra! he
        exact ht (abs_le.mp he)
      have hk := tail_kernel_bound hh (by linarith : 0 < |t|) (by linarith [hc.trans heR] : |c| ≤ |t|/2)
      have hq : q t ≤ Real.log (1+|t|) := by
        unfold q centeredWeight
        simpa only [hzero,sub_zero] using weightLog_one_add_upper t
      have hk' : unitKernel c h t ≤ (1/Real.pi)*(4*h/t^2) :=
        mul_le_mul_of_nonneg_left hk (by positivity)
      rw [scalar_log_tail_even_eq hta]
      calc
        _ ≤ unitKernel c h t*Real.log (1+|t|) := mul_le_mul_of_nonneg_left hq (unitKernel_nonneg hh t)
        _ ≤ ((1/Real.pi)*(4*h/t^2))*Real.log (1+|t|) :=
          mul_le_mul_of_nonneg_right hk' (Real.log_nonneg (by linarith [abs_nonneg t]))
        _ = _ := by ring
    have hInt := scalar_log_tail_even.1.const_mul (4*h/Real.pi)
    refine (integral_mono_ae hI.integrableOn hInt.integrableOn hdom).trans
      ((setIntegral_le_integral hInt (Eventually.of_forall fun t =>
        mul_nonneg (by positivity) (scalar_log_tail_even_nonneg t))).trans ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left scalar_log_tail_even_le (by positivity)
  change generalPoisson weightLog (1+c) h ≤ _
  rw [hcpoisson,← integral_add_compl (s:=S) measurableSet_Icc hI]
  have hk := scalar_half_corner_upper hh he hR hc hhe heR
  have hupper := add_le_add (hlocal.trans hk) hfar
  have hπ : 3 < Real.pi := Real.pi_gt_three
  have hfac : (4*h/Real.pi)*5 ≤ (20/3)*(R*e) := by
    have h₁ := div_le_div_of_nonneg_right hhe Real.pi_pos.le
    have h₂ := div_le_div_of_nonneg_left (show 0 ≤ R*e by positivity)
      (show (0:ℝ) < 3 by norm_num) hπ.le
    calc
      _ = 20*(h/Real.pi) := by ring
      _ ≤ 20*(R*e/3) := mul_le_mul_of_nonneg_left (h₁.trans h₂) (by norm_num)
      _ = _ := by ring
  have heπ : e/Real.pi ≤ e/3 :=
    div_le_div_of_nonneg_left he.le (by norm_num) hπ.le
  have hlog := Real.one_sub_inv_le_log_of_pos (show 0 < R by linarith)
  have hR' : R ≤ 1+R*Real.log R := by
    have hh := mul_le_mul_of_nonneg_left hlog (show 0 ≤ R by linarith)
    rw [mul_sub,mul_one,mul_inv_cancel₀ (show R ≠ 0 by linarith)] at hh
    linarith
  have hR'' : 1 ≤ 1+R*Real.log R := by
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) (Real.log_nonneg hR))
  have hB := mul_le_mul_of_nonneg_left hR' he.le
  have hB' := mul_le_mul_of_nonneg_left hR'' he.le
  nlinarith only [hupper,hfac,heπ,hB,hB']


/-- The explicit constant 8 in the uniform scalar Poisson estimate. -/
theorem paper_scalar_corner_explicit {R e : ℝ} (hR : 1 ≤ R) (he : 0 < e)
    (he' : e ≤ 1/(8*R)) (w : ℂ) (hw : ‖w‖ ≤ R) :
    poisson (1+(e:ℂ)*w) ≤ e*|w.im|/Real.pi*Real.log (1/e)+8*e*(1+R*Real.log R) := by
  have hRp : 0 < R := by linarith
  have heR : R*e ≤ 1/8 := by
    have h := (le_div_iff₀ (show 0 < 8*R by positivity)).mp he'
    nlinarith only [h]
  have hup (z : ℂ) (hz : ‖z‖ ≤ R) (hzi : 0 < z.im) :
      poisson (1+(e:ℂ)*z) ≤ e*z.im/Real.pi*Real.log (1/e)+8*e*(1+R*Real.log R) := by
    have hvi : 0 < (1+(e:ℂ)*z).im := by simpa [Complex.mul_im] using mul_pos he hzi
    unfold poisson
    rw [if_neg hvi.ne',abs_of_pos hvi]
    simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add,add_zero]
    have h := scalar_corner_positive_upper hR he heR z hz hzi
    unfold generalPoisson kernel at h
    simpa only [div_mul_eq_mul_div] using h
  rcases lt_trichotomy w.im 0 with hn | hz | hp
  · rw [← paper_scalar_poisson_majorant.2.2.1 (1+(e:ℂ)*w)]
    have hC : conj (1+(e:ℂ)*w) = 1+(e:ℂ)*conj w := by simp
    rw [hC,abs_of_neg hn]
    simpa only [Complex.conj_im] using hup (conj w)
      (by simpa only [Complex.norm_conj] using hw) (by simpa using hn)
  · have ht : |e*w.re| ≤ e*R := by
      rw [abs_mul,abs_of_pos he]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm w).trans hw) he.le
    unfold poisson
    rw [if_pos (by simp [Complex.mul_im,hz])]
    rw [hz,abs_zero,mul_zero,zero_div,zero_mul,zero_add]
    simp only [Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero]
    refine (weightLog_one_add_upper (e*w.re)).trans ?_
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1+|e*w.re| by positivity)
    have hlog := Real.one_sub_inv_le_log_of_pos hRp
    have hR' : R ≤ 1+R*Real.log R := by
      have h := mul_le_mul_of_nonneg_left hlog hRp.le
      rw [mul_sub,mul_one,mul_inv_cancel₀ hRp.ne'] at h
      linarith
    have h := mul_le_mul_of_nonneg_left hR' he.le
    nlinarith only [ht,hl,h,mul_nonneg he.le hRp.le]
  · rw [abs_of_pos hp]
    exact hup w hw hp

def logLogRatio (d : ℕ) : ℝ := Real.log (Real.log (d:ℝ))/Real.log (d:ℝ)

theorem scalar_scale_identities {d : ℕ} (hd : 3 ≤ d) :
    (d:ℝ)*epsScale d = 1/Real.log (d:ℝ) ∧
    (d:ℝ)*epsScale d*Real.log (1/epsScale d) = 1+logLogRatio d := by
  have hd1 : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : 0 < (d:ℝ) := zero_lt_one.trans hd1
  have hLog := Real.log_pos hd1
  have h₁ : (d:ℝ)*epsScale d = 1/Real.log (d:ℝ) := by
    unfold epsScale scale
    field_simp [hd0.ne',hLog.ne']
  refine ⟨h₁,?_⟩
  rw [h₁]
  unfold epsScale scale logLogRatio
  simp only [one_div,inv_inv]
  rw [Real.log_mul hd0.ne' hLog.ne']
  field_simp [hLog.ne']

/-- The corollary in exponential form, so it also holds at polynomial zeros. -/
theorem paper_scalar_Fbound {d : ℕ} (hd : 3 ≤ d) {p : ℝ[X]} (hp : FHKLAdmissible d p)
    {R : ℝ} (hR : 1 ≤ R) (hRL : R ≤ FHKL.scale d/8) (w : ℂ) (hw : ‖w‖ ≤ R) :
    ‖scaled 1 d p w‖ ≤ Real.exp
      (|w.im|/Real.pi*(1+logLogRatio d)+8*(1+R*Real.log R)/Real.log (d:ℝ)) := by
  have hs := FHKL.scale_pos (show 2 ≤ d by omega)
  have hr : epsScale d ≤ 1/(8*R) := by
    unfold epsScale
    rw [← one_div]
    exact one_div_le_one_div_of_le (by linarith : 0 < 8*R) (by linarith)
  have h := paper_scalar_corner_explicit hR (inv_pos.mpr hs) hr w hw
  change poisson (1+(epsScale d:ℂ)*w) ≤
    epsScale d*|w.im|/Real.pi*Real.log (1/epsScale d)+8*epsScale d*(1+R*Real.log R) at h
  have hm := poisson_majorant d p hp (1+(epsScale d:ℂ)*w)
  refine hm.trans (Real.exp_le_exp.mpr ?_)
  obtain ⟨h₁,h₂⟩ := scalar_scale_identities hd
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq ?_
  calc
    _ = |w.im|/Real.pi*((d:ℝ)*epsScale d*Real.log (1/epsScale d))+
        8*(1+R*Real.log R)*((d:ℝ)*epsScale d) := by ring
    _ = _ := by rw [h₂,h₁]; ring

end FHKL.MarkovV091
