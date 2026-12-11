import FHKLStabilityWindowBounds
import FHKLStabilityConvolution
import Mathlib.MeasureTheory.Integral.Prod

open Filter Set MeasureTheory Complex
noncomputable section
set_option maxHeartbeats 2800000
namespace FHKL.MarkovV091.Spectral

theorem cosine_sech_integral (ξ x : ℝ) :
    (∫ u : ℝ, sechKernel u * Real.cos (ξ*(x-u))) =
      (Real.cosh (Real.pi*ξ/2))⁻¹*Real.cos (ξ*x) := by
  let F (u : ℝ) := (sechKernel u:ℂ)*Complex.exp (((ξ*(x-u):ℝ):ℂ)*I)
  have hc : Continuous F := by unfold F; exact Complex.continuous_ofReal.comp sechKernel_continuous |>.mul (by fun_prop)
  have hi : Integrable F := by
    apply sechKernel_integrable_mass.1.mono' hc.aestronglyMeasurable
    apply Eventually.of_forall
    intro u
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sechKernel_positive u),
      Complex.norm_exp]
    simp [Complex.mul_re]
  have hRe (u : ℝ) : (F u).re = sechKernel u * Real.cos (ξ*(x-u)) := by
    unfold F
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero]
  have hF (u : ℝ) : F u =
      Complex.exp (((ξ*x:ℝ):ℂ)*I)*((sechKernel u:ℂ)*Complex.exp (-I*(ξ:ℂ)*(u:ℂ))) := by
    unfold F
    rw [← mul_left_comm ((sechKernel u:ℝ):ℂ),← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h := Complex.reCLM.integral_comp_comm hi
  change (∫ u, (F u).re) = (∫ u, F u).re at h
  simp_rw [hRe] at h
  rw [h]
  simp_rw [hF,integral_const_mul]
  change (Complex.exp (((ξ*x:ℝ):ℂ)*I)*sechAngularTransform ξ).re = _
  rw [sechAngularTransform_formula]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    Complex.exp_ofReal_mul_I_re]
  ring

/-- Dividing by the sech multiplier is exactly a pair of imaginary shifts
of the analytic window. This Fubini calculation does not use distributions. -/
theorem sinc_sech_deconvolve (R x : ℝ) :
    stabilityConv sechKernel (inverseSincWindow R) x = sincWindow (R*x) := by
  let B (p : BoxFour) := Real.cosh (Real.pi*(R*freq₄ p)/2)
  let H (u : ℝ) (p : BoxFour) := sechKernel u*(B p*Real.cos ((R*freq₄ p)*(x-u)))
  let D := Real.exp (Real.pi*|R| *2)
  have hB (p : BoxFour) : 0 ≤ B p ∧ B p ≤ D := by
    refine ⟨(Real.cosh_pos _).le,?_⟩
    have hf : |Real.pi*(R*freq₄ p)/2| ≤ Real.pi*|R| *2 := by
      rw [abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num),abs_mul,abs_mul,abs_of_pos Real.pi_pos]
      have h := mul_le_mul_of_nonneg_left (freq₄_bound p)
        (show 0 ≤ Real.pi*|R| by positivity)
      linarith only [h]
    have he (z : ℝ) : Real.cosh z ≤ Real.exp |z| := by
      rw [Real.cosh_eq]
      have h₁ := Real.exp_le_exp.mpr (le_abs_self z)
      have h₂ := Real.exp_le_exp.mpr (neg_le_abs z)
      linarith only [h₁,h₂]
    exact (he _).trans (Real.exp_le_exp.mpr hf)
  have hKnown : Integrable (fun u : ℝ => sechKernel u*D) := sechKernel_integrable_mass.1.mul_const D
  have hT : Integrable (Function.uncurry H) (volume.prod boxFour) := by
    have hc : Continuous (Function.uncurry H) := by
      unfold Function.uncurry H B
      have hfreq : Continuous (fun z : ℝ×BoxFour => R*freq₄ z.2) :=
        continuous_const.mul (freq₄_cont.comp continuous_snd)
      exact (sechKernel_continuous.comp continuous_fst).mul
        ((Real.continuous_cosh.comp ((continuous_const.mul hfreq).div_const 2)).mul
          (Real.continuous_cos.comp (hfreq.mul (continuous_const.sub continuous_fst))))
    apply (hKnown.mul_prod (integrable_const (1:ℝ))).mono' hc.aestronglyMeasurable
    apply Eventually.of_forall
    rintro ⟨u,p⟩
    have hk := (sechKernel_positive u).le
    have hp := hB p
    change ‖sechKernel u*(B p*Real.cos ((R*freq₄ p)*(x-u)))‖ ≤ (sechKernel u*D)*1
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hk,abs_of_nonneg hp.1,mul_one]
    apply mul_le_mul_of_nonneg_left _ hk
    exact (mul_le_of_le_one_right hp.1 (Real.abs_cos_le_one _)).trans hp.2
  have hval (p : BoxFour) :
      (∫ u : ℝ, H u p) = Real.cos ((R*freq₄ p)*x) := by
    have he (u : ℝ) : H u p = B p*(sechKernel u*Real.cos ((R*freq₄ p)*(x-u))) := by unfold H; ring
    simp_rw [he,integral_const_mul,cosine_sech_integral]
    change B p*((B p)⁻¹*_) = _
    rw [← mul_assoc,mul_inv_cancel₀ (Real.cosh_pos _).ne',one_mul]
  have hm (u : ℝ) : sechKernel u*inverseSincWindow R (x-u) =
      (∫ p, H u p ∂boxFour)/16 := by
    rw [inverseSincWindow_frequency]
    unfold H B
    rw [integral_const_mul,mul_div_assoc]
  unfold stabilityConv
  simp_rw [hm,integral_div,integral_integral_swap hT,hval,sincWindow_frequency]

private theorem conv_comm_real (K T : ℝ → ℝ) (x : ℝ) :
    stabilityConv K T x = stabilityConv T K x := by
  let F (u : ℝ) := K u*T (x-u)
  have h := integral_add_left_eq_self x (f:=F) (μ:=volume)
  have h' := integral_neg_eq_self (fun y : ℝ => F (x+y)) (μ:=volume)
  change (∫ u : ℝ, F u) = _
  rw [← h,← h']
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  change K (x+ -u)*T (x-(x+ -u)) = T u*K (x-u)
  rw [show x-(x+ -u)=u by ring,sub_eq_add_neg,mul_comm]

theorem stabConv_assoc_of_bounded {L T h : ℝ → ℝ} (hL : Integrable L) (hT : Integrable T)
    (hmL : Measurable L) (hmT : Measurable T) (hh : Measurable h) {B : ℝ} (hB : ∀ x, |h x| ≤ B) (x : ℝ) :
    stabilityConv T (stabilityConv L h) x = stabilityConv (stabilityConv T L) h x := by
  let F (u w : ℝ) := T u*L (w-u)*h (x-w)
  let G (u w : ℝ) := |T u| *(|L (w-u)| * B)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hG : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) := by
      unfold Function.uncurry G
      exact (((continuous_abs.measurable.comp (hmT.comp measurable_fst))).mul
        ((continuous_abs.measurable.comp (hmL.comp (measurable_snd.sub measurable_fst))).mul
          measurable_const)).aestronglyMeasurable
    apply (integrable_prod_iff hmeas).2
    constructor
    · apply Eventually.of_forall
      intro u
      change Integrable (fun w => |T u| *(|L (w-u)| * B))
      exact ((hL.abs.comp_add_right (-u)).mul_const B).const_mul _
    · have he (u : ℝ) : (∫ w, ‖G u w‖) = |T u| *((∫ w, |L w|)*B) := by
        unfold G
        simp_rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (abs_nonneg (T u))
          (mul_nonneg (abs_nonneg (L (_-u))) hB₀)),integral_const_mul,integral_mul_const]
        simp_rw [sub_eq_add_neg]
        rw [integral_add_right_eq_self (-u) (f:=fun w : ℝ => |L w|) (μ:=volume)]
      simp_rw [show (fun u => ∫ w, ‖Function.uncurry G (u,w)‖) = fun u => |T u| *((∫ w, |L w|)*B) from funext he]
      exact hT.abs.mul_const _
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine hG.mono' ?_ ?_
    · unfold Function.uncurry F
      exact (((hmT.comp measurable_fst).mul (hmL.comp (measurable_snd.sub measurable_fst))).mul
        (hh.comp (measurable_const.sub measurable_snd))).aestronglyMeasurable
    · apply Eventually.of_forall
      intro p
      change ‖T p.1*L (p.2-p.1)*h (x-p.2)‖ ≤ _
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      exact (mul_le_mul_of_nonneg_left (hB _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).trans_eq (by unfold Function.uncurry G; ring)
  have hBefore (u : ℝ) : T u*stabilityConv L h (x-u) = ∫ w, F u w := by
    unfold stabilityConv F
    let f (w : ℝ) := L (w-u)*h (x-w)
    have he : (fun v : ℝ => L v*h (x-u-v)) = fun v => f (u+v) := by
      funext v
      unfold f
      rw [add_sub_cancel_left,show x-(u+v)=x-u-v by ring]
    rw [he,integral_add_left_eq_self,← integral_const_mul]
    simp_rw [mul_assoc]
    rfl
  have hAfter (w : ℝ) : (∫ u, F u w) = stabilityConv T L w*h (x-w) := by
    unfold F stabilityConv
    exact integral_mul_const _ _
  unfold stabilityConv
  change (∫ u, T u*stabilityConv L h (x-u)) = _
  simp_rw [hBefore,integral_integral_swap hF,hAfter]
  rfl


private theorem inverseSincWindow_measurable (R : ℝ) : Measurable (inverseSincWindow R) := by
  have hS : Measurable complexSinc := by
    unfold complexSinc
    exact measurable_const.piecewise (measurableSet_singleton 0) (Complex.continuous_sin.measurable.div measurable_id)
  have hm (s : ℝ) : Measurable (fun x : ℝ => (R:ℂ)*((x:ℂ)+((s:ℝ):ℂ)*I)) :=
    measurable_const.mul (Complex.continuous_ofReal.measurable.add measurable_const)
  unfold inverseSincWindow
  exact ((Complex.continuous_re.measurable.comp
    (((hS.comp (by
      simpa only [Complex.ofReal_neg,neg_mul,← sub_eq_add_neg] using hm (-(Real.pi/2)))).pow_const 4).add
      ((hS.comp (hm (Real.pi/2))).pow_const 4))).div_const 2)

private theorem sechConv_measurable {h : ℝ → ℝ} (hm : Measurable h) :
    Measurable (stabilityConv sechKernel h) := by
  have he : StronglyMeasurable (fun z : ℝ×ℝ => sechKernel z.2*h (z.1-z.2)) :=
    ((sechKernel_continuous.measurable.comp measurable_snd).mul
      (hm.comp (measurable_fst.sub measurable_snd))).stronglyMeasurable
  exact he.integral_prod_right'.measurable

/-- Quantitative logarithmic inversion for bounded Lipschitz functions.
The constants depend only on a uniform Lipschitz constant, not on the
supremum norm of the input. This is the analytic part of the manuscript's
upper stability bound. -/
theorem sech_logarithmic_inversion {L : ℝ} (hL₀ : 0 ≤ L) :
    ∃ C e₀ : ℝ, 0 < C ∧ 0 < e₀ ∧ ∀ (h : ℝ → ℝ), Measurable h →
      (∃ B : ℝ, ∀ x, |h x| ≤ B) → (∀ x y, |h x-h y| ≤ L*|x-y|) →
      ∀ e : ℝ, 0 < e → e ≤ e₀ →
      (∀ x, |stabilityConv sechKernel h x| ≤ e) →
      ∀ x, |h x| ≤ C/Real.log (1/e) := by
  let J := ∫ u, sincWindow u
  let A := L*((∫ u, |u| *sincWindow u)/J)
  let D := 4*Real.pi/J
  let β := 2*Real.pi+1
  have hJ : 0 < J := sincWindow_mass_pos
  have hβ : 0 < β := by unfold β; positivity
  have hD : 0 < D := by unfold D; positivity
  have hA : 0 ≤ A := by
    unfold A
    exact mul_nonneg hL₀ (div_nonneg (integral_nonneg (fun x => mul_nonneg (abs_nonneg _) (sincWindow_nonneg _))) hJ.le)
  refine ⟨2*β*A+2*D,Real.exp (-2*β),by positivity,Real.exp_pos _,?_⟩
  intro h hmh hb hl e he he₀ heval
  obtain ⟨B,hB⟩ := hb
  apply stability_log_rate hβ hD.le he he₀
  intro R hR x
  have hRp : 0 < R := zero_lt_one.trans_le hR
  let K (u : ℝ) := (R/J)*sincWindow (R*u)
  let T (u : ℝ) := (R/J)*inverseSincWindow R u
  have hK : Integrable K :=
    (sincWindow_integrable.comp_mul_left' hRp.ne').const_mul _
  have hTmeas : Measurable T := measurable_const.mul (inverseSincWindow_measurable R)
  let W (u : ℝ) := (R/J)*(4*Real.exp (2*Real.pi*R))*(1+u^2)⁻¹
  have hW : Integrable W := integrable_inv_one_add_sq.const_mul _
  have hTbd (u : ℝ) : |T u| ≤ W u := by
    unfold T W
    rw [abs_mul,abs_of_pos (div_pos hRp hJ),mul_assoc]
    exact mul_le_mul_of_nonneg_left (inverseSincWindow_bound hR) (div_nonneg hRp.le hJ.le)
  have hT : Integrable T := hW.mono' hTmeas.aestronglyMeasurable
    (Eventually.of_forall (fun u => by rw [Real.norm_eq_abs]; exact hTbd u))
  have hTm : (∫ u, |T u|) ≤ D*Real.exp (β*R) := by
    refine (integral_mono hT.abs hW hTbd).trans ?_
    unfold W
    rw [integral_const_mul,integral_univ_inv_one_add_sq]
    have hh := (Real.add_one_le_exp R)
    have hR' : R ≤ Real.exp R := (le_add_of_nonneg_right zero_le_one).trans hh
    have hEq : R/J*(4*Real.exp (2*Real.pi*R))*Real.pi =
        D*Real.exp (2*Real.pi*R)*R := by unfold D; ring
    rw [hEq]
    refine (mul_le_mul_of_nonneg_left hR' (by positivity : 0 ≤ D*Real.exp (2*Real.pi*R))).trans_eq ?_
    rw [mul_assoc,← Real.exp_add]
    congr 2
    unfold β
    ring
  have hmass : (∫ u, K u) = 1 := by
    unfold K
    rw [integral_const_mul,Measure.integral_comp_mul_left,
      abs_of_pos (inv_pos.mpr hRp),smul_eq_mul]
    change R/J*(R⁻¹*J) = 1
    field_simp [hJ.ne',hRp.ne']
  have hmEq (u : ℝ) : |K u| *|u| = J⁻¹*(|R*u| *sincWindow (R*u)) := by
    unfold K
    rw [abs_mul,abs_of_pos (div_pos hRp hJ),abs_of_nonneg (sincWindow_nonneg _),abs_mul,abs_of_pos hRp]
    ring
  have hmI : Integrable (fun u => |K u| *|u|) := by
    simp_rw [hmEq]
    exact (sincWindow_first_moment.comp_mul_left' hRp.ne').const_mul _
  have hmV : L*(∫ u, |K u| *|u|) = A/R := by
    simp_rw [hmEq,integral_const_mul]
    have hh := Measure.integral_comp_mul_left (fun x => |x| *sincWindow x) R
    rw [hh,abs_of_pos (inv_pos.mpr hRp),smul_eq_mul]
    unfold A
    ring
  have hInv (u : ℝ) : stabilityConv T sechKernel u = K u := by
    rw [conv_comm_real]
    unfold stabilityConv T K
    have hh (v : ℝ) : sechKernel v*(R/J*inverseSincWindow R (u-v)) =
        (R/J)*(sechKernel v*inverseSincWindow R (u-v)) := by ring
    simp_rw [hh,integral_const_mul]
    change (R/J)*stabilityConv sechKernel (inverseSincWindow R) u = _
    rw [sinc_sech_deconvolve]
  have hId (u : ℝ) : stabilityConv K h u = stabilityConv T (stabilityConv sechKernel h) u := by
    rw [stabConv_assoc_of_bounded sechKernel_integrable_mass.1 hT
      sechKernel_continuous.measurable hTmeas hmh hB]
    simp_rw [show stabilityConv T sechKernel = K from funext hInv]
  refine (stability_deconvolution_estimate hK hT hmh (sechConv_measurable hmh)
    hB heval hl hmass hmI hId x).trans ?_
  rw [hmV,mul_assoc]
  exact add_le_add_left (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hTm he.le) _

end FHKL.MarkovV091.Spectral
