import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.Prod

open Complex MeasureTheory Set Filter
open scoped Topology
noncomputable section
set_option maxHeartbeats 1900000
namespace FHKL.MarkovV091.Spectral

def complexSinc (z : ℂ) : ℂ := if z=0 then 1 else Complex.sin z/z

theorem complexSinc_real (x : ℝ) : complexSinc (x:ℂ) = (Real.sinc x:ℂ) := by
  by_cases h : x=0
  · subst x; simp [complexSinc]
  · rw [complexSinc,if_neg (Complex.ofReal_ne_zero.mpr h),Real.sinc_of_ne_zero h,
      Complex.ofReal_div,Complex.ofReal_sin]

private def stabBox : Measure ℝ := volume.restrict (Icc (-1:ℝ) 1)
private instance : IsFiniteMeasure stabBox := by
  refine ⟨?_⟩
  unfold stabBox
  rw [Measure.restrict_apply_univ,Real.volume_Icc]
  exact ENNReal.ofReal_lt_top

private def clipFrequency (x : ℝ) := max (-1) (min 1 x)
private theorem clipFrequency_cont : Continuous clipFrequency := by unfold clipFrequency; fun_prop
private theorem clipFrequency_bounds (x : ℝ) : |clipFrequency x| ≤ 1 := by
  rw [abs_le]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩
private theorem clipFrequency_eq {x : ℝ} (h : x ∈ Icc (-1:ℝ) 1) : clipFrequency x=x := by
  unfold clipFrequency
  rw [min_eq_right h.2,max_eq_right h.1]

private def boxExp (z : ℂ) (t : ℝ) : ℂ := Complex.exp (I*(t:ℂ)*z)

private theorem boxExp_integral (z : ℂ) :
    (∫ t, boxExp z (clipFrequency t) ∂stabBox) = 2*complexSinc z := by
  have he : (∫ t, boxExp z (clipFrequency t) ∂stabBox) = ∫ t in Icc (-1:ℝ) 1, boxExp z t := by
    exact setIntegral_congr_fun measurableSet_Icc (fun t ht => by rw [clipFrequency_eq ht])
  rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1)]
  by_cases hz : z=0
  · subst z
    simp [boxExp,complexSinc,intervalIntegral.integral_const]
    norm_num
  · let F (t : ℝ) := boxExp z t/(I*z)
    have hj : I*z ≠ 0 := mul_ne_zero I_ne_zero hz
    have hD (t : ℝ) : HasDerivAt F (boxExp z t) t := by
      have h := ((((Complex.ofRealCLM.hasFDerivAt (x:=t)).hasDerivAt).const_mul I).mul_const z).cexp
      have hh := h.div_const (I*z)
      convert hh using 1
      simp [boxExp,Complex.ofRealCLM_apply]
      field_simp [hj]
    have hcont : Continuous (boxExp z) := by unfold boxExp; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hcont.intervalIntegrable _ _),
      complexSinc,if_neg hz]
    unfold F boxExp
    norm_num only [Complex.ofReal_one,Complex.ofReal_neg,mul_one,mul_neg_one]
    rw [← mul_div_assoc,Complex.two_sin]
    have h₁ : -I*z = -z*I := by ring
    have h₂ : I*z = z*I := mul_comm _ _
    rw [h₁,h₂]
    rw [← sub_div]
    field_simp [hz,I_ne_zero]
    rw [Complex.I_sq]
    ring

abbrev BoxPair := ℝ × ℝ
abbrev BoxFour := BoxPair × BoxPair
private def boxPair : Measure BoxPair := stabBox.prod stabBox
def boxFour : Measure BoxFour := boxPair.prod boxPair
private instance : IsFiniteMeasure boxPair := by unfold boxPair; infer_instance
instance : IsFiniteMeasure boxFour := by unfold boxFour; infer_instance
private def freq₂ (p : BoxPair) : ℝ := clipFrequency p.1+clipFrequency p.2
def freq₄ (p : BoxFour) : ℝ := freq₂ p.1+freq₂ p.2
theorem freq₄_cont : Continuous freq₄ := by
  unfold freq₄ freq₂
  exact ((clipFrequency_cont.comp (continuous_fst.comp continuous_fst)).add
    (clipFrequency_cont.comp (continuous_snd.comp continuous_fst))).add
    ((clipFrequency_cont.comp (continuous_fst.comp continuous_snd)).add
    (clipFrequency_cont.comp (continuous_snd.comp continuous_snd)))
theorem freq₄_bound (p : BoxFour) : |freq₄ p| ≤ 4 := by
  have h₂ (v : BoxPair) : |freq₂ v| ≤ 2 := by
    unfold freq₂
    linarith only [abs_add_le (clipFrequency v.1) (clipFrequency v.2),
      clipFrequency_bounds v.1,clipFrequency_bounds v.2]
  unfold freq₄
  linarith only [abs_add_le (freq₂ p.1) (freq₂ p.2),h₂ p.1,h₂ p.2]

theorem window_frequency_integral (z : ℂ) :
    (∫ p, boxExp z (freq₄ p) ∂boxFour) = 16*(complexSinc z)^4 := by
  have hadd (a b : ℝ) : boxExp z (a+b) = boxExp z a*boxExp z b := by
    unfold boxExp
    rw [Complex.ofReal_add,mul_add,add_mul,Complex.exp_add]
  have h₂ : (∫ p, boxExp z (freq₂ p) ∂boxPair) = (2*complexSinc z)^2 := by
    unfold freq₂ boxPair
    simp_rw [hadd]
    rw [integral_prod_mul (fun t => boxExp z (clipFrequency t)) (fun t => boxExp z (clipFrequency t)),boxExp_integral,pow_two]
  unfold freq₄ boxFour
  simp_rw [hadd]
  rw [integral_prod_mul (fun t => boxExp z (freq₂ t)) (fun t => boxExp z (freq₂ t)),h₂]
  ring

def sincWindow (x : ℝ) : ℝ := (Real.sinc x)^4
def inverseSincWindow (R x : ℝ) : ℝ :=
  ((complexSinc ((R:ℂ)*((x:ℂ)-((Real.pi/2:ℝ):ℂ)*I)))^4 +
    (complexSinc ((R:ℂ)*((x:ℂ)+((Real.pi/2:ℝ):ℂ)*I)))^4).re/2

theorem inverseSincWindow_frequency (R x : ℝ) :
    inverseSincWindow R x = (∫ p, Real.cosh (Real.pi*(R*freq₄ p)/2) *
      Real.cos ((R*freq₄ p)*x) ∂boxFour)/16 := by
  let zMinus := (R:ℂ)*((x:ℂ)-((Real.pi/2:ℝ):ℂ)*I)
  let zPlus := (R:ℂ)*((x:ℂ)+((Real.pi/2:ℝ):ℂ)*I)
  have hc (z : ℂ) : Continuous (fun p => boxExp z (freq₄ p)) := by
    unfold boxExp
    exact Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp freq₄_cont)).mul continuous_const)
  have hi (z : ℂ) : Integrable (fun p => boxExp z (freq₄ p)) boxFour := by
    refine Integrable.of_bound (hc z).aestronglyMeasurable (Real.exp (4*|z.im|)) ?_
    apply Eventually.of_forall
    intro p
    unfold boxExp
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,one_mul,zero_sub,zero_add,neg_zero]
    calc
      -(freq₄ p*z.im) ≤ |freq₄ p*z.im| := neg_le_abs _
      _ ≤ 4*|z.im| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (freq₄_bound p) (abs_nonneg _)
  have he (v : ℝ) :
      ((boxExp zMinus v + boxExp zPlus v).re)/2 =
        Real.cosh (Real.pi*(R*v)/2)*Real.cos ((R*v)*x) := by
    have hMinus : I*(v:ℂ)*zMinus = ((Real.pi*(R*v)/2:ℝ):ℂ)+(((R*v)*x:ℝ):ℂ)*I := by
      unfold zMinus; push_cast; ring_nf; simp; ring
    have hPlus : I*(v:ℂ)*zPlus = ((-(Real.pi*(R*v)/2):ℝ):ℂ)+(((R*v)*x:ℝ):ℂ)*I := by
      unfold zPlus; push_cast; ring_nf; simp; ring
    have hre (a b : ℝ) :
        (Complex.exp ((a:ℂ)+(b:ℂ)*I)).re = Real.exp a*Real.cos b := by
      rw [Complex.exp_add_mul_I,← Complex.ofReal_exp,← Complex.ofReal_cos,← Complex.ofReal_sin]
      simp only [Complex.mul_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
    rw [boxExp,boxExp,hMinus,hPlus,Complex.add_re,hre,hre,Real.cosh_eq]
    ring
  have h' : (∫ p, Real.cosh (Real.pi*(R*freq₄ p)/2)*Real.cos ((R*freq₄ p)*x) ∂boxFour) =
      (((∫ p, boxExp zMinus (freq₄ p) ∂boxFour)+(∫ p, boxExp zPlus (freq₄ p) ∂boxFour)).re)/2 := by
    simp_rw [← he]
    rw [integral_div,← integral_add (hi zMinus) (hi zPlus)]
    congr 1
    exact Complex.reCLM.integral_comp_comm ((hi zMinus).add (hi zPlus))
  rw [h',window_frequency_integral,window_frequency_integral]
  unfold inverseSincWindow zMinus zPlus
  simp only [Complex.add_re,Complex.mul_re]
  norm_num
  ring

theorem sincWindow_frequency (R x : ℝ) :
    sincWindow (R*x) = (∫ p, Real.cos ((R*freq₄ p)*x) ∂boxFour)/16 := by
  let z : ℂ := ((R*x:ℝ):ℂ)
  have he (p : BoxFour) : (boxExp z (freq₄ p)).re = Real.cos ((R*freq₄ p)*x) := by
    unfold boxExp z
    have h : I*(freq₄ p:ℂ)*((R*x:ℝ):ℂ) = (((R*freq₄ p)*x:ℝ):ℂ)*I := by push_cast; ring
    rw [h,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
  have hcont : Continuous (fun p => boxExp z (freq₄ p)) := by
    unfold boxExp
    exact Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp freq₄_cont)).mul continuous_const)
  have hi : Integrable (fun p => boxExp z (freq₄ p)) boxFour := by
    apply Integrable.of_bound hcont.aestronglyMeasurable 1
    apply Eventually.of_forall
    intro p
    unfold boxExp z
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  simp_rw [← he]
  rw [show (∫ p, (boxExp z (freq₄ p)).re ∂boxFour) =
    (∫ p, boxExp z (freq₄ p) ∂boxFour).re from
      Complex.reCLM.integral_comp_comm hi]
  rw [window_frequency_integral,complexSinc_real,← Complex.ofReal_pow]
  unfold sincWindow
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  norm_num


/-- Modulation translates the compact frequency interval [−4,4] to [1,9].
Taking the real part provides a real, even, decaying oscillation. -/
theorem modulatedSincWindow_frequency (R x : ℝ) :
    sincWindow (R*x)*Real.cos (5*R*x) =
      (∫ p, Real.cos ((R*(5+freq₄ p))*x) ∂boxFour)/16 := by
  let z : ℂ := ((R*x:ℝ):ℂ)
  let c : ℂ := Complex.exp (((5*R*x:ℝ):ℂ)*I)
  have hc : Continuous (fun p => boxExp z (freq₄ p)) := by
    unfold boxExp
    exact Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp freq₄_cont)).mul continuous_const)
  have hi : Integrable (fun p => boxExp z (freq₄ p)) boxFour := by
    apply Integrable.of_bound hc.aestronglyMeasurable 1
    apply Eventually.of_forall
    intro p
    unfold boxExp z
    simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have he (p : BoxFour) :
      (c*boxExp z (freq₄ p)).re = Real.cos ((R*(5+freq₄ p))*x) := by
    unfold c boxExp z
    rw [← Complex.exp_add]
    have hE : (((5*R*x:ℝ):ℂ)*I) + I*(freq₄ p:ℂ)*((R*x:ℝ):ℂ) =
        (((R*(5+freq₄ p))*x:ℝ):ℂ)*I := by push_cast; ring
    rw [hE,Complex.exp_ofReal_mul_I_re]
  simp_rw [← he]
  rw [show (∫ p, (c*boxExp z (freq₄ p)).re ∂boxFour) =
      (∫ p, c*boxExp z (freq₄ p) ∂boxFour).re from
        (Complex.reCLM.integral_comp_comm (hi.const_mul c))]
  rw [integral_const_mul,window_frequency_integral,complexSinc_real,← Complex.ofReal_pow]
  unfold c sincWindow
  have heq : (16:ℂ)*(↑(Real.sinc (R*x)^4):ℂ) = ((16*Real.sinc (R*x)^4:ℝ):ℂ) := by push_cast; rfl
  rw [heq]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.exp_ofReal_mul_I_re,
    mul_zero,sub_zero]
  ring

end FHKL.MarkovV091.Spectral
