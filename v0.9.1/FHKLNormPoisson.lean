import FHKLCompletionCorner
import FHKLCompletionPoisson

/-! Two-sided affine boundary weights. The signs of the two slopes are retained,
so the coefficient of the logarithm is their difference, not the sum of their sizes. -/
open Polynomial Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace FHKL.Completion

def affineWeight (δ a b t : ℝ) :=
  if |t| ≤ δ then (if 0 ≤ t then a*t else b*t) else Real.log (1+|t|)

def affineError (δ a b t : ℝ) :=
  affineWeight δ a b t - (a*weightLog (1+t)-b*weightLog (1-t))

theorem weightLog_shift_le (t : ℝ) : weightLog (1+t) ≤ Real.log (1+|t|) := by
  apply Real.log_le_log (by positivity)
  apply max_le (by linarith [abs_nonneg t])
  simpa using abs_add_le (1:ℝ) t

theorem abs_affineError_global {δ a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hδ : δ ≤ 1) (t : ℝ) :
    |affineError δ a b t| ≤ 4*Real.log (1+|t|) := by
  have hlog : 0 ≤ Real.log (1+|t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hWplus := weightLog_shift_le t
  have hWminus := weightLog_shift_le (-t)
  rw [abs_neg, ← sub_eq_add_neg] at hWminus
  have habs (c s : ℝ) (hc : |c| ≤ 1) (hs : weightLog (1+s) ≤ Real.log (1+|t|)) :
      |c*weightLog (1+s)| ≤ Real.log (1+|t|) := by
    have hn : 0 ≤ weightLog (1+s) := Real.log_nonneg (le_max_left (1:ℝ) |1+s|)
    rw [abs_mul, abs_of_nonneg hn]
    exact (mul_le_mul_of_nonneg_right hc hn).trans (by simpa using hs)
  have hlin (ht : |t| ≤ δ) : |t| ≤ 2*Real.log (1+|t|) := by
    have h₀ := Real.log_le_sub_one_of_pos (inv_pos.mpr (by positivity : 0 < 1+|t|))
    rw [Real.log_inv] at h₀
    have hs' : |t|/2 ≤ 1-(1+|t|)⁻¹ := by
      rw [show 1-(1+|t|)⁻¹ = |t|/(1+|t|) by field_simp; ring]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
    linarith
  have hAff : |affineWeight δ a b t| ≤ 2*Real.log (1+|t|) := by
    unfold affineWeight
    split_ifs with ht hs
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right ha (abs_nonneg t)).trans (by simpa using hlin ht)
    · rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hb (abs_nonneg t)).trans (by simpa using hlin ht)
    · rw [abs_of_nonneg hlog]; linarith
  unfold affineError
  have hAdd := abs_sub_le (a*weightLog (1+t)) 0 (b*weightLog (1-t))
  rw [sub_zero, zero_sub, abs_neg] at hAdd
  calc
    _ ≤ |affineWeight δ a b t| + |a*weightLog (1+t)-b*weightLog (1-t)| := by
      have ht := abs_sub_le (affineWeight δ a b t) 0 (a*weightLog (1+t)-b*weightLog (1-t))
      rwa [sub_zero, zero_sub, abs_neg] at ht
    _ ≤ _ := by
      have hminus : |b*weightLog (1-t)| ≤ Real.log (1+|t|) := by
        simpa only [← sub_eq_add_neg] using habs b (-t) hb
          (by simpa only [← sub_eq_add_neg] using hWminus)
      linarith only [hAff,hAdd,habs a t ha hWplus,hminus]

theorem affineError_local {δ a b t : ℝ} (hδ : δ ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (ht : |t| ≤ δ) : |affineError δ a b t| ≤ t^2 := by
  have zeroW (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1) : weightLog (1-s) = 0 := by
    simp [weightLog, abs_of_nonneg (sub_nonneg.mpr h1),
      max_eq_left (show 1-s ≤ 1 by linarith)]
  rcases le_or_gt 0 t with ht0 | ht0
  · rw [affineError, affineWeight, if_pos ht, if_pos ht0,
      zeroW t ht0 (by rw [abs_of_nonneg ht0] at ht; linarith), mul_zero, sub_zero,
      ← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans (by
      rw [one_mul, abs_sub_comm]; exact corner_weight_linear ht0)
  · have ht' : 0 ≤ -t := by linarith
    have ht1 : -t ≤ 1 := by rw [abs_of_nonpos ht0.le] at ht; linarith
    rw [affineError, affineWeight, if_pos ht, if_neg (not_le.mpr ht0),
      show 1+t = 1-(-t) by ring, zeroW _ ht' ht1, mul_zero, zero_sub,
      sub_neg_eq_add, ← mul_add, abs_mul, ← sq_abs t, abs_of_nonpos ht0.le]
    exact (mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans (by
      rw [one_mul, show t + weightLog (1-t) = weightLog (1+(-t))-(-t) by
        rw [sub_eq_add_neg, sub_neg_eq_add, add_comm t]]
      exact corner_weight_linear ht')

theorem affineError_quadratic {δ a b t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |affineError δ a b t| ≤ (4/δ)*t^2 := by
  by_cases ht : |t| ≤ δ
  · refine (affineError_local hδ1 ha hb ht).trans ?_
    have h : 1 ≤ 4/δ := (le_div_iff₀ hδ).2 (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg t)]
  · have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+|t| by positivity)
    have hmul := mul_le_mul_of_nonneg_right (le_of_not_ge ht) (abs_nonneg t)
    rw [← pow_two, sq_abs] at hmul
    refine (abs_affineError_global ha hb hδ1 t).trans ((by linarith : _ ≤ 4*|t|).trans ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith only [hmul]

theorem kernel_eq_corner (x y t : ℝ) : kernel x y t = corner_kernel x y t := rfl

theorem affineError_integral {δ a b x y m : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hm : 0 < m) (_hm1 : m ≤ 1) (hx : |x| ≤ m/2) (hy : 0 < y) :
    Integrable (fun t => kernel x y t * affineError δ a b t) ∧
    |∫ t, kernel x y t * affineError δ a b t| ≤ 4*m*Real.pi+(32/δ+192)*y := by
  let N : ℝ → ℝ := fun t => 4*m*corner_kernel x y t
  let M : ℝ → ℝ := (Icc (-1:ℝ) 1).indicator (fun _ => 16*y/δ)
  let T : ℝ → ℝ := fun t => 48*y*corner_tail t
  have hN : Integrable N := (corner_kernel_mass x hy).1.const_mul _
  have hM : Integrable M :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp [Real.volume_Icc]))
  have hT : Integrable T := corner_tail_mass.1.const_mul _
  have hN0 (t : ℝ) : 0 ≤ N t := mul_nonneg (by positivity) (corner_kernel_nonneg hy)
  have hM0 (t : ℝ) : 0 ≤ M t := by
    unfold M
    by_cases h : t ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem h]; positivity
    · rw [indicator_of_notMem h]
  have hT0 (t : ℝ) : 0 ≤ T t := mul_nonneg (by positivity) (corner_tail_nonneg t)
  have hdom (t : ℝ) : |kernel x y t * affineError δ a b t| ≤ N t+M t+T t := by
    rw [kernel_eq_corner, abs_mul, abs_of_nonneg (corner_kernel_nonneg hy)]
    by_cases ht : |t| ≤ m
    · have hlog := Real.log_le_sub_one_of_pos (show 0 < 1+|t| by positivity)
      have he : |affineError δ a b t| ≤ 4*m := by
        linarith [abs_affineError_global ha hb hδ1 t]
      have hh := mul_le_mul_of_nonneg_left he (corner_kernel_nonneg (x := x) (s := t) hy)
      change corner_kernel x y t * |affineError δ a b t| ≤ _ 
      unfold N
      nlinarith only [hh,hM0 t,hT0 t]
    · have hD := corner_denom_pos x t hy
      have hDlo := corner_denom_lower (y := y) hx (lt_of_not_ge ht)
      by_cases ht1 : |t| ≤ 1
      · have hmem : t ∈ Icc (-1:ℝ) 1 := (abs_le.1 ht1)
        have hMb : M t = 16*y/δ := indicator_of_mem hmem _
        suffices h : corner_kernel x y t * |affineError δ a b t| ≤ M t by
          linarith [hN0 t,hT0 t]
        rw [hMb, corner_kernel, div_mul_eq_mul_div, div_le_iff₀ hD]
        have hh := mul_le_mul_of_nonneg_left
          (affineError_quadratic hδ hδ1 ha hb (t := t)) hy.le
        have he := mul_le_mul_of_nonneg_left hDlo (show 0 ≤ (4/δ)*y by positivity)
        refine hh.trans ?_
        convert he using 1 <;> ring
      · have ht1' : 1 < |t| := lt_of_not_ge ht1
        suffices h : corner_kernel x y t * |affineError δ a b t| ≤ T t by
          linarith [hN0 t,hM0 t]
        have hpos : 0 < |t| := by linarith
        have hlog : Real.log (1+|t|) ≤ Real.log 2+Real.log |t| := by
          rw [← Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hpos.ne']
          exact Real.log_le_log (by positivity) (by linarith)
        have hl := Real.log_le_rpow_div hpos.le (by norm_num : (0:ℝ)<1/2)
        have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
        have hp := Real.one_le_rpow ht1'.le (by norm_num : (0:ℝ)≤1/2)
        have hsharp : |affineError δ a b t| ≤ 12*|t|^(1/2:ℝ) := by
          linarith only [abs_affineError_global ha hb hδ1 t,hlog,hl,h2,hp]
        unfold T
        rw [corner_kernel, corner_tail_eq ht1', div_mul_eq_mul_div, div_le_iff₀ hD]
        have he : |t| ^ (-(3/2):ℝ) * t^2 = |t| ^ (1/2:ℝ) := by
          rw [← sq_abs t, ← Real.rpow_natCast _ 2, ← Real.rpow_add hpos]
          norm_num
        have hl' := mul_le_mul_of_nonneg_left hsharp hy.le
        have hp' := mul_le_mul_of_nonneg_left hDlo
          (show 0 ≤ 12*y*|t| ^ (-(3/2):ℝ) by positivity)
        rw [mul_assoc (12*y), he] at hp'
        nlinarith only [hl',hp']
  have hB := (hN.add hM).add hT
  have hmW : Measurable (affineWeight δ a b) := by
    unfold affineWeight
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (Measurable.ite (measurableSet_le measurable_const measurable_id) (by fun_prop) (by fun_prop))
      (Real.measurable_log.comp (by fun_prop))
  have hmW' : Measurable (fun t => kernel x y t * affineError δ a b t) := by
    unfold affineError kernel weightLog
    exact (by fun_prop : Measurable (fun t => y/((t-x)^2+y^2))).mul
      (hmW.sub ((measurable_const.mul (Real.measurable_log.comp (by fun_prop))).sub
        (measurable_const.mul (Real.measurable_log.comp (by fun_prop)))))
  have hI := hB.mono' hmW'.aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hdom t)
  refine ⟨hI,?_⟩
  have hd := norm_integral_le_of_norm_le (f := fun t => kernel x y t * affineError δ a b t)
    hB (Eventually.of_forall fun t => by simpa only [Real.norm_eq_abs] using hdom t)
  change ‖∫ t, kernel x y t * affineError δ a b t‖ ≤ ∫ t, (N t+M t)+T t at hd
  rw [Real.norm_eq_abs] at hd
  have hsplit : (∫ t, (N t+M t)+T t) = (∫ t, N t) + (∫ t, M t) + (∫ t, T t) := by
    calc
      _ = (∫ t, N t+M t) + (∫ t, T t) := integral_add (hN.add hM) hT
      _ = _ := congrArg (fun r => r+(∫ t, T t)) (integral_add hN hM)
  rw [hsplit] at hd
  have hNI : (∫ t, N t) = 4*m*Real.pi := by unfold N; rw [integral_const_mul, (corner_kernel_mass x hy).2]
  have hMI : (∫ t, M t) = 32/δ*y := by
    unfold M
    rw [integral_indicator measurableSet_Icc, setIntegral_const]
    simp [smul_eq_mul]
    ring
  have hTI : (∫ t, T t) = 192*y := by unfold T; rw [integral_const_mul,corner_tail_mass.2]; ring
  linarith only [hd,hNI,hMI,hTI]

theorem integrable_kernel_plus (x y : ℝ) (hy : 0 < y) :
    Integrable (fun t => kernel x y t * weightLog (1+t)) := by
  have h := (integrable_kernel_weightLog (1+x) y hy).comp_add_left 1
  convert h using 1
  funext t
  unfold kernel
  ring_nf

theorem kernel_minus_eq (x y t : ℝ) :
    kernel x y t * weightLog (1-t) = kernel (-x) y (-t) * weightLog (1+(-t)) := by
  rw [show 1+(-t) = 1-t by ring]
  unfold kernel
  congr 2
  ring

theorem integrable_kernel_minus (x y : ℝ) (hy : 0 < y) :
    Integrable (fun t => kernel x y t * weightLog (1-t)) := by
  simp_rw [kernel_minus_eq]
  exact (integrable_kernel_plus (-x) y hy).comp_neg

theorem kernel_plus_corner (x y : ℝ) :
    (∫ t, kernel x y t * weightLog (1+t)) =
      ∫ t, y*weightLog (1+t)/corner_denom x y t := by
  apply integral_congr_ae
  exact Eventually.of_forall fun t => by
    change kernel x y t * weightLog (1+t) = _
    rw [kernel_eq_corner,corner_kernel,div_mul_eq_mul_div]

/-- Two affine slopes have signed contributions to the leading corner coefficient. -/
theorem affine_integral_corner {δ a b x y m : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hm : 0 < m) (hm1 : m ≤ 1) (hx : |x| ≤ m/2)
    (hy : 0 < y) (hy' : y ≤ m/2) :
    Integrable (fun t => kernel x y t * affineWeight δ a b t) ∧
    |(∫ t, kernel x y t * affineWeight δ a b t) -
      (a-b)*y*Real.log m⁻¹| ≤ 6*m*Real.pi+(32/δ+352)*y := by
  obtain ⟨hE, hEI⟩ := affineError_integral hδ hδ1 ha hb hm hm1 hx hy
  have hP := integrable_kernel_plus x y hy
  have hM := integrable_kernel_minus x y hy
  have he : (fun t => kernel x y t * affineWeight δ a b t) =
      fun t => kernel x y t * affineError δ a b t +
        (a * (kernel x y t * weightLog (1+t)) - b * (kernel x y t * weightLog (1-t))) := by
    funext t
    unfold affineError
    ring
  rw [he]
  refine ⟨hE.add ((hP.const_mul _).sub (hM.const_mul _)),?_⟩
  have hsplit : (∫ t, kernel x y t * affineError δ a b t +
      (a * (kernel x y t * weightLog (1+t)) - b * (kernel x y t * weightLog (1-t)))) =
      (∫ t, kernel x y t * affineError δ a b t) +
        (a*(∫ t, kernel x y t * weightLog (1+t))-b*(∫ t, kernel x y t * weightLog (1-t))) := by
    calc
      _ = (∫ t, kernel x y t * affineError δ a b t) +
        (∫ t, a * (kernel x y t * weightLog (1+t)) - b * (kernel x y t * weightLog (1-t))) :=
        integral_add hE ((hP.const_mul a).sub (hM.const_mul b))
      _ = _ := by
        congr 1
        calc
          _ = (∫ t, a * (kernel x y t * weightLog (1+t))) -
             (∫ t, b * (kernel x y t * weightLog (1-t))) :=
            integral_sub (hP.const_mul a) (hM.const_mul b)
          _ = _ := by rw [integral_const_mul, integral_const_mul]
  rw [hsplit]
  let I := ∫ t, kernel x y t * affineError δ a b t
  let P := ∫ t, kernel x y t * weightLog (1+t)
  let M := ∫ t, kernel x y t * weightLog (1-t)
  let L := y*Real.log m⁻¹
  have hPi : |P-L| ≤ Real.pi*m+80*y := by
    unfold P L
    rw [kernel_plus_corner]
    exact corner_integral_error hm hm1 hx hy hy'
  have hMi : |M-L| ≤ Real.pi*m+80*y := by
    unfold M L
    simp_rw [kernel_minus_eq]
    rw [integral_neg_eq_self (fun t => kernel (-x) y t * weightLog (1+t)), kernel_plus_corner]
    exact corner_integral_error hm hm1 (by simpa using hx) hy hy'
  change |I + (a*P-b*M) - (a-b)*y*Real.log m⁻¹| ≤ _
  rw [show I + (a*P-b*M) - (a-b)*y*Real.log m⁻¹ = I+(a*(P-L)-b*(M-L)) by unfold L; ring]
  have hp := mul_le_mul_of_nonneg_right ha (abs_nonneg (P-L))
  have hq := mul_le_mul_of_nonneg_right hb (abs_nonneg (M-L))
  have ht := (abs_add_le I (a*(P-L)-b*(M-L))).trans
    (add_le_add_left (abs_sub_le (a*(P-L)) 0 (b*(M-L))) _)
  simp only [sub_zero, zero_sub, abs_neg, abs_mul, one_mul] at ht hp hq
  change |I| ≤ _ at hEI
  linarith only [ht,hEI,hPi,hMi,hp,hq]

/-- Scaled disk estimate, uniform over all eligible boundary slopes. -/
theorem affine_polynomial_envelope {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    {R : ℝ} (hR : 0 < R) :
    ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧ ∀ (e : ℝ), 0 < e → e ≤ η →
      ∀ (d : ℕ) (p : ℝ[X]) (a b : ℝ), p.natDegree ≤ d →
      |a| ≤ 1 → |b| ≤ 1 →
      (∀ t, p.eval t ≠ 0 → Real.log |p.eval t| ≤ (d:ℝ)*affineWeight δ a b t) →
      ∀ w : ℂ, ‖w‖ ≤ R →
      ‖(complexify p).eval ((e:ℂ)*w)‖ ≤
        Real.exp ((d:ℝ)*((a-b)/Real.pi*(e*|w.im|)*Real.log e⁻¹ + C*e)) := by
  let A := 2*R+1
  have hA : 0 < A := by unfold A; positivity
  let C := R+(1/Real.pi)*(6*A*Real.pi+(32/δ+352+2*|Real.log A|)*R)
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,min A⁻¹ (δ/R),hC,lt_min (inv_pos.mpr hA) (div_pos hδ hR),?_⟩
  intro e he heη d p a b hd ha hb hW w hw
  let m := A*e
  let x := e*w.re
  let y := e*|w.im|
  have hm : 0 < m := mul_pos hA he
  have hm1 : m ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (heη.trans (min_le_left _ _)) hA.le
    rw [mul_inv_cancel₀ hA.ne'] at h
    exact h
  have heR : e*R ≤ δ := (le_div_iff₀ hR).1 (heη.trans (min_le_right _ _))
  have hcoord : e*R ≤ m/2 := by dsimp [m,A]; nlinarith
  have hx : |x| ≤ e*R := by
    unfold x
    rw [abs_mul,abs_of_pos he]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm w).trans hw) he.le
  have hyR : y ≤ e*R :=
    mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm w).trans hw) he.le
  have hreal : ∀ t, |t| ≤ δ → affineWeight δ a b t ≤ |t| := by
    intro t ht
    unfold affineWeight
    rw [if_pos ht]
    split
    · exact (le_abs_self _).trans (by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right ha (abs_nonneg t))
    · exact (le_abs_self _).trans (by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_right hb (abs_nonneg t))
  let z := (e:ℂ)*w
  have hzr : z.re = x := by simp [z,x,Complex.mul_re]
  have hzi : |z.im| = y := by simp [z,y,Complex.mul_im,abs_mul,abs_of_pos he]
  change ‖(complexify p).eval z‖ ≤ Real.exp ((d:ℝ)*((a-b)/Real.pi*y*Real.log e⁻¹+C*e))
  by_cases hzero : z.im = 0
  · have hy0 : y=0 := by rw [← hzi, hzero, abs_zero]
    have hz : z = (x:ℂ) := by apply Complex.ext <;> simp [hzr,hzero]
    have hpe : (complexify p).eval ((x:ℝ):ℂ) = ((p.eval x:ℝ):ℂ) := by
      change (p.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) x) =
        (algebraMap ℝ ℂ) (p.eval x)
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rw [hy0, mul_zero, zero_mul, zero_add,hz,hpe,Complex.norm_real,Real.norm_eq_abs]
    by_cases hp0 : p.eval x = 0
    · rw [hp0,abs_zero]; positivity
    rw [← Real.log_le_iff_le_exp (abs_pos.mpr hp0)]
    have hR_C : R ≤ C := le_add_of_nonneg_right (by positivity)
    apply (hW x hp0).trans
    gcongr
    exact ((hreal x (hx.trans heR)).trans hx).trans (by simpa [mul_comm] using mul_le_mul_of_nonneg_right hR_C he.le)
  · have hy : 0 < y := by rw [← hzi]; exact abs_pos.mpr hzero
    obtain ⟨hInt,hI⟩ := affine_integral_corner hδ hδ1 ha hb hm hm1 (hx.trans hcoord) hy (hyR.trans hcoord)
    have hp := poisson_upper_majorant_of_weight d p hd _ hW x y hy hInt
    have hval : ‖(complexify p).eval z‖ = ‖(complexify p).eval (upperPoint x y)‖ := by
      rcases le_or_gt 0 z.im with hz | hz
      · have heq : z = upperPoint x y := by
          apply Complex.ext
          · simp [upperPoint,hzr]
          · simp [upperPoint, ← hzi, abs_of_nonneg hz]
        rw [heq]
      · have heq : conj z = upperPoint x y := by
          apply Complex.ext
          · simp [upperPoint,hzr]
          · simp [upperPoint, ← hzi, abs_of_nonpos hz.le]
        rw [← heq, complexify_eval_conj, Complex.norm_conj]
    rw [hval]
    apply hp.trans
    apply Real.exp_le_exp.mpr
    have hlog : Real.log m⁻¹ = Real.log e⁻¹-Real.log A := by
      simp only [m,Real.log_inv,Real.log_mul hA.ne' he.ne']; ring
    have hab : |a-b| ≤ 2 := by
      have hh := abs_sub_le a 0 b
      simpa using hh.trans (by simp; linarith)
    have herror : -(a-b)*y*Real.log A ≤ 2*y*|Real.log A| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul,abs_mul,abs_neg,abs_of_pos hy]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hy.le) (abs_nonneg _)
    have hyerr := mul_le_mul_of_nonneg_left hyR
      (show 0 ≤ 32/δ+352+2*|Real.log A| by positivity)
    have hmain : (∫ t, kernel x y t * affineWeight δ a b t) ≤
        (a-b)*y*Real.log e⁻¹ + (6*A*Real.pi+(32/δ+352+2*|Real.log A|)*R)*e := by
      rw [hlog] at hI
      have hi := (abs_le.1 hI).2
      dsimp [m] at hi
      linarith only [hi,herror,hyerr]
    have hmul := mul_le_mul_of_nonneg_left hmain (show 0 ≤ (d:ℝ)/Real.pi by positivity)
    calc
      _ ≤ (d:ℝ)/Real.pi * ((a-b)*y*Real.log e⁻¹ + (6*A*Real.pi+(32/δ+352+2*|Real.log A|)*R)*e) := hmul
      _ ≤ _ := by
        unfold C
        convert le_add_of_nonneg_right (b := (d:ℝ)*R*e) (by positivity) using 1; ring

end FHKL.Completion
