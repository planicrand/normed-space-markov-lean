import FHKLUniformWeightH1
open FHKL.Completion Set MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace FHKL.MarkovV091

/-- Pointwise tail kernel estimate used in both the intermediate and far regions. -/
theorem tail_kernel_bound {c h t : ℝ} (hh : 0 < h) (ht : 0 < |t|)
    (hc : |c| ≤ |t|/2) : kernel c h t ≤ 4*h/t^2 := by
  have hsep : |t|/2 ≤ |t-c| := by
    have h := abs_add_le (t-c) c
    rw [sub_add_cancel] at h
    linarith
  have hsq := pow_le_pow_left₀ (show 0 ≤ |t|/2 by positivity) hsep 2
  rw [div_pow,sq_abs,sq_abs] at hsq
  have hB : t^2 ≤ 4*((t-c)^2+h^2) := by nlinarith [sq_nonneg h]
  have hden : 0 < (t-c)^2+h^2 := by positivity
  have htsq : 0 < t^2 := sq_pos_of_ne_zero ((abs_pos.mp ht))
  unfold kernel
  apply (div_le_div_iff₀ hden htsq).mpr
  nlinarith only [mul_le_mul_of_nonneg_left hB hh.le]

/-- Before integration, the shifted linear part is bounded by one half outside
the largest interval symmetric about the kernel center. -/
theorem linearKernel_abs_le_half {c h t : ℝ} (hh : 0 < h) (hh' : h ≤ 1/8)
    (ht : 3/8 ≤ |t-c|) :
    |(1/Real.pi)*kernel c h t*(t-c)| ≤ 1/2 := by
  have hc : 0 < |t-c| := by linarith
  have hD : 0 < (t-c)^2 + h^2 := by positivity
  have hP : 2 < Real.pi := by linarith [Real.pi_gt_three]
  have hbound : 2*h ≤ Real.pi * |t-c| := by
    have h := mul_le_mul_of_nonneg_right hP.le hc.le
    linarith
  have hP' : 0 < Real.pi := Real.pi_pos
  rw [abs_mul,abs_mul,abs_of_nonneg (one_div_nonneg.mpr hP'.le),
    abs_of_nonneg (show 0 ≤ kernel c h t by unfold kernel; positivity)]
  unfold kernel
  rw [show (1/Real.pi)*(h/((t-c)^2+h^2))*|t-c| =
    h*|t-c|/(Real.pi*((t-c)^2+h^2)) by field_simp]
  apply (div_le_iff₀ (mul_pos hP' hD)).mpr
  have ha := mul_le_mul_of_nonneg_right hbound hc.le
  rw [mul_assoc Real.pi,← pow_two, sq_abs] at ha
  nlinarith only [ha,mul_nonneg hP'.le (sq_nonneg h)]

end FHKL.MarkovV091
