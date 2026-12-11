import FHKLStabilityCompensation
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Filter Set
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

def stabilityLogistic (u : ℝ) := Real.exp (2*u)/(1+Real.exp (2*u))
def stabilityLogisticPrimitive (u : ℝ) := (1/2:ℝ)*Real.log (1+Real.exp (2*u))

theorem stabilityLogisticBounds (u : ℝ) : stabilityLogistic u ∈ Icc (0:ℝ) 1 := by
  unfold stabilityLogistic
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (le_add_of_nonneg_left zero_le_one)⟩

theorem stabilityLogistic_hasDerivAt (u : ℝ) :
    HasDerivAt stabilityLogistic (2*stabilityLogistic u*(1-stabilityLogistic u)) u := by
  have h := ((hasDerivAt_id u).const_mul (2:ℝ)).exp
  have hh := h.div (h.const_add 1) (show (1+Real.exp (2*u):ℝ) ≠ 0 by positivity)
  convert hh using 1
  simp only [stabilityLogistic,id_eq,mul_one]
  field_simp [show (1+Real.exp (2*u):ℝ) ≠ 0 by positivity]

theorem stabilityLogisticPrimitive_hasDerivAt (u : ℝ) :
    HasDerivAt stabilityLogisticPrimitive (stabilityLogistic u) u := by
  have h := (((hasDerivAt_id u).const_mul (2:ℝ)).exp.const_add 1).log
    (show (1+Real.exp (2*u):ℝ) ≠ 0 by positivity)
  convert h.const_mul (1/2:ℝ) using 1
  simp only [stabilityLogistic,id_eq,mul_one]
  ring

theorem stabilityLogisticPrimitive_atBot :
    Tendsto stabilityLogisticPrimitive atBot (𝓝 0) := by
  have ht : Tendsto (fun u : ℝ => 2*u) atBot atBot := by
    apply tendsto_atBot_mono' atBot _ tendsto_id
    filter_upwards [eventually_le_atBot (0:ℝ)] with u hu
    change 2*u ≤ u
    linarith only [hu]
  have h : Tendsto (fun u : ℝ => Real.exp (2*u)) atBot (𝓝 0) := Real.tendsto_exp_atBot.comp ht
  have h' := h.const_add 1
  rw [add_zero] at h'
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp h'
  simpa only [Function.comp_def,stabilityLogisticPrimitive,Real.log_one,mul_zero] using hlog.const_mul (1/2:ℝ)

theorem stabilityLogisticPrimitive_atTop :
    Tendsto (fun u => stabilityLogisticPrimitive u-u) atTop (𝓝 0) := by
  apply (stabilityLogisticPrimitive_atBot.comp tendsto_neg_atTop_atBot).congr
  intro u
  change stabilityLogisticPrimitive (-u) = stabilityLogisticPrimitive u-u
  unfold stabilityLogisticPrimitive
  have hh : (1+Real.exp (2*u))/Real.exp (2*u) = 1+Real.exp (2*(-u)) := by
    rw [mul_neg,Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    ring
  rw [← hh,Real.log_div (by positivity) (Real.exp_ne_zero _),Real.log_exp]
  ring

theorem stabilityLogistic_tail_comparisons (u : ℝ) :
    (u ≤ 0 → Real.exp (2*u)/2 ≤ stabilityLogistic u) ∧
    (0 ≤ u → Real.exp (-2*u)/2 ≤ 1-stabilityLogistic u) := by
  constructor
  · intro hu
    have h := (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ)≤2) hu))
    unfold stabilityLogistic
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) (by linarith)
  · intro hu
    have he : 1-stabilityLogistic u = Real.exp (-2*u)/(1+Real.exp (-2*u)) := by
      unfold stabilityLogistic
      rw [show (-2:ℝ)*u = -(2*u) by ring,Real.exp_neg]
      field_simp [Real.exp_ne_zero,
        show (1+Real.exp (2*u):ℝ) ≠ 0 by positivity,
        show (1+(Real.exp (2*u))⁻¹:ℝ) ≠ 0 by positivity]
      ring
    have h := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-2:ℝ) ≤ 0) hu)
    rw [he]
    exact div_le_div_of_nonneg_left (Real.exp_nonneg _) (by positivity) (by linarith)

end FHKL.MarkovV091.Spectral
