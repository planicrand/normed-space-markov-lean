import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Topology BigOperators Interval Real Nat NNReal
open Filter Complex Set Metric

noncomputable section

namespace FHKL.MarkovV09

/-- Cauchy's estimate at the origin for every derivative order. -/
theorem norm_iteratedDeriv_le_circle {f : ℂ → ℂ} {r M : ℝ}
    (hr : 0 < r) (hf : Differentiable ℂ f)
    (hM : ∀ z ∈ sphere (0 : ℂ) r, ‖f z‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k f 0‖ ≤ (k ! : ℝ) * (M / r ^ k) := by
  let rr : ℝ≥0 := ⟨r, hr.le⟩
  have hrr : 0 < rr := hr
  have hs := hf.hasFPowerSeriesOnBall (0 : ℂ) hrr
  have heq := hs.factorial_smul (1 : ℂ) k
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod] at heq
  simp only [Finset.prod_const_one, one_smul] at heq
  rw [← heq, nsmul_eq_mul, norm_mul, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change ‖cauchyPowerSeries f 0 r k (fun _ => 1)‖ ≤ _
  rw [cauchyPowerSeries_apply]
  calc
    _ ≤ r * ((r⁻¹ ^ k) * r⁻¹ * M) := by
      apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le
      intro z hz
      have hz' : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
      simp only [sub_zero, norm_smul, norm_pow, norm_inv, hz',
        one_div]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM z hz) (by positivity)) (by positivity)
    _ = M / r ^ k := by
      rw [div_eq_mul_inv, ← inv_pow]
      field_simp [hr.ne']

/-- An elementary logarithmic factorial bound, sufficient to recover the sharp
constant in the growing-order Cauchy inequality. It follows by summing the
lower logarithm inequality, so no separate Stirling asymptotic is needed. -/
theorem log_factorial_upper {n : ℕ} (hn : 0 < n) :
    Real.log (n ! : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + 1 + Real.log (n : ℝ) := by
  have hle : 1 ≤ n := hn
  induction n, hle using Nat.le_induction with
  | base => norm_num
  | succ n hle ih =>
    have hn0 : 0 < n := hle
    have hnp : 0 < (n : ℝ) := by exact_mod_cast hn0
    have hnp1 : 0 < (n : ℝ) + 1 := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hnp1 hnp)
    rw [Real.log_div hnp1.ne' hnp.ne'] at hlog
    have invEq : 1 - (((n : ℝ) + 1) / (n : ℝ))⁻¹ = ((n : ℝ) + 1)⁻¹ := by
      rw [inv_div]
      field_simp
      ring
    rw [invEq] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog hnp1.le
    rw [mul_inv_cancel₀ hnp1.ne'] at hm
    have hf : 0 < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Real.log_mul hnp1.ne' hf.ne']
    nlinarith only [hm,ih hn0]

/-- The small radius at which the leading Cauchy and factorial exponents cancel. -/
def sublinearRadius (d k : ℕ) (A : ℝ) : ℝ :=
  (k : ℝ) / (A * (d : ℝ) * Real.log ((d : ℝ) / (k : ℝ)))

def sublinearUpperError (d k : ℕ) (A C : ℝ) : ℝ :=
  let L := Real.log ((d : ℝ) / (k : ℝ))
  (1 + Real.log (k : ℝ)) / (k : ℝ) + Real.log (A * L) / L + C / (A * L)

/-- The precise growing-order Cauchy estimate from a one-radius exponential
bound. Its error tends to zero when k → ∞ and k/d → 0. -/
theorem norm_iteratedDeriv_le_sublinear_saddle {d k : ℕ} (hk : 0 < k) (hkd : k < d)
    {A C : ℝ} (hA : 0 < A) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hM : let r := sublinearRadius d k A
          ∀ z ∈ sphere (0 : ℂ) r,
            ‖f z‖ ≤ Real.exp ((d : ℝ) * (A * r * Real.log r⁻¹ + C * r))) :
    ‖iteratedDeriv k f 0‖ ≤
      (A * (d : ℝ) * Real.log ((d : ℝ) / (k : ℝ)) *
        Real.exp (sublinearUpperError d k A C)) ^ k := by
  let L := Real.log ((d : ℝ) / (k : ℝ))
  let S := A * (d : ℝ) * L
  let r := sublinearRadius d k A
  have hkr : 0 < (k : ℝ) := by exact_mod_cast hk
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hk.trans hkd
  have hL : 0 < L := Real.log_pos ((one_lt_div hkr).mpr (by exact_mod_cast hkd))
  have hS : 0 < S := by dsimp [S]; positivity
  have hr : 0 < r := div_pos hkr hS
  have hrdef : r = (k : ℝ) / S := rfl
  have hrlog : Real.log r = Real.log (k : ℝ) - Real.log S := by
    rw [hrdef, Real.log_div hkr.ne' hS.ne']
  have hratio : Real.log r⁻¹ = L + Real.log (A * L) := by
    have hz : r⁻¹ = ((d : ℝ) / (k : ℝ)) * (A * L) := by
      rw [hrdef, inv_div]
      dsimp [S]
      ring
    rw [hz, Real.log_mul (div_pos hdr hkr).ne' (mul_pos hA hL).ne']
  let E := (d : ℝ) * (A * r * Real.log r⁻¹ + C * r)
  have hE : E = (k : ℝ) * (1 + Real.log (A * L) / L + C / (A * L)) := by
    dsimp [E]
    rw [hratio, hrdef]
    dsimp [S]
    field_simp [hA.ne',hdr.ne',hL.ne']
  let e := sublinearUpperError d k A C
  have he : (k : ℝ) * e =
      1 + Real.log (k : ℝ) + (k : ℝ) * (Real.log (A * L) / L + C / (A * L)) := by
    dsimp [e, sublinearUpperError, L]
    field_simp [hkr.ne',hA.ne',(show Real.log ((d : ℝ) / (k : ℝ)) ≠ 0 from hL.ne')]
    ring
  have hfact : 0 < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  change ‖iteratedDeriv k f 0‖ ≤ (S * Real.exp e) ^ k
  refine (norm_iteratedDeriv_le_circle hr hf hM k).trans ?_
  calc
    _ = Real.exp (Real.log (k ! : ℝ) + E - (k : ℝ) * Real.log r) := by
      have hrpow : Real.exp ((k : ℝ) * Real.log r) = r ^ k := by
       rw [Real.exp_nat_mul, Real.exp_log hr]
      rw [Real.exp_sub, Real.exp_add, Real.exp_log hfact, hrpow]
      ring
    _ ≤ Real.exp ((k : ℝ) * (Real.log S + e)) := by
      apply Real.exp_le_exp.mpr
      rw [hE, hrlog]
      nlinarith only [he, log_factorial_upper hk]
    _ = _ := by rw [Real.exp_nat_mul, Real.exp_add, Real.exp_log hS]

/-- The radius goes to zero in the sublinear regime. -/
theorem sublinearRadius_tendsto {k : ℕ → ℕ} {A : ℝ}
    (hk : ∀ᶠ d in atTop, 0 < k d)
    (hsub : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => sublinearRadius d (k d) A) atTop (𝓝 0) := by
  let L := fun d : ℕ => Real.log ((d : ℝ) / (k d : ℝ))
  have hL : Tendsto L atTop atTop := by
    have hpos : ∀ᶠ d in atTop, 0 < (k d : ℝ) / (d : ℝ) := by
      filter_upwards [hk,eventually_ge_atTop (1 : ℕ)] with d hkd hd
      exact div_pos (by exact_mod_cast hkd) (by exact_mod_cast hd)
    have ht : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hsub,hpos⟩
    simpa only [Function.comp_def,inv_div] using
      Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp ht)
  have h := hsub.mul ((tendsto_inv_atTop_zero.comp hL).const_mul A⁻¹)
  have hsimp : Tendsto (fun d : ℕ => ((k d : ℝ) / (d : ℝ)) * (A⁻¹ * (L d)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using h
  refine hsimp.congr (fun d => ?_)
  dsimp [sublinearRadius,L]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The explicit error in the optimized Cauchy bound tends to zero when the
derivative order grows and remains sublinear. -/
theorem sublinearUpperError_tendsto {k : ℕ → ℕ} {A C : ℝ}
    (hA : 0 < A) (hk : Tendsto k atTop atTop)
    (hL : Tendsto (fun d : ℕ => Real.log ((d : ℝ) / (k d : ℝ))) atTop atTop) :
    Tendsto (fun d : ℕ => sublinearUpperError d (k d) A C) atTop (𝓝 0) := by
  let L := fun d : ℕ => Real.log ((d : ℝ) / (k d : ℝ))
  have hK : Tendsto (fun d => (k d : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hj1 : Tendsto (fun d : ℕ => (1 + Real.log (k d : ℝ)) / (k d : ℝ)) atTop (𝓝 0) := by
    simpa only [add_div,one_div,zero_add,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hK).add (hlog.comp hK)
  have haL : Tendsto (fun d : ℕ => A * L d) atTop atTop :=
    hL.const_mul_atTop hA
  have hj2 : Tendsto (fun d : ℕ => Real.log (A * L d) / L d) atTop (𝓝 0) := by
    have hm := ((hlog.comp haL).const_mul A)
    simp only [mul_zero,Function.comp_def] at hm
    refine hm.congr fun d => ?_
    rw [← mul_div_assoc, mul_div_mul_left _ _ hA.ne']
  have hj3 : Tendsto (fun d : ℕ => C / (A * L d)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,Function.comp_def,mul_zero] using
      (tendsto_inv_atTop_zero.comp haL).const_mul C
  simpa only [sublinearUpperError,L,add_zero] using (hj1.add hj2).add hj3

end FHKL.MarkovV09

#print axioms FHKL.MarkovV09.norm_iteratedDeriv_le_circle
#print axioms FHKL.MarkovV09.log_factorial_upper
#print axioms FHKL.MarkovV09.norm_iteratedDeriv_le_sublinear_saddle

#print axioms FHKL.MarkovV09.sublinearUpperError_tendsto

