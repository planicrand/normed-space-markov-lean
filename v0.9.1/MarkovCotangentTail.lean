import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped BigOperators Topology
open Filter
open Real

noncomputable section

namespace FHKL.MarkovV09

/-- The harmonic tail after dropping the first k weights. -/
def harmonicTail (k d : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico k d, ((j : ℝ) + 1)⁻¹

private theorem log_increment_bounds {x : ℝ} (hx : 0 < x) :
    (x + 1)⁻¹ ≤ Real.log (x + 1) - Real.log x ∧
    Real.log (x + 1) - Real.log x ≤ x⁻¹ := by
  have hx1 : 0 < x + 1 := by positivity
  have hp : 0 < (x + 1) / x := div_pos hx1 hx
  have h1 := Real.one_sub_inv_le_log_of_pos hp
  have h2 := Real.log_le_sub_one_of_pos hp
  have h1' : 1 - ((x + 1) / x)⁻¹ = (x + 1)⁻¹ := by
    rw [inv_div]
    field_simp
    ring
  have h2' : (x + 1) / x - 1 = x⁻¹ := by
    field_simp
    ring
  rw [Real.log_div hx1.ne' hx.ne', h1'] at h1
  rw [Real.log_div hx1.ne' hx.ne', h2'] at h2
  exact ⟨h1, h2⟩

/-- The discrepancy between a harmonic tail and the matching logarithm, with
a uniform bound that telescopes down to the two end reciprocals. -/
theorem harmonicTail_log_sub_le {k d : ℕ} (hk : 0 < k) (hkd : k ≤ d) :
    0 ≤ Real.log ((d : ℝ) / k) - harmonicTail k d ∧
    Real.log ((d : ℝ) / k) - harmonicTail k d ≤ (k : ℝ)⁻¹ - (d : ℝ)⁻¹ := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have aux : 0 ≤ Real.log (d : ℝ) - Real.log (k : ℝ) - harmonicTail k d ∧
      Real.log (d : ℝ) - Real.log (k : ℝ) - harmonicTail k d ≤ (k : ℝ)⁻¹ - (d : ℝ)⁻¹ := by
    induction d, hkd using Nat.le_induction with
    | base => simp [harmonicTail]
    | succ d hkd ih =>
      have hdR : 0 < (d : ℝ) := hkR.trans_le (by exact_mod_cast hkd)
      obtain ⟨h1,h2⟩ := log_increment_bounds hdR
      simp only [harmonicTail, Finset.sum_Ico_succ_top hkd, Nat.cast_succ]
      dsimp only [harmonicTail] at ih
      constructor
      · linarith [ih.1]
      · linarith [ih.2]
  have hdR : 0 < (d : ℝ) := hkR.trans_le (by exact_mod_cast hkd)
  rwa [Real.log_div hdR.ne' hkR.ne']

/-- Cotangent weights in the manuscript, indexed starting at zero. -/
def cotWeight (d j : ℕ) : ℝ := Real.cot (Real.pi * ((j : ℝ) + 1) / (2 * (d : ℝ) + 1))

def cotTail (k d : ℕ) : ℝ := ∑ j ∈ Finset.Ico k d, cotWeight d j

/-- Linear Jordan bounds give a bounded error from replacing cotangent by its
reciprocal at each point of the first quadrant. -/
theorem cot_reciprocal_bounds {x : ℝ} (hx : 0 < x) (hxp : x < Real.pi / 2) :
    0 ≤ Real.cot x ∧ x⁻¹ - 2 / Real.pi ≤ Real.cot x ∧ Real.cot x ≤ x⁻¹ := by
  have hcos := Real.cos_pos_of_mem_Ioo
    (show x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
      ⟨(neg_lt_zero.mpr Real.pi_div_two_pos).trans hx, hxp⟩)
  have hsin := Real.sin_pos_of_pos_of_lt_pi hx (hxp.trans (by linarith [Real.pi_pos]))
  have hlin := Real.one_sub_mul_le_cos hx.le hxp.le
  have htan := Real.le_tan hx.le hxp
  rw [Real.tan_eq_sin_div_cos] at htan
  have hmul := (le_div_iff₀ hcos).mp htan
  rw [Real.cot_eq_cos_div_sin]
  refine ⟨le_of_lt (div_pos hcos hsin), ?_, ?_⟩
  · calc
      x⁻¹ - 2 / Real.pi = (1 - 2 / Real.pi * x) / x := by field_simp
      _ ≤ Real.cos x / x := div_le_div_of_nonneg_right hlin hx.le
      _ ≤ Real.cos x / Real.sin x :=
        div_le_div_of_nonneg_left hcos.le hsin (Real.sin_le hx.le)
  · rw [← one_div, div_le_div_iff₀ hsin hx]
    simpa [mul_comm] using hmul

theorem cotWeight_bounds {d j : ℕ} (hjd : j < d) :
    0 ≤ cotWeight d j ∧
      ((2 * (d : ℝ) + 1) / Real.pi) * ((j : ℝ) + 1)⁻¹ - 2 / Real.pi ≤ cotWeight d j ∧
      cotWeight d j ≤ ((2 * (d : ℝ) + 1) / Real.pi) * ((j : ℝ) + 1)⁻¹ := by
  let a := Real.pi * ((j : ℝ) + 1) / (2 * (d : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have hap : a < Real.pi / 2 := by
    dsimp [a]
    apply (div_lt_iff₀ (by positivity)).mpr
    have hh : (j : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hjd
    calc
      Real.pi * ((j : ℝ) + 1) ≤ Real.pi * (d : ℝ) :=
        mul_le_mul_of_nonneg_left hh Real.pi_pos.le
      _ < Real.pi / 2 * (2 * (d : ℝ) + 1) := by linarith [Real.pi_pos]
  have heq : a⁻¹ = ((2 * (d : ℝ) + 1) / Real.pi) * ((j : ℝ) + 1)⁻¹ := by
    dsimp [a]
    rw [inv_div, div_eq_mul_inv, mul_inv, div_eq_mul_inv, mul_assoc]
  simpa only [cotWeight, ← heq, a] using cot_reciprocal_bounds ha hap

/-- Summing the pointwise reciprocal comparison without an asymptotic convention. -/
theorem cotTail_sub_harmonic_bounds {k d : ℕ} :
    0 ≤ ((2 * (d : ℝ) + 1) / Real.pi) * harmonicTail k d - cotTail k d ∧
    ((2 * (d : ℝ) + 1) / Real.pi) * harmonicTail k d - cotTail k d ≤
      ((d - k : ℕ) : ℝ) * (2 / Real.pi) := by
  rw [cotTail, harmonicTail, Finset.mul_sum, ← Finset.sum_sub_distrib]
  constructor
  · apply Finset.sum_nonneg
    intro j hj
    exact sub_nonneg.mpr (cotWeight_bounds (Finset.mem_Ico.mp hj).2).2.2
  · calc
      _ ≤ ∑ j ∈ Finset.Ico k d, 2 / Real.pi := by
        apply Finset.sum_le_sum
        intro j hj
        have hb := (cotWeight_bounds (Finset.mem_Ico.mp hj).2).2.1
        linarith
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Explicit error in the logarithmic cotangent tail, valid for every 1 ≤ k ≤ d. -/
theorem cotTail_log_sub_bounds {k d : ℕ} (hk : 0 < k) (hkd : k ≤ d) :
    0 ≤ ((2 * (d : ℝ) + 1) / Real.pi) * Real.log ((d : ℝ) / k) - cotTail k d ∧
    ((2 * (d : ℝ) + 1) / Real.pi) * Real.log ((d : ℝ) / k) - cotTail k d ≤
      ((2 * (d : ℝ) + 1) / Real.pi) * ((k : ℝ)⁻¹ - (d : ℝ)⁻¹) +
        ((d - k : ℕ) : ℝ) * (2 / Real.pi) := by
  obtain ⟨hl,hu⟩ := harmonicTail_log_sub_le hk hkd
  obtain ⟨h1,h2⟩ := cotTail_sub_harmonic_bounds (k := k) (d := d)
  have hcoef : 0 ≤ (2 * (d : ℝ) + 1) / Real.pi := by positivity
  have hl' := mul_nonneg hcoef hl
  have hu' := mul_le_mul_of_nonneg_left hu hcoef
  rw [mul_sub] at hl' hu'
  constructor <;> linarith

/-- A uniform upper bound for every weight retained in the tail. -/
def cotTailMax (k d : ℕ) : ℝ :=
  ((2 * (d : ℝ) + 1) / Real.pi) * ((k : ℝ) + 1)⁻¹

/-- Remaining available tail mass after allowing for k-1 prior picks. -/
def cotTailAvailable (k d : ℕ) : ℝ :=
  cotTail k d - ((k - 1 : ℕ) : ℝ) * cotTailMax k d

theorem cotWeight_le_cotTailMax {k d j : ℕ} (hj : j ∈ Finset.Ico k d) :
    0 ≤ cotWeight d j ∧ cotWeight d j ≤ cotTailMax k d := by
  obtain ⟨hkj,hjd⟩ := Finset.mem_Ico.mp hj
  obtain ⟨h0,_,h1⟩ := cotWeight_bounds hjd
  refine ⟨h0, h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hkj)

theorem cotTailAvailable_log_sub_bounds {k d : ℕ} (hk : 0 < k) (hkd : k ≤ d) :
    0 ≤ ((2 * (d : ℝ) + 1) / Real.pi) * Real.log ((d : ℝ) / k) - cotTailAvailable k d ∧
    ((2 * (d : ℝ) + 1) / Real.pi) * Real.log ((d : ℝ) / k) - cotTailAvailable k d ≤
      4 * (d : ℝ) := by
  obtain ⟨h1,h2⟩ := cotTail_log_sub_bounds hk hkd
  let a : ℝ := (2 * (d : ℝ) + 1) / Real.pi
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hkR : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hdR : 1 ≤ (d : ℝ) := hkR.trans (by exact_mod_cast hkd)
  have hpi : 2 ≤ Real.pi := Real.two_le_pi
  have ha' : a ≤ 3 * (d : ℝ) / 2 := by
    dsimp [a]
    apply (div_le_iff₀ Real.pi_pos).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hpi) (show 0 ≤ (d : ℝ) by positivity)]
  have hrecip : (k : ℝ)⁻¹ - (d : ℝ)⁻¹ ≤ 1 := by
    have hinv : (k : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hkR
    linarith [inv_nonneg.mpr (show 0 ≤ (d : ℝ) by positivity)]
  have hh := mul_le_mul_of_nonneg_left hrecip ha
  change a * ((k : ℝ)⁻¹ - (d : ℝ)⁻¹) ≤ a * 1 at hh
  have hcount : ((d - k : ℕ) : ℝ) * (2 / Real.pi) ≤ (d : ℝ) := by
    have hc : ((d - k : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d k
    exact (mul_le_of_le_one_right (by positivity) ((div_le_one Real.pi_pos).mpr hpi)).trans hc
  have hdrop0 : 0 ≤ ((k - 1 : ℕ) : ℝ) * cotTailMax k d := by unfold cotTailMax; positivity
  have hdrop : ((k - 1 : ℕ) : ℝ) * cotTailMax k d ≤ a := by
    have hk' : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (Nat.sub_le k 1).trans (Nat.le_succ k)
    dsimp [cotTailMax]
    change ((k - 1 : ℕ) : ℝ) * (a * ((k : ℝ) + 1)⁻¹) ≤ a
    rw [show ((k - 1 : ℕ) : ℝ) * (a * ((k : ℝ) + 1)⁻¹) =
      a * (((k - 1 : ℕ) : ℝ) / ((k : ℝ) + 1)) by ring]
    exact mul_le_of_le_one_right ha ((div_le_one (by positivity)).mpr hk')
  change 0 ≤ a * Real.log ((d : ℝ) / k) - cotTailAvailable k d ∧
    a * Real.log ((d : ℝ) / k) - cotTailAvailable k d ≤ 4 * (d : ℝ)
  change 0 ≤ a * Real.log ((d : ℝ) / k) - cotTail k d at h1
  change a * Real.log ((d : ℝ) / k) - cotTail k d ≤
    a * ((k : ℝ)⁻¹ - (d : ℝ)⁻¹) + ((d - k : ℕ) : ℝ) * (2 / Real.pi) at h2
  unfold cotTailAvailable
  constructor <;> nlinarith only [h1,h2,ha',hh,hcount,hdrop0,hdrop]

/-- Passing from k/d → 0 through reciprocal and logarithm. -/
theorem tendsto_sublinear_log {k : ℕ → ℕ}
    (hk : ∀ᶠ d in atTop, 0 < k d)
    (hsub : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => Real.log ((d : ℝ) / (k d : ℝ))) atTop atTop := by
  have hpos : ∀ᶠ d in atTop, 0 < (k d : ℝ) / (d : ℝ) := by
    filter_upwards [hk, eventually_ge_atTop (1 : ℕ)] with d hkd hd
    exact div_pos (by exact_mod_cast hkd) (by exact_mod_cast hd)
  have ht : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsub, hpos⟩
  simpa only [Function.comp_def, inv_div] using
    Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp ht)

/-- Asymptotic normalization of the tail mass *after* allowing for distinct
choices. This also implies eventual positivity of the remaining mass. -/
theorem cotTailAvailable_tendsto {k : ℕ → ℕ}
    (hk : ∀ᶠ d in atTop, 0 < k d)
    (hkd : ∀ᶠ d in atTop, k d ≤ d)
    (hsub : Tendsto (fun d : ℕ => (k d : ℝ) / (d : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun d : ℕ => cotTailAvailable (k d) d /
      ((d : ℝ) * Real.log ((d : ℝ) / (k d : ℝ)))) atTop (𝓝 (2 / Real.pi)) := by
  let L := fun d : ℕ => Real.log ((d : ℝ) / (k d : ℝ))
  have hL : Tendsto L atTop atTop := tendsto_sublinear_log hk hsub
  have hLp : ∀ᶠ d in atTop, 0 < L d := hL.eventually (eventually_gt_atTop (0 : ℝ))
  have hinv := (tendsto_inv_atTop_zero.comp hL).const_mul (4 : ℝ)
  have htop : Tendsto (fun d : ℕ => 2 / Real.pi + (1 / Real.pi) * (d : ℝ)⁻¹)
      atTop (𝓝 (2 / Real.pi)) := by
    simpa using (tendsto_inverse_atTop_nhds_zero_nat.const_mul (1 / Real.pi)).const_add (2 / Real.pi)
  have hbot : Tendsto (fun d : ℕ => 2 / Real.pi + (1 / Real.pi) * (d : ℝ)⁻¹ - 4 * (L d)⁻¹)
      atTop (𝓝 (2 / Real.pi)) := by
    simpa only [Function.comp_def, mul_zero, sub_zero] using htop.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hbot htop ?_ ?_
  · filter_upwards [hk,hkd,hLp] with d hk' hkd' hLp'
    have hd : 0 < (d : ℝ) := by exact_mod_cast hk'.trans_le hkd'
    apply (le_div_iff₀ (mul_pos hd hLp')).mpr
    have heq : (2 / Real.pi + (1 / Real.pi) * (d : ℝ)⁻¹ - 4 * (L d)⁻¹) *
        ((d : ℝ) * L d) = ((2 * (d : ℝ) + 1) / Real.pi) * L d - 4 * (d : ℝ) := by
      field_simp [hd.ne',hLp'.ne',Real.pi_ne_zero]
    rw [heq]
    exact sub_le_comm.mp (cotTailAvailable_log_sub_bounds hk' hkd').2
  · filter_upwards [hk,hkd,hLp] with d hk' hkd' hLp'
    have hd : 0 < (d : ℝ) := by exact_mod_cast hk'.trans_le hkd'
    apply (div_le_iff₀ (mul_pos hd hLp')).mpr
    have heq : (2 / Real.pi + (1 / Real.pi) * (d : ℝ)⁻¹) *
        ((d : ℝ) * L d) = ((2 * (d : ℝ) + 1) / Real.pi) * L d := by
      field_simp [hd.ne',Real.pi_ne_zero]
    rw [heq]
    exact sub_nonneg.mp (cotTailAvailable_log_sub_bounds hk' hkd').1

end FHKL.MarkovV09

#print axioms FHKL.MarkovV09.harmonicTail_log_sub_le
#print axioms FHKL.MarkovV09.cotWeight_bounds
#print axioms FHKL.MarkovV09.cotTail_log_sub_bounds

#print axioms FHKL.MarkovV09.cotTailAvailable_log_sub_bounds
#print axioms FHKL.MarkovV09.cotTailAvailable_tendsto

