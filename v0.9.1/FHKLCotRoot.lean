import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

open Finset
namespace FHKL

private noncomputable def cotHalfTerm (d k : ℕ) : ℝ :=
  Real.cos (Real.pi * (k : ℝ) / (2 * (d : ℝ) + 1)) /
  Real.sin (Real.pi * (k : ℝ) / (2 * (d : ℝ) + 1)) / 2

private theorem cotHalfTerm_nonneg {d k : ℕ} (hk : k ≤ d) :
    0 ≤ cotHalfTerm d k := by
  unfold cotHalfTerm
  have hdp : 0 < 2 * (d : ℝ) + 1 := by positivity
  have ha : 0 ≤ Real.pi * (k : ℝ) / (2 * (d : ℝ) + 1) := by positivity
  have hb : Real.pi * (k : ℝ) / (2 * (d : ℝ) + 1) ≤ Real.pi / 2 := by
    apply (div_le_iff₀ hdp).2
    have hk' : (k : ℝ) ≤ d := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_left hk' Real.pi_pos.le, Real.pi_pos]
  exact div_nonneg (div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hb⟩)
    (Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos]))) (by norm_num)

private theorem cotHalfTerm_lower {m k : ℕ} (hk0 : 1 ≤ k) (hk : k ≤ m) :
    (m : ℝ) / (Real.pi * (k : ℝ)) ≤ cotHalfTerm (2*m) k := by
  have hkp : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
  have hden : 0 < 2 * ((2*m : ℕ) : ℝ) + 1 := by positivity
  let a : ℝ := Real.pi * (k : ℝ) / (2 * ((2*m : ℕ) : ℝ) + 1)
  have ha : 0 < a := by dsimp [a]; positivity
  have ha3 : a ≤ Real.pi / 3 := by
    dsimp [a]
    apply (div_le_iff₀ hden).2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left hk' Real.pi_pos.le,
      mul_nonneg Real.pi_pos.le (Nat.cast_nonneg m : 0 ≤ (m : ℝ)), Real.pi_pos]
  have hsin : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hcos : (1 : ℝ) / 2 ≤ Real.cos a := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi ha.le (by linarith [Real.pi_pos]) ha3
  change (m : ℝ) / (Real.pi * (k : ℝ)) ≤ Real.cos a / Real.sin a / 2
  have hb : 2 * (m : ℝ) / (Real.pi * (k : ℝ)) * Real.sin a ≤ 1 / 2 := by
    calc
      _ ≤ 2 * (m : ℝ) / (Real.pi * (k : ℝ)) * a :=
        mul_le_mul_of_nonneg_left (Real.sin_le ha.le) (by positivity)
      _ = 2 * (m : ℝ) / (2 * ((2*m : ℕ) : ℝ) + 1) := by
        dsimp [a]
        field_simp [Real.pi_pos.ne', hkp.ne', hden.ne']
      _ ≤ 1 / 2 := by
        apply (div_le_iff₀ hden).2
        push_cast
        linarith
  rw [le_div_iff₀ (show (0:ℝ)<2 by norm_num), le_div_iff₀ hsin]
  convert hb.trans hcos using 1
  ring

private theorem harmonic_sum_ge_log (m : ℕ) :
    Real.log ((m : ℝ) + 1) ≤ ∑ k ∈ Icc 1 m, ((k : ℝ)⁻¹) := by
  have h := log_add_one_le_harmonic m
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  exact h

/-- Finite even-degree bound, independent of the asymptotic estimate. -/
theorem cotSum_even_lower (m : ℕ) :
    (m : ℝ) / Real.pi * Real.log ((m : ℝ) + 1) ≤
      ∑ k ∈ Finset.Icc 1 (2*m), (Real.cos (Real.pi * (k : ℝ) / (2 * ((2*m : ℕ) : ℝ) + 1)) /
        Real.sin (Real.pi * (k : ℝ) / (2 * ((2*m : ℕ) : ℝ) + 1))) / 2 := by
  change _ ≤ ∑ k ∈ Icc 1 (2*m), cotHalfTerm (2*m) k
  calc
    (m : ℝ) / Real.pi * Real.log ((m : ℝ) + 1) ≤ ((m : ℝ) / Real.pi) * ∑ k ∈ Icc 1 m, ((k : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (harmonic_sum_ge_log m) (by positivity)
    _ = ∑ k ∈ Icc 1 m, (m : ℝ) / (Real.pi * (k : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ ∑ k ∈ Icc 1 m, cotHalfTerm (2*m) k :=
      Finset.sum_le_sum (fun k hk => cotHalfTerm_lower (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
    _ ≤ ∑ k ∈ Icc 1 (2*m), cotHalfTerm (2*m) k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
        (fun k hk _ => cotHalfTerm_nonneg (Finset.mem_Icc.mp hk).2)

theorem cotSum_unbounded (C : ℝ) (D : ℕ) :
    ∃ d : ℕ, D ≤ d ∧ C * (d : ℝ) <
      ∑ k ∈ Finset.Icc 1 d, (Real.cos (Real.pi * (k : ℝ) / (2 * (d : ℝ) + 1)) /
        Real.sin (Real.pi * (k : ℝ) / (2 * (d : ℝ) + 1))) / 2 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (D : ℝ) (Real.exp (2 * Real.pi * C)))
  have hmD : D < m := by exact_mod_cast (le_max_left (D : ℝ) (Real.exp (2 * Real.pi * C))).trans_lt hm
  have hme : Real.exp (2 * Real.pi * C) < (m : ℝ) :=
    (le_max_right (D : ℝ) (Real.exp (2 * Real.pi * C))).trans_lt hm
  have hmp : 0 < (m : ℝ) := (Real.exp_pos _).trans hme
  have hlog : 2 * Real.pi * C < Real.log ((m : ℝ) + 1) := by
    calc
      _ = Real.log (Real.exp (2 * Real.pi * C)) := (Real.log_exp _).symm
      _ < Real.log ((m : ℝ) + 1) := Real.log_lt_log (Real.exp_pos _) (by linarith)
  refine ⟨2*m, by omega, ?_⟩
  change C * ((2*m : ℕ) : ℝ) < ∑ k ∈ Icc 1 (2*m), cotHalfTerm (2*m) k
  calc
    _ < ((m : ℝ) / Real.pi) * Real.log ((m : ℝ) + 1) := by
      push_cast
      have h := mul_lt_mul_of_pos_left hlog (show 0 < (m : ℝ) / Real.pi by positivity)
      convert h using 1
      field_simp [Real.pi_pos.ne']
    _ ≤ ((m : ℝ) / Real.pi) * ∑ k ∈ Icc 1 m, ((k : ℝ)⁻¹) :=
      mul_le_mul_of_nonneg_left (harmonic_sum_ge_log m) (by positivity)
    _ = ∑ k ∈ Icc 1 m, (m : ℝ) / (Real.pi * (k : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ ≤ ∑ k ∈ Icc 1 m, cotHalfTerm (2*m) k :=
      Finset.sum_le_sum (fun k hk => cotHalfTerm_lower (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
    _ ≤ ∑ k ∈ Icc 1 (2*m), cotHalfTerm (2*m) k :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun k hk => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
        (fun k hk _ => cotHalfTerm_nonneg (Finset.mem_Icc.mp hk).2)

end FHKL
