import FHKLHigher

/-! Paper Remark 5.2: finite-degree contradiction to the printed equation (3.6).
No appeal to the asymptotic theorem. -/
open Polynomial
noncomputable section
namespace FHKL

def rsWeight3 (t : ℝ) : ℝ := (|t|^3 + (1 + |t|)^3)⁻¹

def rsMonicNorms : Set ℝ := {r | ∃ b : ℝ, 0 ≤ r ∧
    ∀ t : ℝ, rsWeight3 t * |t+b| ≤ r}

def rsE1 : ℝ := sInf rsMonicNorms

theorem rsWeight_half : rsWeight3 (1/2) = 2/7 := by norm_num [rsWeight3]
theorem rsWeight_neg_half : rsWeight3 (-(1/2)) = 2/7 := by norm_num [rsWeight3]

theorem rsE1_member_lower {r : ℝ} (hr : r ∈ rsMonicNorms) : 1/7 ≤ r := by
  obtain ⟨b, _, hb⟩ := hr
  have hp := hb (1/2)
  have hm := hb (-(1/2))
  rw [rsWeight_half] at hp
  rw [rsWeight_neg_half] at hm
  have h₁ := le_abs_self ((1:ℝ)/2+b)
  have h₂ := neg_le_abs (-(1/2:ℝ)+b)
  linarith

theorem rsMonicNorms_nonempty : rsMonicNorms.Nonempty := by
  refine ⟨1, 0, by norm_num, ?_⟩
  intro t
  have hn := abs_nonneg t
  have hd : 0 < |t|^3 + (1+|t|)^3 := by positivity
  simp only [rsWeight3, add_zero]
  rw [mul_comm, ← div_eq_mul_inv]
  apply (div_le_iff₀ hd).2
  have hq : 0 ≤ |t|^2 := sq_nonneg _
  have hc : 0 ≤ |t|^3 := pow_nonneg hn _
  nlinarith

theorem rsE1_lower : 1/7 ≤ rsE1 :=
  le_csInf rsMonicNorms_nonempty (fun _ hr => rsE1_member_lower hr)

def rsQuadratic : ℝ[X] := C 3 * X^2

theorem rsQuadratic_admissible : HarrisAdmissible 3 rsQuadratic := by
  constructor
  · unfold rsQuadratic
    exact Polynomial.natDegree_mul_le.trans (by simp)
  · intro t
    simp only [rsQuadratic, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, abs_mul, abs_pow]
    norm_num
    rw [← sq_abs t]
    nlinarith [abs_nonneg t, pow_nonneg (abs_nonneg t) 3]

theorem rsQuadratic_second : (polyDeriv 2 rsQuadratic).eval 0 = 6 := by
  norm_num [polyDeriv, rsQuadratic, Polynomial.derivative_mul, Polynomial.derivative_pow]

theorem rs_M32_ge_six : 6 ≤ MOrder 3 2 := by
  apply le_csSup (MOrder_bdd 3 2)
  exact ⟨rsQuadratic, rsQuadratic_admissible, by rw [rsQuadratic_second]; norm_num⟩

/-- The printed formula in RS Lemma 7 fails already at m=3. -/
theorem rs_printed_lemma7_false : MOrder 3 2 ≠ 1 / (2 * rsE1) := by
  have he := rsE1_lower
  have hp : 0 < 2 * rsE1 := by linarith
  have hu : 1 / (2 * rsE1) ≤ 7/2 := by
    apply (div_le_iff₀ hp).2
    linarith
  intro h
  linarith [rs_M32_ge_six]

end FHKL
end
