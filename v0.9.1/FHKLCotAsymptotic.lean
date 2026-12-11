import FHKLHigher
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-! Section 2: quantitative second term for the explicit witness. -/
open Polynomial Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace FHKL

def mesh (d : ℕ) : ℝ := Real.pi / (2 * (d:ℝ) + 1)
def cotRemainder (t : ℝ) : ℝ := Real.cos t / Real.sin t - t⁻¹
def cotRemainderSum (d : ℕ) : ℝ :=
  mesh d * ∑ j ∈ Finset.Icc 1 d, cotRemainder (mesh d * (j:ℝ))

/-- Missing analytic input: the quantitative Riemann sum. -/
def CotRiemannEstimate : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 1 ≤ d →
    |cotRemainderSum d - Real.log (2 / Real.pi)| ≤ C * mesh d

theorem harmonic_error (d : ℕ) (hd : 1 ≤ d) :
    |(harmonic d : ℝ) - Real.log (d:ℝ) - Real.eulerMascheroniConstant| ≤ (d:ℝ)⁻¹ := by
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have h₁ := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant d
  have h₂ := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' d
  simp [Real.eulerMascheroniSeq] at h₁
  simp [Real.eulerMascheroniSeq', show d ≠ 0 by omega] at h₂
  have hlog : Real.log ((d:ℝ)+1) - Real.log (d:ℝ) ≤ (d:ℝ)⁻¹ := by
    have he : ((d:ℝ)+1)/(d:ℝ) = 1 + (d:ℝ)⁻¹ := by field_simp
    rw [← Real.log_div (by positivity) hd0.ne', he]
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + (d:ℝ)⁻¹ by positivity)]
  rw [abs_of_nonneg (by linarith : 0 ≤ (harmonic d : ℝ) - Real.log (d:ℝ) - Real.eulerMascheroniConstant)]
  linarith

theorem mesh_pos (d : ℕ) : 0 < mesh d := by unfold mesh; positivity

theorem root_slope_decomposition (d : ℕ) :
    2 * mesh d * (RootWitness.P d).derivative.eval 1 =
      (harmonic d : ℝ) + cotRemainderSum d := by
  rw [RootWitness.P_derivative]
  unfold cotRemainderSum cotRemainder
  have hm := (mesh_pos d).ne'
  have hh : (harmonic d : ℝ) = ∑ j ∈ Finset.Icc 1 d, ((j:ℝ)⁻¹) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  have he (j : ℕ) : mesh d * (j:ℝ) = Real.pi * (j:ℝ) / (2*(d:ℝ)+1) := by
    unfold mesh
    ring
  calc
    _ = ∑ j ∈ Finset.Icc 1 d, mesh d * (Real.cos (mesh d * (j:ℝ)) / Real.sin (mesh d * (j:ℝ))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [he j]
      ring
    _ = (∑ j ∈ Finset.Icc 1 d, ((j:ℝ)⁻¹)) +
        mesh d * ∑ j ∈ Finset.Icc 1 d,
          (Real.cos (mesh d * (j:ℝ)) / Real.sin (mesh d * (j:ℝ)) - (mesh d * (j:ℝ))⁻¹) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hj0 : (j:ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by have := (Finset.mem_Icc.mp hj).1; omega)
      have hinv : mesh d * (mesh d * (j:ℝ))⁻¹ = (j:ℝ)⁻¹ := by
        field_simp [hm, hj0]
      rw [mul_sub, hinv]
      ring
    _ = _ := by rw [hh]

theorem root_slope_mesh_error (hR : CotRiemannEstimate) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 1 ≤ d →
      |2 * mesh d * (RootWitness.P d).derivative.eval 1 -
        (Real.log (d:ℝ) + Real.eulerMascheroniConstant + Real.log (2/Real.pi))|
      ≤ (d:ℝ)⁻¹ + C * mesh d := by
  obtain ⟨C,hC,h⟩ := hR
  refine ⟨C,hC,?_⟩
  intro d hd
  rw [root_slope_decomposition]
  have he : (harmonic d : ℝ) + cotRemainderSum d -
      (Real.log (d:ℝ) + Real.eulerMascheroniConstant + Real.log (2/Real.pi)) =
      ((harmonic d : ℝ) - Real.log (d:ℝ) - Real.eulerMascheroniConstant) +
      (cotRemainderSum d - Real.log (2/Real.pi)) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (harmonic_error d hd) (h d hd))

/-- The paper's O(log d) statement, with 1+log d at d=1. -/
def RootSecondTerm : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ d : ℕ, 1 ≤ d →
  |(RootWitness.P d).derivative.eval 1 - (d:ℝ)/Real.pi *
    (Real.log (d:ℝ) + Real.eulerMascheroniConstant + Real.log (2/Real.pi))|
    ≤ C * (1 + Real.log (d:ℝ))

/-- Convert the exact mesh error into the stated two-term O(log d) formula. -/
theorem root_second_term_of_riemann (hR : CotRiemannEstimate) : RootSecondTerm := by
  obtain ⟨C,hC,h⟩ := root_slope_mesh_error hR
  let b : ℝ := Real.eulerMascheroniConstant + Real.log (2/Real.pi)
  let A : ℝ := 3/(2*Real.pi) + C/2
  let B : ℝ := A + (1+|b|)/(2*Real.pi)
  refine ⟨B, by dsimp [B,A]; positivity, ?_⟩
  intro d hd
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have ha := mesh_pos d
  have hb : 0 < 2 * mesh d := by positivity
  let T := Real.log (d:ℝ) + b
  let v := (RootWitness.P d).derivative.eval 1
  have h0 : |2 * mesh d * v - T| ≤ (d:ℝ)⁻¹ + C*mesh d := by
    simpa [v,T,b,add_assoc] using h d hd
  have he : |v - T/(2*mesh d)| ≤ ((d:ℝ)⁻¹+C*mesh d)/(2*mesh d) := by
    apply (le_div_iff₀ hb).2
    have hmul : 2*mesh d*(v-T/(2*mesh d)) = 2*mesh d*v-T := by
      field_simp [ha.ne']
    rw [← hmul, abs_mul, abs_of_pos hb] at h0
    rwa [mul_comm |v-T/(2*mesh d)| (2*mesh d)]
  have hratio : ((d:ℝ)⁻¹+C*mesh d)/(2*mesh d) ≤ A := by
    have hi : (d:ℝ)⁻¹ ≤ 1 := by
      rw [← one_div]
      exact (div_le_iff₀ hd0).2 (by linarith)
    have heq : ((d:ℝ)⁻¹+C*mesh d)/(2*mesh d) =
        (2+(d:ℝ)⁻¹)/(2*Real.pi)+C/2 := by
      unfold mesh
      field_simp [hd0.ne', Real.pi_pos.ne']
    rw [heq]
    dsimp [A]
    have hdiv := div_le_div_of_nonneg_right (show 2+(d:ℝ)⁻¹ ≤ 3 by linarith) (show 0 ≤ 2*Real.pi by positivity)
    linarith
  have hdiff : T/(2*mesh d) - (d:ℝ)/Real.pi*T = T/(2*Real.pi) := by
    unfold mesh
    field_simp [Real.pi_pos.ne']
    ring
  have hlog : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg hd1
  have hT : |T| ≤ Real.log (d:ℝ)+|b| := by
    dsimp [T]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hlog])
  have hsplit : v - (d:ℝ)/Real.pi*T = (v-T/(2*mesh d)) + T/(2*Real.pi) := by linarith
  have hbound : |v - (d:ℝ)/Real.pi*T| ≤ A + (Real.log (d:ℝ)+|b|)/(2*Real.pi) := by
    rw [hsplit]
    apply (abs_add_le _ _).trans
    rw [abs_div, abs_of_pos (show 0 < 2*Real.pi by positivity)]
    exact add_le_add (he.trans hratio) (div_le_div_of_nonneg_right hT (by positivity))
  change |v - (d:ℝ)/Real.pi*(Real.log (d:ℝ)+Real.eulerMascheroniConstant+Real.log (2/Real.pi))| ≤ _
  rw [show Real.log (d:ℝ)+Real.eulerMascheroniConstant+Real.log (2/Real.pi) = T by simp [T,b,add_assoc]]
  apply hbound.trans
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hfac : 0 ≤ (1+|b|)/(2*Real.pi) := by positivity
  have hdiv : (Real.log (d:ℝ)+|b|)/(2*Real.pi) ≤
      ((1+|b|)*(1+Real.log (d:ℝ)))/(2*Real.pi) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [mul_nonneg (abs_nonneg b) hlog]
  have hA' : A ≤ A*(1+Real.log (d:ℝ)) := by nlinarith [mul_nonneg hA hlog]
  dsimp [B]
  calc
    _ ≤ A*(1+Real.log (d:ℝ)) + ((1+|b|)*(1+Real.log (d:ℝ)))/(2*Real.pi) := add_le_add hA' hdiv
    _ = _ := by ring

end FHKL
end
