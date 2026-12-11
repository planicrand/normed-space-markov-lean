import FHKLAnalytic

/-! The finite cosine-zero sets and the coefficient comparison used in the
residue proof of Bernstein's inequality. -/

open scoped BigOperators
noncomputable section
namespace FHKL.Completion

private def bernNode (k : ℤ) : ℂ :=
  Complex.ofReal (((k : ℝ) + 1/2) * Real.pi)

/-- Cosine zeros strictly inside the circle of radius `nπ`. -/
def bernNodes (n : ℕ) : Finset ℂ :=
  (Finset.Ico (-(n : ℤ)) (n : ℤ)).image bernNode

private theorem bernNode_eq (k : ℤ) :
    bernNode k = (2 * (k : ℂ) + 1) * (Real.pi : ℂ) / 2 := by
  unfold bernNode
  push_cast
  ring

private theorem bernNode_norm (k : ℤ) :
    ‖bernNode k‖ = |(k : ℝ) + 1/2| * Real.pi := by
  rw [bernNode, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos]

theorem bernNodes_cos {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n) :
    Complex.cos a = 0 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  exact Complex.cos_eq_zero_iff.mpr ⟨k, bernNode_eq k⟩

theorem bernNodes_ball {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n) :
    a ∈ Metric.ball 0 ((n : ℝ) * Real.pi) := by
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Ico.mp hk
  have h₁ : -(n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk₁
  have hk' : k + 1 ≤ (n : ℤ) := by omega
  have h₂ : (k : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hk'
  rw [Metric.mem_ball, dist_zero_right, bernNode_norm]
  apply (mul_lt_mul_iff_left₀ Real.pi_pos).mpr
  rw [abs_lt]
  constructor <;> linarith

theorem bernNodes_mem_of_cos_zero_closedBall {n : ℕ} {a : ℂ}
    (hcos : Complex.cos a = 0) (ha : a ∈ Metric.closedBall 0 ((n : ℝ) * Real.pi)) :
    a ∈ bernNodes n := by
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hea : a = bernNode k := hk.trans (bernNode_eq k).symm
  rw [hea] at ha ⊢
  rw [Metric.mem_closedBall, dist_zero_right, bernNode_norm] at ha
  have hh := (mul_le_mul_iff_left₀ Real.pi_pos).mp ha
  obtain ⟨hl, hu⟩ := abs_le.mp hh
  apply Finset.mem_image.mpr
  refine ⟨k, Finset.mem_Ico.mpr ⟨?_, ?_⟩, rfl⟩
  · by_contra! h
    have hi : k + 1 ≤ -(n : ℤ) := by omega
    have hr : (k : ℝ) + 1 ≤ -(n : ℝ) := by exact_mod_cast hi
    linarith
  · by_contra! h
    have hr : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    linarith

theorem bernNodes_im_zero {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n) :
    a.im = 0 := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
  simp [bernNode]

theorem bernNodes_nonzero {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n) :
    a ≠ 0 := by
  intro h
  subst a
  simpa using bernNodes_cos ha

private theorem bernNodes_deriv_cos_norm {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n) :
    ‖deriv Complex.cos a‖ = 1 := by
  rw [Complex.deriv_cos]
  rcases Complex.cos_eq_zero_iff_sin_eq.mp (bernNodes_cos ha) with h | h <;> simp [h]

private theorem bernNodes_inv_sq_coe {n : ℕ} {a : ℂ} (ha : a ∈ bernNodes n) :
    ((‖a‖⁻¹ ^ 2 : ℝ) : ℂ) = (a ^ 2)⁻¹ := by
  have hr : (a.re : ℂ) = a := by
    apply Complex.ext
    · simp
    · simp [bernNodes_im_zero ha]
  calc
    _ = ((‖((a.re : ℂ))‖⁻¹ ^ 2 : ℝ) : ℂ) := by rw [hr]
    _ = ((a.re : ℂ)^2)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
      push_cast
      rfl
    _ = _ := by rw [hr]

/-- The sine test function attains the sum of absolute values of the
Bernstein coefficients, with all terms having the same sign. -/
theorem bernNodes_sine_sum (n : ℕ) :
    (∑ a ∈ bernNodes n, Complex.sin a / deriv Complex.cos a / a^2) =
      - ((∑ a ∈ bernNodes n, ‖a‖⁻¹ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hsin : Complex.sin a ≠ 0 := by
    rcases Complex.cos_eq_zero_iff_sin_eq.mp (bernNodes_cos ha) with h | h <;> simp [h]
  rw [Complex.deriv_cos, div_neg, div_self hsin, bernNodes_inv_sq_coe ha]
  simp [div_eq_mul_inv]

/-- The sum for a candidate entire function is dominated in norm by the
sum of absolute values attained by sine. -/
theorem bernNodes_norm_sum_le (n : ℕ) (F : ℂ → ℂ)
    (hF : ∀ z, ‖F z‖ ≤ Real.exp |z.im|) :
    ‖∑ a ∈ bernNodes n, F a / deriv Complex.cos a / a^2‖ ≤
      ∑ a ∈ bernNodes n, ‖a‖⁻¹ ^ 2 := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  have h := hF a
  rw [bernNodes_im_zero ha, abs_zero, Real.exp_zero] at h
  rw [norm_div, norm_div, bernNodes_deriv_cos_norm ha, div_one, norm_pow, inv_pow]
  simpa only [one_div] using div_le_div_of_nonneg_right h (sq_nonneg ‖a‖)

end FHKL.Completion
