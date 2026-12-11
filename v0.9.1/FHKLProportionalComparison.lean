import FHKLPositiveCoefficient
import FHKLCompletionPoisson
import MarkovSublinearSaddle
import FHKLWeightedLimits
import Mathlib.Data.Real.Sqrt

open Polynomial Finset

noncomputable section
namespace FHKL.MarkovV091.Proportional
open FHKL.MarkovV09 FHKL.Completion

/-- The actual quotient of a Harris-admissible polynomial and its factor
has the sharp-enough finite bound on the real boundary. -/
theorem harris_factor_quotient_real {d : ℕ} {p : ℝ[X]} (hp : FHKL.HarrisAdmissible d p) (t : ℝ) :
    ‖(FHKL.complexify p).eval (t:ℂ) /
      (harrisSpectralFactor d).eval (t:ℂ)‖ ≤ Real.sqrt (4*(d:ℝ)+2) := by
  have hp' : ‖(FHKL.complexify p).eval (t:ℂ)‖ ≤ (1+|t|)^d := by
    have he : (FHKL.complexify p).eval (t:ℂ) = (↑(p.eval t) : ℂ) := by
      change (p.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) t) =
        (algebraMap ℝ ℂ) (p.eval t)
      rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact hp.2 t
  have hd : 0 < 4*(d:ℝ)+2 := by positivity
  have hq : (harrisSpectralFactor d).eval (t:ℂ) ≠ 0 :=
    harrisSpectralFactor_no_upper_root d (by simp)
  have hp2 := pow_le_pow_left₀ (norm_nonneg _) hp' 2
  rw [← pow_mul, mul_comm d 2] at hp2
  have hf := (div_le_iff₀ hd).mp (harrisSpectralFactor_real_sq_lower d t)
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt hd.le, norm_div, div_pow]
  exact (div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq))).mpr
    (hp2.trans (by simpa only [mul_comm] using hf))

theorem harris_factor_norm_on_circle (d : ℕ) (z : ℂ) :
    ‖(harrisSpectralFactor d).eval z‖ ≤
      ∏ i ∈ Finset.range d, (1 + ‖z‖ * cotWeight d i) := by
  rw [harrisSpectralFactor_eq_prod, Polynomial.eval_prod, norm_prod]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro i hi
  simp only [Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  refine (norm_add_le _ _).trans ?_
  simp [abs_of_pos (cotWeight_pos (Finset.mem_range.mp hi)), mul_comm]


theorem harris_factor_quotient_upper {d : ℕ} {p : ℝ[X]}
    (hp : FHKL.HarrisAdmissible d p) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖(FHKL.complexify p).eval z / (harrisSpectralFactor d).eval z‖ ≤
      Real.sqrt (4*(d:ℝ)+2) := by
  have hne : harrisSpectralFactor d ≠ 0 := by
    intro h
    exact harrisSpectralFactor_no_upper_root d (z := 0) (by simp) (by simp [h])
  apply polynomial_quotient_upper_half_plane
    (Polynomial.natDegree_map_le.trans hp.1) (harrisSpectralFactor_degree d) _ _ _ hz
  · have h : (harrisSpectralFactor d).coeff (harrisSpectralFactor d).natDegree ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr hne
    simpa only [harrisSpectralFactor_degree_eq d] using h
  · exact fun _ h => harrisSpectralFactor_no_upper_root d h
  · exact harris_factor_quotient_real hp

theorem harris_admissible_bound_complex {d : ℕ} {p : ℝ[X]}
    (hp : FHKL.HarrisAdmissible d p) (z : ℂ) :
    ‖(FHKL.complexify p).eval z‖ ≤ Real.sqrt (4*(d:ℝ)+2) *
      ∏ i ∈ Finset.range d, (1+‖z‖ * cotWeight d i) := by
  have above (w : ℂ) (hw : 0 ≤ w.im) :
      ‖(FHKL.complexify p).eval w‖ ≤ Real.sqrt (4*(d:ℝ)+2) *
        ∏ i ∈ Finset.range d, (1+‖w‖ * cotWeight d i) := by
    have h := harris_factor_quotient_upper hp hw
    rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (harrisSpectralFactor_no_upper_root d hw))] at h
    exact h.trans (mul_le_mul_of_nonneg_left (harris_factor_norm_on_circle d w)
      (Real.sqrt_nonneg _))
  by_cases h : 0 ≤ z.im
  · exact above z h
  · have hz : 0 ≤ (starRingEnd ℂ z).im := by
      simp only [Complex.conj_im]
      linarith
    simpa only [complexify_eval_conj, Complex.norm_conj] using above (starRingEnd ℂ z) hz

def cotElementary (d k : ℕ) : ℝ :=
  ∑ T ∈ (Finset.range d).powersetCard k, ∏ i ∈ T, cotWeight d i

theorem cotangent_generating_sum (d : ℕ) (r : ℝ) :
    (∏ i ∈ Finset.range d, (1+r*cotWeight d i)) =
      ∑ j ∈ Finset.range (d+1), cotElementary d j * r^j := by
  let q : ℝ[X] := ∏ i ∈ Finset.range d, (1+C (cotWeight d i)*X)
  have hq : q.natDegree ≤ d := by
    simpa only [q,Finset.card_range] using
      (positiveLogConcave_prod_affine (Finset.range d) (cotWeight d)
        (fun _ hi => cotWeight_pos (Finset.mem_range.mp hi))).1
  have he : q.eval r = ∏ i ∈ Finset.range d, (1+r * cotWeight d i) := by
    simp only [q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_comm r]
  rw [← he, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  simp only [q, coeff_prod_one_add_C_mul_X, cotElementary]

private theorem iteratedDeriv_complexify_zero (p : ℝ[X]) (k : ℕ) :
    ‖iteratedDeriv k (fun z : ℂ => (FHKL.complexify p).eval z) 0‖ =
      |(FHKL.polyDeriv k p).eval 0| := by
  rw [FHKL.MarkovV091.Weighted.iteratedDeriv_eval_complex,
    FHKL.NormMarkov.polyDeriv_eq_iterate, FHKL.complexify,
    Polynomial.iterate_derivative_map]
  simp only [Polynomial.eval_map]
  rw [← map_zero (algebraMap ℝ ℂ), Polynomial.eval₂_hom]
  exact (Complex.norm_real _).trans (Real.norm_eq_abs _)

/-- The finite upper bound for the actual real Harris extremal constant. -/
theorem MOrder_le_factorial_elementary_cot {d k : ℕ} (hk : k ≤ d) :
    FHKL.MOrder d k ≤ Real.sqrt (4*(d:ℝ)+2) * (d+1:ℝ) *
      (k.factorial:ℝ) * (∑ T ∈ (Finset.range d).powersetCard k, ∏ i ∈ T, cotWeight d i) := by
  obtain ⟨r,hr,hm⟩ := exists_cotangent_modal_radius hk
  change (∑ j ∈ Finset.range (d+1), cotElementary d j * r^j) ≤ (d+1:ℝ) * (cotElementary d k * r^k) at hm
  rw [← cotangent_generating_sum] at hm
  unfold FHKL.MOrder
  apply csSup_le (FHKL.derivativeValues_nonempty FHKL.HarrisAdmissible 0 d k (FHKL.zero_harris d))
  rintro _ ⟨p,hp,rfl⟩
  rw [← iteratedDeriv_complexify_zero]
  let c := Real.sqrt (4*(d:ℝ)+2)
  have h := norm_iteratedDeriv_le_circle hr (FHKL.complexify p).differentiable
    (M := c * (∏ i ∈ Finset.range d, (1+r*cotWeight d i))) (fun z hz => by
      have hz' : ‖z‖ = r := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
      simpa only [hz', c] using harris_admissible_bound_complex hp z) k
  refine h.trans ?_
  calc
    _ ≤ (k.factorial:ℝ) * ((c * ((d+1:ℝ) * (cotElementary d k * r^k))) / r^k) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _)) (by positivity)) (by positivity)
    _ = _ := by
      change _ = c * (d+1:ℝ) * (k.factorial:ℝ) * cotElementary d k
      field_simp [hr.ne']


theorem cotElementary_pos {d k : ℕ} (hk : k ≤ d) : 0 < cotElementary d k := by
  let q : ℝ[X] := ∏ i ∈ Finset.range d, (1+C (cotWeight d i)*X)
  have hq : PositiveLogConcave q d := by
    simpa only [q, Finset.card_range] using
      positiveLogConcave_prod_affine (Finset.range d) (cotWeight d)
        (fun _ hi => cotWeight_pos (Finset.mem_range.mp hi))
  simpa only [q, cotElementary, coeff_prod_one_add_C_mul_X] using hq.2.1 k hk

/-- The finite two-sided inequality, including both endpoint orders. -/
theorem MOrder_finite_two_sided {d k : ℕ} (hk : k ≤ d) :
    (k.factorial : ℝ) * cotElementary d k ≤ FHKL.MOrder d k ∧
    FHKL.MOrder d k ≤ Real.sqrt (4*(d:ℝ)+2) * (d+1:ℝ) *
      ((k.factorial:ℝ) * cotElementary d k) := by
  exact ⟨factorial_elementary_cot_le_MOrder d k,
    by simpa only [cotElementary, mul_assoc] using MOrder_le_factorial_elementary_cot hk⟩

/-- At finite degree the normalized logarithm of the extremal coefficient differs
from the normalized logarithm of the elementary symmetric sum by a quantified error. -/
theorem MOrder_log_coefficient_gap {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) :
    let gap := (Real.log (FHKL.MOrder d k / (k.factorial : ℝ)) -
      Real.log (cotElementary d k)) / (d:ℝ)
    0 ≤ gap ∧ gap ≤ (Real.log (Real.sqrt (4*(d:ℝ)+2) * (d+1:ℝ))) / (d:ℝ) := by
  dsimp
  have ha := cotElementary_pos hk
  have hfac : (0:ℝ) < (k.factorial:ℝ) := by positivity
  have h := MOrder_finite_two_sided hk
  have h₁ : cotElementary d k ≤ FHKL.MOrder d k / (k.factorial:ℝ) :=
    (le_div_iff₀ hfac).mpr (by simpa [mul_comm] using h.1)
  have h₂ : FHKL.MOrder d k / (k.factorial:ℝ) ≤
      (Real.sqrt (4*(d:ℝ)+2) * (d+1:ℝ)) * cotElementary d k :=
    (div_le_iff₀ hfac).mpr (by simpa only [mul_left_comm, mul_comm, mul_assoc] using h.2)
  have hpos : 0 < FHKL.MOrder d k / (k.factorial:ℝ) := ha.trans_le h₁
  constructor
  · exact div_nonneg (sub_nonneg.mpr (Real.log_le_log ha h₁)) (by positivity)
  · apply div_le_div_of_nonneg_right _ (by positivity)
    have hh := Real.log_le_log hpos h₂
    rw [Real.log_mul (by positivity) ha.ne'] at hh
    linarith

/-- The finite pressure at logarithmic radius, before taking the singular Riemann sum. -/
def cotLogPressure (d : ℕ) (u : ℝ) : ℝ :=
  (d:ℝ)⁻¹ * Real.log (∏ i ∈ Finset.range d, (1+Real.exp u * cotWeight d i))

private theorem cotProduct_pos (d : ℕ) {r : ℝ} (hr : 0 < r) :
    0 < ∏ i ∈ Finset.range d, (1+r*cotWeight d i) := by
  exact Finset.prod_pos (fun i hi =>
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr.le (cotWeight_pos (mem_range.mp hi)).le))

theorem cotLogPressure_minorant {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) (u : ℝ) :
    Real.log (cotElementary d k) / (d:ℝ) ≤
      cotLogPressure d u - ((k:ℝ)/(d:ℝ))*u := by
  have ha := cotElementary_pos hk
  have hm : cotElementary d k * (Real.exp u)^k ≤
      ∏ i ∈ Finset.range d, (1+Real.exp u*cotWeight d i) := by
    rw [cotangent_generating_sum]
    exact Finset.single_le_sum (fun j hj => mul_nonneg
      (cotElementary_pos (Nat.lt_succ_iff.mp (mem_range.mp hj))).le (by positivity))
      (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hh := Real.log_le_log (mul_pos ha (by positivity)) hm
  rw [Real.log_mul ha.ne' (by positivity), Real.log_pow, Real.log_exp] at hh
  unfold cotLogPressure
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  apply (div_le_iff₀ hd').mpr
  rw [sub_mul, inv_mul_eq_div, div_mul_cancel₀ _ hd'.ne']
  have he : (k:ℝ) / (d:ℝ) * u * (d:ℝ) = (k:ℝ) * u := by field_simp
  rw [he]
  linarith

theorem cotLogPressure_exists_modal {d k : ℕ} (hd : 0 < d) (hk : k ≤ d) :
    ∃ u : ℝ, cotLogPressure d u - ((k:ℝ)/(d:ℝ))*u ≤
      Real.log (cotElementary d k) / (d:ℝ) + Real.log (d+1:ℝ) / (d:ℝ) := by
  obtain ⟨r,hr,hm⟩ := exists_cotangent_modal_radius hk
  change (∑ j ∈ Finset.range (d+1), cotElementary d j * r^j) ≤
    (d+1:ℝ) * (cotElementary d k * r^k) at hm
  rw [← cotangent_generating_sum] at hm
  have ha := cotElementary_pos hk
  have hh := Real.log_le_log (cotProduct_pos d hr) hm
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul ha.ne' (by positivity),
    Real.log_pow] at hh
  refine ⟨Real.log r, ?_⟩
  unfold cotLogPressure
  rw [Real.exp_log hr]
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  rw [← add_div, le_div_iff₀ hd', sub_mul, inv_mul_eq_div, div_mul_cancel₀ _ hd'.ne']
  have he : (k:ℝ) / (d:ℝ) * Real.log r * (d:ℝ) = (k:ℝ) * Real.log r := by field_simp
  rw [he]
  linarith

end FHKL.MarkovV091.Proportional

#print axioms FHKL.MarkovV091.Proportional.harris_factor_quotient_real
#print axioms FHKL.MarkovV091.Proportional.harris_factor_norm_on_circle

#print axioms FHKL.MarkovV091.Proportional.harris_factor_quotient_upper
#print axioms FHKL.MarkovV091.Proportional.MOrder_le_factorial_elementary_cot
