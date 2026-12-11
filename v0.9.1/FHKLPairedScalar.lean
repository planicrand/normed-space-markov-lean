import FHKLPairedFactor
import FHKLPlanarDirectional

open Polynomial Complex
open scoped ComplexConjugate
noncomputable section
namespace FHKL.MarkovV091.Paired
open FHKL.MarkovV091.Spectral
open FHKL.RootWitness

def sliceAdmissible (W : ℝ → ℝ) (d : ℕ) (p : ℝ[X]) : Prop :=
  p.natDegree ≤ d ∧ ∀ t : ℝ, |p.eval t| ≤ W t^d

def pairValues (W : ℝ → ℝ) (d j : ℕ) : Set ℝ :=
  {x | ∃ p : ℝ[X], sliceAdmissible W d p ∧ x = |(p * reflect p).coeff (2*j)|}

def pairedScalar (W : ℝ → ℝ) (d j : ℕ) : ℝ := sSup (pairValues W d j)

theorem pairValues_nonempty {W : ℝ → ℝ} (hW : ∀ t, 0 ≤ W t) (d j : ℕ) :
    (pairValues W d j).Nonempty := by
  refine ⟨0,0,⟨by simp,fun t => ?_⟩,by simp⟩
  simpa using pow_nonneg (hW t) d

private theorem coeff_bound_by_directional
    {W : ℝ → ℝ} (hW : ∀ t, 0 < W t) {d k : ℕ} {p : ℝ[X]}
    (hp : sliceAdmissible W d p) :
    |p.coeff k| ≤ directionalCoefficient W d k := by
  unfold directionalCoefficient FHKL.MarkovV091.Weighted.jet
  have hfac : (0:ℝ) < k.factorial := by positivity
  apply (le_div_iff₀ hfac).mpr
  apply le_csSup (FHKL.MarkovV091.Weighted.jet_bddAbove _ _ _ _)
  refine ⟨p,⟨hp.1,?_⟩,?_⟩
  · intro t
    change _ ≤ Real.exp ((d:ℝ)*Real.log (W t))
    rw [Real.exp_nat_mul, Real.exp_log (hW t)]
    exact hp.2 t
  · rw [FHKL.NormMarkov.polyDeriv_eq_iterate, ← Polynomial.coeff_zero_eq_eval_zero,
      Polynomial.coeff_iterate_derivative, zero_add, Nat.descFactorial_self,
      nsmul_eq_mul,abs_mul,abs_of_pos hfac,mul_comm]

theorem reflect_natDegree {R : Type*} [CommRing R] [Nontrivial R] [NoZeroDivisors R] (p : R[X]) :
    (reflect p).natDegree = p.natDegree := by
  change (p.comp (-X)).natDegree = p.natDegree
  rw [natDegree_comp,natDegree_neg,natDegree_X,mul_one]

/-- The quotient argument for the *same* real polynomial evaluated at both
reflected points. -/
theorem paired_coefficient_le {W : ℝ → ℝ} (hW : ∀ t, 0 < W t)
    {d j : ℕ} {q : ℂ[X]} {A : ℝ[X]} {B r : ℝ}
    (hB : 1 ≤ B) (hr : 0 < r) (hd : q.natDegree = d)
    (hq : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0)
    (hb : ∀ t : ℝ, B⁻¹ * W t ^ d ≤ ‖q.eval (t:ℂ)‖)
    (hcircle : ∀ z : ℂ, ‖(reflectConjProduct q).eval z‖ ≤ A.eval ‖z‖)
    {p : ℝ[X]} (hp : sliceAdmissible W d p) :
    |(p * reflect p).coeff (2*j)| ≤ B^2 * A.eval r / r^(2*j) := by
  let V : ℝ → ℝ := fun t => Real.sqrt (W t * W (-t))
  have hV (t : ℝ) : 0 < V t := Real.sqrt_pos.mpr (mul_pos (hW t) (hW (-t)))
  have hVpow (t : ℝ) : V t ^ (2*d) = W t^d * W (-t)^d := by
    dsimp [V]
    rw [pow_mul,Real.sq_sqrt (mul_nonneg (hW t).le (hW (-t)).le),mul_pow]
  have hp' : sliceAdmissible V (2*d) (p * reflect p) := by
    refine ⟨Polynomial.natDegree_mul_le.trans ?_,?_⟩
    · rw [reflect_natDegree,two_mul]; exact add_le_add hp.1 hp.1
    · intro t
      rw [Polynomial.eval_mul,reflect_eval,abs_mul,hVpow]
      exact mul_le_mul (hp.2 t) (hp.2 (-t)) (abs_nonneg _) (pow_nonneg (hW t).le _)
  have hB₀ := zero_lt_one.trans_le hB
  have hD : (reflectConjProduct q).natDegree = 2*d :=
    (reflectConjProduct_natDegree (fun h => by have hh := hq 0 (by simp); simp [h] at hh)).trans
      (congrArg (fun a : ℕ => 2*a) hd)
  have hb' (t : ℝ) : (B^2)⁻¹ * V t ^(2*d) ≤ ‖(reflectConjProduct q).eval (t:ℂ)‖ := by
    rw [hVpow, reflectConjProduct_eval,norm_mul,Complex.norm_conj,Complex.conj_ofReal]
    have h := mul_le_mul (hb t) (hb (-t)) (mul_nonneg (inv_nonneg.mpr hB₀.le) (pow_nonneg (hW (-t)).le _)) (norm_nonneg _)
    rw [Complex.ofReal_neg] at h
    convert h using 1
    rw [← inv_pow, pow_two]
    ring
  exact (coeff_bound_by_directional hV hp').trans
    (directionalCoefficient_le_factor hV (one_le_pow₀ hB) hr hD
      (reflectConjProduct_zeroFree hq) hb' hcircle)

private def realPoly (q : ℂ[X]) : ℝ[X] := imPoly (C I * q)

private theorem realPoly_coeff (q : ℂ[X]) (j : ℕ) :
    (realPoly q).coeff j = (q.coeff j).re := by
  simp [realPoly, Polynomial.coeff_C_mul, Complex.mul_im]

private theorem realPoly_admissible {q : ℂ[X]} {W : ℝ → ℝ} {d : ℕ}
    (hd : q.natDegree ≤ d) (hb : ∀ t : ℝ, ‖q.eval (t:ℂ)‖ ≤ W t^d) :
    sliceAdmissible W d (realPoly q) := by
  refine ⟨(imPoly_degree _).trans ((natDegree_C_mul_le _ _).trans hd),?_⟩
  intro t
  rw [realPoly, imPoly_eval,eval_mul,eval_C,Complex.mul_im]
  simp only [I_re, zero_mul, I_im, one_mul, zero_add]
  exact (Complex.abs_re_le_norm _).trans (hb t)

private theorem imPoly_admissible {q : ℂ[X]} {W : ℝ → ℝ} {d : ℕ}
    (hd : q.natDegree ≤ d) (hb : ∀ t : ℝ, ‖q.eval (t:ℂ)‖ ≤ W t^d) :
    sliceAdmissible W d (imPoly q) :=
  ⟨(imPoly_degree _).trans hd, fun t => by rw [imPoly_eval]; exact (Complex.abs_im_le_norm _).trans (hb t)⟩

private theorem reflect_complexify (p : ℝ[X]) :
    reflect (FHKL.complexify p) = FHKL.complexify (reflect p) := by
  change (p.map (algebraMap ℝ ℂ)).comp (-X) = (p.comp (-X)).map (algebraMap ℝ ℂ)
  rw [Polynomial.map_comp]
  simp

private theorem sum_real_im_parts (q : ℂ[X]) :
    q = FHKL.complexify (realPoly q) + C I * FHKL.complexify (imPoly q) := by
  ext j
  rw [coeff_add,coeff_C_mul,FHKL.complexify,coeff_map,FHKL.complexify,coeff_map,
    realPoly_coeff,imPoly_coeff]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

private theorem reflect_conj_parts (q : ℂ[X]) :
    reflect (q.map (starRingEnd ℂ)) =
      reflect (FHKL.complexify (realPoly q)) - C I * reflect (FHKL.complexify (imPoly q)) := by
  ext j
  simp only [coeff_reflect, coeff_map, coeff_sub, coeff_C_mul, FHKL.complexify,
    realPoly_coeff, imPoly_coeff]
  apply Complex.ext
  · simp [Complex.mul_re,Complex.mul_im,
      ← mul_assoc]
  · simp [Complex.mul_re,Complex.mul_im, ← mul_assoc]
    ring

theorem paired_lower_two_witness {q : ℂ[X]} (j : ℕ) :
    ‖(reflectConjProduct q).coeff (2*j)‖ ≤
      |(realPoly q * reflect (realPoly q)).coeff (2*j)| +
      |(imPoly q * reflect (imPoly q)).coeff (2*j)| := by
  have hsplit : (reflectConjProduct q).coeff (2*j) =
      (FHKL.complexify (realPoly q) * reflect (FHKL.complexify (realPoly q))).coeff (2*j) +
      (FHKL.complexify (imPoly q) * reflect (FHKL.complexify (imPoly q))).coeff (2*j) := by
    unfold reflectConjProduct
    nth_rw 1 [sum_real_im_parts q]
    rw [reflect_conj_parts q]
    exact even_coeff_paired_split _ _ _
  rw [hsplit, reflect_complexify,reflect_complexify]
  simp only [FHKL.complexify, ← Polynomial.map_mul, Polynomial.coeff_map]
  exact (norm_add_le _ _).trans_eq (by simp [Complex.norm_real,Real.norm_eq_abs])

theorem pairedScalar_sandwich {W : ℝ → ℝ} (hW : ∀ t, 0 < W t)
    {d j : ℕ} {q : ℂ[X]} {A : ℝ[X]} {B r : ℝ}
    (hB : 1 ≤ B) (hr : 0 < r) (hd : q.natDegree = d)
    (hq : ∀ z : ℂ, 0 ≤ z.im → q.eval z ≠ 0)
    (hb : ∀ t : ℝ, B⁻¹ * W t ^ d ≤ ‖q.eval (t:ℂ)‖ ∧ ‖q.eval (t:ℂ)‖ ≤ W t^d)
    (_hA : StrictlyPositiveCoefficients A)
    (hval : ∀ z : ℂ, (A.map Complex.ofRealHom).eval z = (reflectConjProduct q).eval (I*z))
    (hcircle : ∀ z : ℂ, ‖(reflectConjProduct q).eval z‖ ≤ A.eval ‖z‖) :
    A.coeff (2*j) ≤ 2 * pairedScalar W d j ∧
      pairedScalar W d j ≤ B^2 * A.eval r / r^(2*j) := by
  have hbnd : ∀ x ∈ pairValues W d j, x ≤ B^2 * A.eval r / r^(2*j) := by
    rintro x ⟨p,hp,rfl⟩
    exact paired_coefficient_le hW hB hr hd hq (fun t => (hb t).1) hcircle hp
  have hBdd : BddAbove (pairValues W d j) := ⟨_,hbnd⟩
  refine ⟨?_,csSup_le (pairValues_nonempty (fun t => (hW t).le) d j) hbnd⟩
  have hp := le_csSup hBdd ⟨_,realPoly_admissible hd.le (fun t => (hb t).2),rfl⟩
  have hi := le_csSup hBdd ⟨_,imPoly_admissible hd.le (fun t => (hb t).2),rfl⟩
  have hl := paired_lower_two_witness (q := q) j
  rw [← rotated_coeff_eq hval] at hl
  have hAl := le_abs_self (A.coeff (2*j))
  unfold pairedScalar
  linarith

end FHKL.MarkovV091.Paired
