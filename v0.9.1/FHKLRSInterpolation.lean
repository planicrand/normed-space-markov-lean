import FHKLHigher
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Expand

open Finset Set Polynomial FHKL
noncomputable section
set_option maxHeartbeats 1000000
namespace FHKL.MarkovV091

private theorem coeff_comp_negX (p : ℝ[X]) (n : ℕ) :
    (p.comp (-X)).coeff n = (-1:ℝ)^n*p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp,coeff_add,hp,hq,mul_add]
  | monomial k a =>
    rw [monomial_comp,neg_pow]
    have he : C a * ((-1:ℝ[X])^k*X^k) = monomial k ((-1:ℝ)^k*a) := by
      rw [← C_1,← C_neg,← C_pow,← mul_assoc,← C_mul,mul_comm a,C_mul_X_pow_eq_monomial]
    rw [he,coeff_monomial,coeff_monomial]
    split_ifs with h
    · subst k; rfl
    · exact (mul_zero _).symm

private def oddQuotient (p : ℝ[X]) : ℝ[X] := ((p-p.comp (-X)).divX).contract 2

private theorem coeff_oddQuotient (p : ℝ[X]) (n : ℕ) :
    (oddQuotient p).coeff n = 2*p.coeff (2*n+1) := by
  rw [oddQuotient,coeff_contract (by decide : 2 ≠ 0),coeff_divX,coeff_sub,coeff_comp_negX,
    show n*2+1 = 2*n+1 by omega]
  have h : (-1:ℝ)^(2*n+1) = -1 := by rw [pow_succ,pow_mul]; norm_num
  rw [h]
  ring

private theorem oddQuotient_degree {p : ℝ[X]} {m : ℕ} (h : p.natDegree ≤ 2*m) (_hm : 0 < m) :
    (oddQuotient p).degree < m := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro n hn
  rw [coeff_oddQuotient,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < 2*n+1),mul_zero]

private theorem expand_oddQuotient (p : ℝ[X]) :
    X*expand ℝ 2 (oddQuotient p) = p-p.comp (-X) := by
  ext n
  cases n with
  | zero => simp [coeff_comp_negX]
  | succ n =>
    rw [coeff_X_mul,coeff_expand (by decide : 0 < 2),coeff_sub,coeff_comp_negX]
    split_ifs with hn
    · obtain ⟨j,rfl⟩ := hn
      rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2),coeff_oddQuotient,pow_succ,pow_mul]
      norm_num
      ring
    · have he : ∃ j, n+1 = 2*j := ⟨(n+1)/2,by omega⟩
      obtain ⟨j,hj⟩ := he
      rw [hj,pow_mul]
      norm_num

private theorem oddQuotient_eval (p : ℝ[X]) (t : ℝ) (ht : t ≠ 0) :
    (oddQuotient p).eval (t^2) = (p.eval t-p.eval (-t))/t := by
  apply (eq_div_iff ht).mpr
  have h := congrArg (eval t) (expand_oddQuotient p)
  simpa only [eval_mul,eval_X,expand_eval,eval_sub,eval_comp,eval_neg,mul_comm t] using h

def rsInterpolationCost {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {m : ℕ}
    (d : ℕ) (t : Fin m → K) : K :=
  ∑ i, ((1+t i)^d/t i)*|(∏ j ∈ univ.erase i, (-(t j)^2)/((t i)^2-(t j)^2))|

/-- A rationally checkable certificate for the finite Harris derivative bound.
Only values at the symmetric sample nodes are used; the polynomial may have degree
as large as twice the number of positive nodes. -/
theorem rsInterpolation_bound {d m : ℕ} (hm : 0 < m) (hd : d ≤ 2*m)
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) (hinj : Function.Injective t) {p : ℝ[X]}
    (hp : HarrisAdmissible d p) :
    |p.derivative.eval 0| ≤ rsInterpolationCost d t := by
  let s : Finset (Fin m) := univ
  let v (i : Fin m) := (t i)^2
  have hv : Set.InjOn v s := by
    intro i _ j _ h
    apply hinj
    dsimp only [v] at h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he|he
    · exact he
    · linarith only [he,ht i,ht j]
  let q := oddQuotient p
  have hdeg : q.degree < #s := by
    simpa only [s,card_univ,Fintype.card_fin] using oddQuotient_degree (hp.1.trans hd) hm
  have hpoly : q = Lagrange.interpolate s v (fun i => q.eval (v i)) := Lagrange.eq_interpolate hv hdeg
  have h : q.eval 0 = ∑ i ∈ s, q.eval (v i) * ∏ j ∈ s.erase i, (-(t j)^2)/((t i)^2-(t j)^2) := by
    conv_lhs => rw [hpoly]
    rw [Lagrange.interpolate_apply, eval_finset_sum]
    apply sum_congr rfl
    intro i _
    simp only [eval_mul,eval_C,Lagrange.basis,eval_prod,Lagrange.basisDivisor,eval_sub,eval_X,zero_sub,
      v,div_eq_mul_inv,mul_comm]
  have h0 : q.eval 0 = 2*p.derivative.eval 0 := by
    change (oddQuotient p).eval 0 = 2*p.derivative.eval 0
    simp only [← coeff_zero_eq_eval_zero,coeff_oddQuotient,coeff_derivative,mul_zero,zero_add,Nat.cast_zero,mul_one]
  have hg (i : Fin m) : |q.eval (v i)| ≤ 2*((1+t i)^d/t i) := by
    rw [oddQuotient_eval p (t i) (ht i).ne',abs_div,abs_of_pos (ht i)]
    have h₁ := hp.2 (t i)
    have h₂ := hp.2 (-(t i))
    rw [abs_of_pos (ht i)] at h₁
    rw [abs_neg,abs_of_pos (ht i)] at h₂
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (ht i).le
    have htri : |p.eval (t i)-p.eval (-(t i))| ≤ |p.eval (t i)|+|p.eval (-(t i))| := by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (p.eval (t i)) 0 (p.eval (-(t i)))
    exact htri.trans
      (by linarith only [h₁,h₂])
  have H : |q.eval 0| ≤ 2*rsInterpolationCost d t := by
    rw [h,rsInterpolationCost,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _)
  rw [h0,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at H
  linarith

theorem M_le_rsInterpolationCost {d m : ℕ} (hm : 0 < m) (hd : d ≤ 2*m)
    (t : Fin m → ℝ) (ht : ∀ i, 0 < t i) (hinj : Function.Injective t) :
    M d ≤ rsInterpolationCost d t := by
  change MOrder d 1 ≤ _
  unfold MOrder
  apply csSup_le (derivativeValues_nonempty _ _ _ _ (zero_harris d))
  rintro _ ⟨p,hp,rfl⟩
  exact rsInterpolation_bound hm hd t ht hinj hp

end FHKL.MarkovV091
