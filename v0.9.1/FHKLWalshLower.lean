import FHKLWalshUpper
import FHKLWalshSampling

open Polynomial Finset Filter
open scoped BigOperators Topology

namespace FHKL
namespace WalshLift
open WalshSampling
noncomputable section
open Classical

def bivar (d : ℕ) (P : ℝ[X]) (u v : ℝ) : ℝ :=
  ∑ k ∈ range (d+1), P.coeff k * u^k * v^(d-k)

theorem bivar_abs_le (d : ℕ) (P : ℝ[X]) (hP : FHKLAdmissible d P) (u v : ℝ) :
    |bivar d P u v| ≤ (max |u| |v|)^d := by
  let A : Set ℝ := {y | |bivar d P u y| ≤ (max |u| |y|)^d}
  have hclosed : IsClosed A := by
    apply isClosed_le
    · unfold bivar
      fun_prop
    · fun_prop
  have hA : ({0} : Set ℝ)ᶜ ⊆ A := by
    intro y hy
    have hy0 : y ≠ 0 := by simpa using hy
    have hev := projective_eval d P (C u) (C y) 0 hP.1 (by simpa)
    simp only [projective, eval_finset_sum, eval_mul, eval_pow, eval_C] at hev
    change |bivar d P u y| ≤ (max |u| |y|)^d
    have he : bivar d P u y = y^d * P.eval (u/y) := by simpa [bivar] using hev
    have hv := abs_pos.mpr hy0
    rw [he, abs_mul, abs_pow]
    calc
      _ ≤ |y|^d * (max 1 |u/y|)^d := mul_le_mul_of_nonneg_left (hP.2 _) (by positivity)
      _ = _ := by
        rw [← mul_pow, abs_div]
        congr 1
        by_cases hu : |u| ≤ |y|
        · rw [max_eq_left ((div_le_iff₀ hv).2 (by simpa using hu)), max_eq_right hu, mul_one]
        · have hu' := le_of_not_ge hu
          rw [max_eq_right ((le_div_iff₀ hv).2 (by simpa using hu')), max_eq_left hu']
          field_simp [hv.ne']
  have hc := closure_minimal hA hclosed
  rw [(dense_compl_singleton (0 : ℝ)).closure_eq] at hc
  exact hc (Set.mem_univ v)

def rawCoeff (d N : ℕ) (P : ℝ[X]) (s : Finset (Bool × Fin N)) : ℝ :=
  ∑ k ∈ range (d+1), ∑ r ∈ good d N, if support k r = s then P.coeff k else 0

theorem rawCoeff_homogeneous (d N : ℕ) (P : ℝ[X]) :
    walshHomogeneous d (rawCoeff d N P) := by
  intro s hs
  unfold rawCoeff
  apply Finset.sum_eq_zero
  intro k _
  apply Finset.sum_eq_zero
  intro r hr
  have hi := (Finset.mem_filter.mp hr).2
  have hne : support k r ≠ s := by
    intro he
    apply hs
    rw [← he, support_card hi]
  rw [if_neg hne]

theorem rawCoeff_eval (d N : ℕ) (P : ℝ[X]) (z : Bool × Fin N → ℝ) :
    walshEval (rawCoeff d N P) z =
      ∑ k ∈ range (d+1), P.coeff k * ∑ r ∈ good d N, mon k r z := by
  unfold walshEval rawCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have hi := (Finset.mem_filter.mp hr).2
  simp_rw [ite_mul, zero_mul]
  rw [Finset.sum_eq_single (support k r)]
  · rw [if_pos rfl, prod_support hi]
    rfl
  · intro s _ hs
    exact if_neg (Ne.symm hs)
  · intro hs
    exact False.elim (hs (Finset.mem_univ _))

def mass (d : ℕ) (P : ℝ[X]) : ℝ := ∑ k ∈ range (d+1), |P.coeff k|

theorem mass_nonneg (d : ℕ) (P : ℝ[X]) : 0 ≤ mass d P := by unfold mass; positivity

def scale (d N : ℕ) (P : ℝ[X]) : ℝ := 1 + badFrac d N * mass d P

theorem scale_pos (d N : ℕ) (P : ℝ[X]) : 0 < scale d N P := by
  unfold scale
  have hh := mul_nonneg (badFrac_nonneg d N) (mass_nonneg d P)
  linarith

theorem scale_tendsto_one (d : ℕ) (P : ℝ[X]) : Tendsto (fun N => scale d N P) atTop (𝓝 1) := by
  have hh := (tendsto_const_nhds (x := (1 : ℝ))).add
    ((badFrac_tendsto_zero d).mul (tendsto_const_nhds (x := mass d P)))
  simpa [scale] using hh

def lift (d N : ℕ) (P : ℝ[X]) (s : Finset (Bool × Fin N)) : ℝ :=
  rawCoeff d N P s / (N : ℝ)^d / scale d N P

theorem lift_homogeneous (d N : ℕ) (P : ℝ[X]) :
    walshHomogeneous d (lift d N P) := by
  intro s hs
  simp [lift, rawCoeff_homogeneous d N P s hs]

theorem lift_eval (d N : ℕ) (P : ℝ[X]) (z : Bool × Fin N → ℝ) :
    walshEval (lift d N P) z = (walshEval (rawCoeff d N P) z / (N : ℝ)^d) / scale d N P := by
  unfold walshEval lift
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem lift_bounded {d N : ℕ} (hN : 0 < N) {P : ℝ[X]} (hP : FHKLAdmissible d P) :
    walshBounded (lift d N P) := by
  intro z hz
  have hNu := avg_abs_le_one hN hz true
  have hNv := avg_abs_le_one hN hz false
  have hmax0 : 0 ≤ max |avg N z true| |avg N z false| :=
    (abs_nonneg _).trans (le_max_left _ _)
  have hpow := pow_le_pow_left₀ hmax0 (max_le hNu hNv) d
  have hG : |bivar d P (avg N z true) (avg N z false)| ≤ 1 :=
    (bivar_abs_le d P hP _ _).trans (by simpa only [one_pow] using hpow)
  let B := ∑ k ∈ range (d+1), P.coeff k * ((∑ r ∈ bad d N, mon k r z)/(N:ℝ)^d)
  have hB : |B| ≤ badFrac d N * mass d P := by
    unfold B mass
    rw [Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro k _
    rw [abs_mul, mul_comm (badFrac _ _) _]
    exact mul_le_mul_of_nonneg_left (abs_bad_avg_le hN z hz) (abs_nonneg _)
  have hdiff : walshEval (rawCoeff d N P) z / (N:ℝ)^d =
      bivar d P (avg N z true) (avg N z false) - B := by
    unfold B bivar
    rw [rawCoeff_eval, Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have hsum := sum_good_add_bad (d := d) (N := N) (fun r => mon k r z)
    rw [mul_assoc, ← sum_all_mon (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) z, ← hsum, add_div]
    ring
  rw [lift_eval, hdiff, abs_div, abs_of_pos (scale_pos d N P),
    div_le_iff₀ (scale_pos d N P), one_mul]
  exact (abs_sub _ _).trans (add_le_add hG hB)

def dir (N : ℕ) (i : Bool × Fin N) : ℝ := if i.1 then 1 else -1

theorem abs_dir (N : ℕ) (i : Bool × Fin N) : |dir N i| = 1 := by
  obtain ⟨_ | _, _⟩ := i <;> norm_num [dir]

theorem lift_diagonal (d N : ℕ) (P : ℝ[X]) (t : ℝ) :
    walshEval (lift d N P) (fun i => 1 + t * dir N i) =
      (frac d N / scale d N P) * (reverse d P).eval t := by
  rw [lift_eval, rawCoeff_eval]
  have hm (k : ℕ) (hk : k ≤ d) (r : Fin d → Fin N) :
      mon k r (fun i => (1 : ℝ) + t * dir N i) = (1+t)^k * (1-t)^(d-k) := by
    unfold mon
    trans (∏ j : Fin d, if j.val < k then 1+t else 1-t)
    · apply Finset.prod_congr rfl
      intro j _
      by_cases hj : j.val < k <;> simp [tag, dir, hj, sub_eq_add_neg]
    · exact prod_tag_const hk _ _
  have hs : ∑ k ∈ range (d+1), P.coeff k * (∑ r ∈ good d N,
      mon k r (fun i => 1 + t * dir N i)) =
      ((good d N).card : ℝ) * ∑ k ∈ range (d+1),
          P.coeff k * (1+t)^k * (1-t)^(d-k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_congr rfl (fun r _ => hm k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) r)]
    simp [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hs]
  simp only [reverse, projective, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_add,
    eval_sub, eval_one, eval_X, frac]
  ring

theorem witness_eval_one_zero (d : ℕ) (h : ℝ[X]) (hh : HarrisAdmissible d h) :
    (witness d h).eval 1 = 0 := by
  have he (e : ℝ) : (forward d h e).eval 1 = h.eval 0 := by
    unfold forward
    rw [projective_eval d h _ _ 1 hh.1 (by norm_num)]
    norm_num
  simp [witness, he]

theorem lift_slope (d N : ℕ) (h : ℝ[X]) (hh : HarrisAdmissible d h) :
    (∑ i : Bool × Fin N, dir N i * walshPartial (lift d N (witness d h)) (fun _ => 1) i) =
      (frac d N / scale d N (witness d h)) * h.derivative.eval 0 := by
  have he : walshRayPoly (lift d N (witness d h)) (fun _ => 1) (dir N) =
      C (frac d N / scale d N (witness d h)) * reverse d (witness d h) := by
    apply Polynomial.funext
    intro t
    rw [walshRayPoly_eval, eval_mul, eval_C]
    exact lift_diagonal d N (witness d h) t
  rw [← walshRayPoly_derivative, he, derivative_mul, derivative_C, zero_mul, zero_add, eval_mul, eval_C,
    reverse_derivative d _ (witness_admissible d h hh).1,
    witness_derivative d h hh.1, witness_eval_one_zero d h hh]
  ring

theorem lift_abs_slope_le (d N : ℕ) (h : ℝ[X]) (hh : HarrisAdmissible d h) :
    (frac d N / scale d N (witness d h)) * |h.derivative.eval 0| ≤
      ∑ i : Bool × Fin N, |walshPartial (lift d N (witness d h)) (fun _ => 1) i| := by
  have hpos := div_nonneg (frac_nonneg d N) (scale_pos d N (witness d h)).le
  calc
    _ = |(frac d N / scale d N (witness d h)) * h.derivative.eval 0| := by
      rw [abs_mul, abs_of_nonneg hpos]
    _ = |∑ i : Bool × Fin N, dir N i * walshPartial (lift d N (witness d h)) (fun _ => 1) i| := by
      rw [lift_slope d N h hh]
    _ ≤ _ := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp [abs_mul, abs_dir])

end
end WalshLift
end FHKL
