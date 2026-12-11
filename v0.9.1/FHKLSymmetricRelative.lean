import MarkovSublinear
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

open Finset PowerSeries
open scoped BigOperators Nat

noncomputable section
namespace FHKL.MarkovV09

set_option maxHeartbeats 900000

private abbrev S := PowerSeries ℂ

private def expo (b : ℂ) : S := PowerSeries.rescale b (PowerSeries.exp ℂ)

private theorem coeff_expo (b : ℂ) (n : ℕ) :
    PowerSeries.coeff n (expo b) = b ^ n / (n.factorial : ℂ) := by
  simp [expo, PowerSeries.coeff_rescale, div_eq_mul_inv]

private theorem expo_add (a b : ℂ) : expo a * expo b = expo (a + b) :=
  PowerSeries.exp_mul_exp_eq_exp_add a b

private theorem expo_zero : expo 0 = 1 := by simp [expo]

private def aff (b : ℂ) : S := 1 + PowerSeries.C b * PowerSeries.X

private def remFactor (b : ℂ) : S := expo (-b) * aff b

private theorem remFactor_zero (b : ℂ) :
    PowerSeries.coeff 0 (remFactor b) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff]
  rw [remFactor, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_expo]
  simp [aff]

private theorem remFactor_succ (b : ℂ) (n : ℕ) :
    PowerSeries.coeff (n+1) (remFactor b) =
      -(n : ℂ) * (-b)^(n+1) / ((n+1).factorial : ℂ) := by
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hs : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  unfold remFactor aff
  rw [mul_add, mul_one, map_add, ← mul_assoc]
  conv_lhs => rhs; rw [show (PowerSeries.X : S) = PowerSeries.X^1 by simp]
  rw [PowerSeries.coeff_mul_X_pow', if_pos (show 1 ≤ n+1 by omega)]
  simp only [Nat.add_sub_cancel, PowerSeries.coeff_mul_C, coeff_expo,
    Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  field_simp
  ring

private def mass (k : ℕ) (x : ℝ) (f : S) :=
  ∑ n ∈ range (k+1), ‖PowerSeries.coeff n f‖ * x^n

private theorem mass_nonneg (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (f : S) :
    0 ≤ mass k x f :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hx _)

private theorem mass_mul_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (f g : S) :
    mass k x (f*g) ≤ mass k x f * mass k x g := by
  let v (p : ℕ × ℕ) := (‖PowerSeries.coeff p.1 f‖ * x^p.1) *
    (‖PowerSeries.coeff p.2 g‖ * x^p.2)
  let R := range (k+1) ×ˢ range (k+1)
  have hv (p : ℕ × ℕ) : 0 ≤ v p := by dsimp [v]; positivity
  have hi (n : ℕ) (hn : n ∈ range (k+1)) :
      (Finset.antidiagonal n) = R.filter (fun p => p.1 + p.2 = n) := by
    ext p
    simp only [Finset.mem_antidiagonal, mem_filter, R, mem_product, mem_range]
    have hn' := mem_range.mp hn
    omega
  calc
    _ ≤ ∑ n ∈ range (k+1), ∑ p ∈ Finset.antidiagonal n, v p := by
      apply sum_le_sum
      intro n hn
      rw [PowerSeries.coeff_mul]
      calc
        _ ≤ (∑ p ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖) * x^n :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hx _)
        _ = _ := by
          rw [sum_mul]
          apply sum_congr rfl
          intro p hp
          have he := Finset.mem_antidiagonal.mp hp
          simp only [v, norm_mul, ← he, pow_add]
          ring
    _ = ∑ n ∈ range (k+1), ∑ p ∈ R, if p.1 + p.2 = n then v p else 0 := by
      apply sum_congr rfl
      intro n hn
      rw [hi n hn, sum_filter]
    _ ≤ ∑ p ∈ R, v p := by
      rw [sum_comm]
      apply sum_le_sum
      intro p hp
      by_cases hm : p.1 + p.2 ∈ range (k+1)
      · rw [sum_eq_single_of_mem _ hm]
        · simp
        · intro n hn hne
          simp [Ne.symm hne]
      · have h0 : ∀ n ∈ range (k+1), p.1 + p.2 ≠ n := by
          intro n hn he
          exact hm (he ▸ hn)
        simp only [sum_congr rfl (fun n hn => if_neg (h0 n hn)), sum_const_zero]
        exact hv p
    _ = _ := by
      simp only [R, v, sum_product, ← mul_sum, ← sum_mul, mass]

private theorem mass_one (k : ℕ) (x : ℝ) : mass k x 1 = 1 := by
  unfold mass
  rw [sum_eq_single_of_mem 0 (by simp)]
  · simp
  · intro n hn he
    simp [PowerSeries.coeff_one, he]

private theorem norm_remFactor_succ_le (b : ℂ) (n : ℕ) :
    ‖PowerSeries.coeff (n+1) (remFactor b)‖ ≤ (1/2 : ℝ) * ‖b‖^(n+1) := by
  rw [remFactor_succ, norm_div, norm_mul, norm_neg, norm_pow, norm_neg]
  simp only [Complex.norm_natCast]
  have hn : (0 : ℝ) < ((n+1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos (n+1)
  have h : (2 : ℝ) * n ≤ ((n+1).factorial : ℝ) := by
    cases n with
    | zero => norm_num
    | succ n =>
      rw [Nat.factorial_succ, Nat.cast_mul]
      push_cast
      have hstrong : (n+1) ≤ (n+1).factorial := Nat.self_le_factorial (n+1)
      have hc : ((n+1 : ℕ) : ℝ) ≤ ((n+1).factorial : ℝ) := by exact_mod_cast hstrong
      push_cast at hc
      have h2 : (2 : ℝ) ≤ (n : ℝ)+1+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      nlinarith [mul_le_mul h2 hc (by positivity) (by positivity)]
  have h' : (n : ℝ) / ((n+1).factorial : ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hn).2
    linarith
  convert mul_le_mul_of_nonneg_right h' (pow_nonneg (norm_nonneg b) (n+1)) using 1; ring

private theorem geom_half_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) (n : ℕ) :
    (∑ i ∈ range n, t^i) ≤ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ']
    have he : ∑ i ∈ range n, t^(i+1) = t * ∑ i ∈ range n, t^i := by
      simp [pow_succ', mul_sum]
    rw [he, pow_zero]
    nlinarith [mul_le_mul ht' ih (sum_nonneg fun i _ => pow_nonneg ht i) (by norm_num : 0 ≤ (1/2 : ℝ))]

private theorem mass_remFactor_le (k : ℕ) {x : ℝ} (hx : 0 ≤ x) (b : ℂ)
    (hb : ‖b‖ * x ≤ 1/2) : mass k x (remFactor b) ≤ Real.exp ((‖b‖ * x)^2) := by
  have ht : 0 ≤ ‖b‖ * x := by positivity
  have h0 : ‖PowerSeries.coeff 0 (remFactor b)‖ * x^0 = 1 := by rw [remFactor_zero]; simp
  have h1 : ‖PowerSeries.coeff 1 (remFactor b)‖ * x^1 = 0 := by
    rw [show (1 : ℕ) = 0+1 by rfl, remFactor_succ]
    simp
  apply le_trans _ (Real.add_one_le_exp _)
  rw [add_comm]
  unfold mass
  cases k with
  | zero => rw [show 0+1 = 1 by rfl, sum_range_one, h0]
            linarith [sq_nonneg (‖b‖ * x)]
  | succ k =>
    rw [sum_range_succ', h0, sum_range_succ', h1, add_zero]
    have h :
        (∑ i ∈ range k, ‖PowerSeries.coeff (i+1+1) (remFactor b)‖ * x^(i+1+1)) ≤
          ((‖b‖ * x)^2 / 2) * ∑ i ∈ range k, (‖b‖ * x)^i := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      calc
        _ ≤ ((1/2 : ℝ) * ‖b‖^(i+1+1)) * x^(i+1+1) :=
          mul_le_mul_of_nonneg_right (norm_remFactor_succ_le b (i+1)) (by positivity)
        _ = _ := by rw [mul_assoc, ← mul_pow, show i+1+1 = 2+i by omega, pow_add]; ring
    linarith [h, mul_le_mul_of_nonneg_left (geom_half_bound ht hb k)
      (by positivity : 0 ≤ (‖b‖ * x)^2 / 2)]


private def removed {ι : Type*} (s : Finset ι) (b : ι → ℂ) : S :=
  ∏ i ∈ s, remFactor (b i)

private theorem removed_zero {ι : Type*} (s : Finset ι) (b : ι → ℂ) :
    PowerSeries.coeff 0 (removed s b) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, removed, map_prod]
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, remFactor_zero, prod_const_one]

private theorem removed_decomp {ι : Type*} (s : Finset ι) (b : ι → ℂ) :
    expo (∑ i ∈ s, b i) * removed s b = ∏ i ∈ s, aff (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [removed, expo_zero]
  | insert i s hi ih =>
    rw [sum_insert hi, ← expo_add, removed, prod_insert hi, prod_insert hi]
    change _ * (_ * removed s b) = _
    rw [← ih, remFactor]
    have h : expo (b i) * expo (-b i) = 1 := by simp [expo_add, expo_zero]
    calc
      _ = (expo (b i) * expo (-b i)) * (aff (b i) * (expo (∑ j ∈ s, b j) * removed s b)) := by ac_rfl
      _ = _ := by rw [h, one_mul]

private theorem removed_mass_le {ι : Type*} (s : Finset ι) (b : ι → ℂ) (k : ℕ) {x : ℝ}
    (hx : 0 ≤ x) (hb : ∀ i ∈ s, ‖b i‖ * x ≤ 1/2) :
    mass k x (removed s b) ≤ Real.exp (∑ i ∈ s, (‖b i‖ * x)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [removed, mass_one]
  | insert i s hi ih =>
    rw [sum_insert hi, Real.exp_add, removed, prod_insert hi]
    change mass k x (remFactor (b i) * removed s b) ≤ _
    apply (mass_mul_le k hx _ _).trans
    exact mul_le_mul (mass_remFactor_le k hx _ (hb i (mem_insert_self ..)))
      (ih fun j hj => hb j (mem_insert_of_mem hj)) (mass_nonneg k hx _)
      (Real.exp_pos _).le

private theorem factorial_ratio_bound (k j : ℕ) (hj : j ≤ k) {p : ℝ} (hp : 0 < p) :
    ((k.factorial : ℝ) / ((k-j).factorial : ℝ)) * p^(k-j) ≤ p^k * ((k : ℝ)/p)^j := by
  have hfac (n : ℕ) : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have heq : (k.factorial : ℝ) / ((k-j).factorial : ℝ) = (k.descFactorial j : ℝ) := by
    rw [div_eq_iff (hfac _)]
    exact_mod_cast (Nat.factorial_mul_descFactorial hj).symm.trans (Nat.mul_comm ..)
  have hle : (k.descFactorial j : ℝ) ≤ (k : ℝ)^j := by
    exact_mod_cast Nat.descFactorial_le_pow k j
  rw [heq]
  refine (mul_le_mul_of_nonneg_right hle (by positivity)).trans_eq ?_
  rw [div_pow, ← mul_div_assoc, eq_div_iff (pow_ne_zero _ hp.ne')]
  calc
    _ = (k : ℝ)^j * p^((k-j)+j) := by rw [pow_add, mul_assoc]
    _ = _ := by rw [Nat.sub_add_cancel hj, mul_comm]

/-- The finite-order relative error bound in the elementary symmetric functions lemma.
The coefficient mass argument uses the factors `exp(-b_i X) (1+b_i X)` directly. -/
theorem paper_elementary_symmetric_relative {ι : Type*} (s : Finset ι) (b : ι → ℂ)
    (k : ℕ) (B : ℝ) (hp : (∑ i ∈ s, b i) ≠ 0) (_hk : 1 ≤ k)
    (hb : ∀ i ∈ s, ‖b i‖ ≤ B) (hsmall : (k : ℝ) * B ≤ ‖∑ i ∈ s, b i‖ / 2) :
    ‖(k.factorial : ℂ) * (∑ t ∈ s.powersetCard k, ∏ i ∈ t, b i) -
      (∑ i ∈ s, b i)^k‖ ≤
      ‖∑ i ∈ s, b i‖^k *
        (Real.exp ((k : ℝ)^2 * (∑ i ∈ s, ‖b i‖^2) / ‖∑ i ∈ s, b i‖^2) - 1) := by
  classical
  let p := ∑ i ∈ s, b i
  let x := (k : ℝ) / ‖p‖
  let H := removed s b
  have hp' : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hxb : ∀ i ∈ s, ‖b i‖ * x ≤ 1/2 := by
    intro i hi
    dsimp [x]
    rw [← mul_div_assoc, div_le_iff₀ hp']
    calc
      _ ≤ B * (k : ℝ) := mul_le_mul_of_nonneg_right (hb i hi) (by positivity)
      _ ≤ _ := by simpa [mul_comm, div_eq_mul_inv] using hsmall
  have heq : PowerSeries.coeff k (H * expo p) =
      ∑ t ∈ s.powersetCard k, ∏ i ∈ t, b i := by
    rw [mul_comm, removed_decomp]
    have he (z : ℂ) : aff z = ((1 + Polynomial.C z * Polynomial.X : Polynomial ℂ) : S) := by
      simp [aff]
    simp_rw [he]
    change PowerSeries.coeff k (∏ i ∈ s, Polynomial.coeToPowerSeries.ringHom
      (1 + Polynomial.C (b i) * Polynomial.X)) = _
    rw [← map_prod]
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]
    exact coeff_prod_one_add_C_mul_X s b k
  have hcoeff0 : PowerSeries.coeff 0 H = 1 := removed_zero s b
  let T := (range (k+1)).erase 0
  have hsplit : (k.factorial : ℂ) * (∑ t ∈ s.powersetCard k, ∏ i ∈ t, b i) - p^k =
      ∑ j ∈ T, (k.factorial : ℂ) *
        (PowerSeries.coeff j H * (p^(k-j) / ((k-j).factorial : ℂ))) := by
    rw [← heq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_expo]
    rw [← sum_erase_add _ _ (by simp : 0 ∈ range (k+1)), Nat.sub_zero, hcoeff0, one_mul,
      mul_add, mul_sum]
    have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hf, add_sub_cancel_right]
  have hmass : (∑ j ∈ T, ‖PowerSeries.coeff j H‖ * x^j) = mass k x H - 1 := by
    unfold mass
    rw [← sum_erase_add _ _ (by simp : 0 ∈ range (k+1)), hcoeff0]
    simp [T]
  have hsum : (∑ i ∈ s, (‖b i‖ * x)^2) =
      (k : ℝ)^2 * (∑ i ∈ s, ‖b i‖^2) / ‖p‖^2 := by
    simp_rw [mul_pow, ← sum_mul]
    dsimp [x]
    rw [div_pow]
    ring
  change ‖(k.factorial : ℂ) * (∑ t ∈ s.powersetCard k, ∏ i ∈ t, b i) - p^k‖ ≤
      ‖p‖^k * (Real.exp ((k : ℝ)^2 * (∑ i ∈ s, ‖b i‖^2) / ‖p‖^2) - 1)
  rw [hsplit, ← hsum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ j ∈ T, ‖p‖^k * (‖PowerSeries.coeff j H‖ * x^j) := by
      apply sum_le_sum
      intro j hj
      have hj' : j ≤ k := by have := mem_range.mp (mem_of_mem_erase hj); omega
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      calc
        _ = ‖PowerSeries.coeff j H‖ *
            (((k.factorial : ℝ) / ((k-j).factorial : ℝ)) * ‖p‖^(k-j)) := by ring
        _ ≤ ‖PowerSeries.coeff j H‖ * (‖p‖^k * x^j) :=
          mul_le_mul_of_nonneg_left (factorial_ratio_bound k j hj' hp') (norm_nonneg _)
        _ = _ := by ring
    _ = ‖p‖^k * (mass k x H - 1) := by rw [← mul_sum, hmass]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub_right (removed_mass_le s b k hx hxb) 1)
      (by positivity)

end FHKL.MarkovV09
