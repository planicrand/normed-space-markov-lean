import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Filmus–Hatami–Keller–Lifshitz conjecture, Definition 5.5

For the unconditional v0.2 refutation, import FHKLDirect.
The only external mathematical inputs to the asymptotic corollaries are explicit
propositions `RSLower` and `RSUpper`, from Révész–Sarantopoulos (2003), Thm 1.
The projective transfer itself is intended to depend only on Mathlib.
-/

open Polynomial Finset Filter Set
open scoped BigOperators Topology

noncomputable section
namespace FHKL

/-- The weighted class from Harris–Markov's extremal problem. -/
def HarrisAdmissible (d : ℕ) (h : Polynomial ℝ) : Prop :=
  h.natDegree ≤ d ∧ ∀ x : ℝ, |h.eval x| ≤ (1 + |x|)^d

/-- Definition 5.5, using `(max 1 |x|)^d = max 1 (|x|^d)`.
The growth condition in the paper itself forces the degree bound. -/
def FHKLAdmissible (d : ℕ) (P : Polynomial ℝ) : Prop :=
  P.natDegree ≤ d ∧ ∀ x : ℝ, |P.eval x| ≤ (max 1 |x|)^d

/-- Homogenize h to degree d and substitute U,V. No rational function is
introduced at the exceptional point V=0. -/
def projective (d : ℕ) (h U V : Polynomial ℝ) : Polynomial ℝ :=
  ∑ k ∈ Finset.range (d+1), C (h.coeff k) * U^k * V^(d-k)

theorem projective_degree (d : ℕ) (h U V : Polynomial ℝ)
    (hu : U.natDegree ≤ 1) (hv : V.natDegree ≤ 1) :
    (projective d h U V).natDegree ≤ d := by
  unfold projective
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  have hk' : k ≤ d := by have := Finset.mem_range.mp hk; omega
  have hU : (U^k).natDegree ≤ k := by
    calc
      _ ≤ k * U.natDegree := by
        exact Polynomial.natDegree_pow_le
      _ ≤ k * 1 := Nat.mul_le_mul_left _ hu
      _ = k := Nat.mul_one _
  have hV : (V^(d-k)).natDegree ≤ d-k := by
    calc
      _ ≤ (d-k) * V.natDegree := by
        exact Polynomial.natDegree_pow_le
      _ ≤ (d-k) * 1 := Nat.mul_le_mul_left _ hv
      _ = d-k := Nat.mul_one _
  calc
    _ ≤ (C (h.coeff k) * U^k).natDegree + (V^(d-k)).natDegree :=
      Polynomial.natDegree_mul_le
    _ ≤ (C (h.coeff k)).natDegree + (U^k).natDegree +
          (V^(d-k)).natDegree := Nat.add_le_add_right Polynomial.natDegree_mul_le _
    _ ≤ d := by simp only [Polynomial.natDegree_C]; omega

theorem projective_eval (d : ℕ) (h U V : Polynomial ℝ) (x : ℝ)
    (hd : h.natDegree ≤ d) (hv : V.eval x ≠ 0) :
    (projective d h U V).eval x = (V.eval x)^d * h.eval (U.eval x / V.eval x) := by
  unfold projective
  rw [Polynomial.eval_finset_sum,
      Polynomial.eval_eq_sum_range' (p := h) (Nat.lt_succ_of_le hd) (U.eval x / V.eval x), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ d := by have := Finset.mem_range.mp hk; omega
  have hpow : (V.eval x)^d = (V.eval x)^k * (V.eval x)^(d-k) := by
    rw [← pow_add, Nat.add_sub_of_le hk']
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, div_pow]
  rw [hpow]
  field_simp [hv]

/-- Differentiation of the projective formula at any point where V=1. -/
theorem projective_derivative_unit (d : ℕ) (h U V : Polynomial ℝ) (x : ℝ)
    (hd : h.natDegree ≤ d) (hv : V.eval x = 1) :
    (projective d h U V).derivative.eval x =
      (d : ℝ) * V.derivative.eval x * h.eval (U.eval x) +
      h.derivative.eval (U.eval x) *
        (U.derivative.eval x - U.eval x * V.derivative.eval x) := by
  have hv0 : V.eval x ≠ 0 := by rw [hv]; norm_num
  have hquot := (U.hasDerivAt x).div (V.hasDerivAt x) hv0
  have hcomp := (h.hasDerivAt (U.eval x / V.eval x)).comp x hquot
  have hprod := ((V.hasDerivAt x).pow d).mul hcomp
  have hEq : (fun y : ℝ => (projective d h U V).eval y) =ᶠ[𝓝 x]
      (fun y : ℝ => (V.eval y)^d * h.eval (U.eval y / V.eval y)) := by
    filter_upwards [V.continuous.continuousAt.eventually_ne hv0] with y hy
    exact projective_eval d h U V y hd hy
  have hder := (hprod.congr_of_eventuallyEq hEq).deriv
  rw [← ((projective d h U V).hasDerivAt x).deriv]
  rw [hder]
  simp [hv]

/-- Extend a continuous inequality from the complement of a singleton. -/
private theorem bound_off_point (P : Polynomial ℝ) (w : ℝ → ℝ)
    (hw : Continuous w) (a : ℝ)
    (h : ∀ x : ℝ, x ≠ a → |P.eval x| ≤ w x) :
    ∀ x : ℝ, |P.eval x| ≤ w x := by
  let A : Set ℝ := {x | |P.eval x| ≤ w x}
  have hclosed : IsClosed A := isClosed_le P.continuous.abs hw
  have hsub : ({a} : Set ℝ)ᶜ ⊆ A := by
    intro x hx
    exact h x (by simpa using hx)
  have hcl := closure_minimal hsub hclosed
  rw [(dense_compl_singleton a).closure_eq] at hcl
  intro x
  exact hcl (Set.mem_univ x)

private theorem abs_pair (x : ℝ) :
    |x-1| + |x+1| = 2 * max 1 |x| := by
  rcases le_total x (-1 : ℝ) with hx | hx
  · rw [abs_of_nonpos (show x-1 ≤ 0 by linarith),
        abs_of_nonpos (show x+1 ≤ 0 by linarith),
        abs_of_nonpos (show x ≤ 0 by linarith),
        max_eq_right (show (1:ℝ) ≤ -x by linarith)]
    ring
  · rcases le_total x 1 with hx1 | hx1
    · have hxabs : |x| ≤ 1 := abs_le.mpr ⟨hx, hx1⟩
      rw [abs_of_nonpos (show x-1 ≤ 0 by linarith),
          abs_of_nonneg (show 0 ≤ x+1 by linarith), max_eq_left hxabs]
      ring
    · rw [abs_of_nonneg (show 0 ≤ x-1 by linarith),
          abs_of_nonneg (show 0 ≤ x+1 by linarith),
          abs_of_nonneg (show 0 ≤ x by linarith), max_eq_right hx1]
      ring

private theorem max_abs_pair (x : ℝ) :
    max |1+x| |1-x| = 1 + |x| := by
  apply le_antisymm
  · apply max_le
    · simpa using (abs_add_le (1:ℝ) x)
    · simpa using (abs_sub (1:ℝ) x)
  · rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      calc
        1+x = |1+x| := (abs_of_nonneg (by linarith)).symm
        _ ≤ _ := le_max_left _ _
    · rw [abs_of_nonpos hx]
      calc
        1 + -x = |1-x| := by rw [abs_of_nonneg (show 0 ≤ 1-x by linarith)]; ring
        _ ≤ _ := le_max_right _ _

/-- Forward projective map, with either choice of sign for the numerator. -/
def forward (d : ℕ) (h : Polynomial ℝ) (e : ℝ) : Polynomial ℝ :=
  projective d h (C (e/2) * (X-1)) (C (1/2) * (X+1))

private theorem forward_degree (d : ℕ) (h : Polynomial ℝ) (e : ℝ) :
    (forward d h e).natDegree ≤ d := by
  unfold forward
  apply projective_degree
  · calc
      _ ≤ (C (e/2)).natDegree + ((X : Polynomial ℝ)-1).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 1 := by
        simp only [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · calc
      _ ≤ (C (1/2 : ℝ)).natDegree + ((X : Polynomial ℝ)+1).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 1 := by
        simp only [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_add_le _ _).trans (by simp)

theorem forward_admissible (d : ℕ) (h : Polynomial ℝ) (e : ℝ)
    (hh : HarrisAdmissible d h) (he : |e| = 1) :
    FHKLAdmissible d (forward d h e) := by
  refine ⟨forward_degree d h e, ?_⟩
  apply bound_off_point _ (fun x => (max 1 |x|)^d) (by fun_prop) (-1)
  intro x hx
  let u : ℝ := e/2 * (x-1)
  let v : ℝ := 1/2 * (x+1)
  have hv : v ≠ 0 := by dsimp [v]; intro heq; apply hx; linarith
  have hEval : (forward d h e).eval x = v^d * h.eval (u/v) := by
    unfold forward
    rw [projective_eval d h _ _ x hh.1 (by simpa [v] using hv)]
    simp [u, v]
  have hsum : |v| + |u| = max 1 |x| := by
    dsimp [u, v]
    rw [abs_mul, abs_mul, abs_div, abs_div, he]
    norm_num
    linarith [abs_pair x]
  rw [hEval, abs_mul, abs_pow]
  calc
    _ ≤ |v|^d * (1+|u/v|)^d := mul_le_mul_of_nonneg_left (hh.2 _) (by positivity)
    _ = (|v|+|u|)^d := by
      rw [← mul_pow, abs_div]
      congr 1
      field_simp [abs_ne_zero.mpr hv]
    _ = _ := by rw [hsum]

theorem forward_derivative (d : ℕ) (h : Polynomial ℝ) (e : ℝ)
    (hd : h.natDegree ≤ d) :
    (forward d h e).derivative.eval 1 =
      ((d:ℝ) * h.eval 0 + e * h.derivative.eval 0)/2 := by
  unfold forward
  rw [projective_derivative_unit d h _ _ 1 hd (by norm_num)]
  norm_num [Polynomial.derivative_mul]
  ring

/-- Take the odd component before transfer, without a separate composition
or degree lemma for h(-x). -/
def witness (d : ℕ) (h : Polynomial ℝ) : Polynomial ℝ :=
  C (1/2) * (forward d h 1 - forward d h (-1))

theorem witness_admissible (d : ℕ) (h : Polynomial ℝ)
    (hh : HarrisAdmissible d h) : FHKLAdmissible d (witness d h) := by
  have hp := forward_admissible d h 1 hh (by norm_num)
  have hm := forward_admissible d h (-1) hh (by norm_num)
  constructor
  · unfold witness
    calc
      _ ≤ (C (1/2 : ℝ)).natDegree + (forward d h 1 - forward d h (-1)).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ _ := by
        simp only [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_sub_le _ _).trans (max_le hp.1 hm.1)
  · intro x
    simp only [witness, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, abs_mul]
    norm_num
    have ht := abs_sub ((forward d h 1).eval x) ((forward d h (-1)).eval x)
    linarith [hp.2 x, hm.2 x]

theorem witness_derivative (d : ℕ) (h : Polynomial ℝ) (hd : h.natDegree ≤ d) :
    (witness d h).derivative.eval 1 = h.derivative.eval 0 / 2 := by
  simp only [witness, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul,
    zero_add, Polynomial.derivative_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, forward_derivative d h 1 hd, forward_derivative d h (-1) hd]
  ring

/-- Unconditional transfer of each admissible Harris witness. -/
theorem lower_transfer (d : ℕ) (h : Polynomial ℝ) (hh : HarrisAdmissible d h) :
    ∃ P : Polynomial ℝ, FHKLAdmissible d P ∧
      |P.derivative.eval 1| = |h.derivative.eval 0|/2 := by
  refine ⟨witness d h, witness_admissible d h hh, ?_⟩
  rw [witness_derivative d h hh.1, abs_div]
  norm_num

/-- Reverse projective map. -/
def reverse (d : ℕ) (P : Polynomial ℝ) : Polynomial ℝ :=
  projective d P (1+X) (1-X)

private theorem reverse_degree (d : ℕ) (P : Polynomial ℝ) :
    (reverse d P).natDegree ≤ d := by
  unfold reverse
  apply projective_degree
  · exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)

theorem reverse_admissible (d : ℕ) (P : Polynomial ℝ)
    (hP : FHKLAdmissible d P) : HarrisAdmissible d (reverse d P) := by
  refine ⟨reverse_degree d P, ?_⟩
  apply bound_off_point _ (fun x => (1+|x|)^d) (by fun_prop) 1
  intro x hx
  let u : ℝ := 1+x
  let v : ℝ := 1-x
  have hv : v ≠ 0 := by dsimp [v]; intro heq; apply hx; linarith
  have hEval : (reverse d P).eval x = v^d * P.eval (u/v) := by
    unfold reverse
    rw [projective_eval d P _ _ x hP.1 (by simpa [v] using hv)]
    simp [u, v]
  rw [hEval, abs_mul, abs_pow]
  have hmul : |v| * max 1 |u/v| = max |u| |v| := by
    rw [abs_div]
    have hvp : 0 < |v| := abs_pos.mpr hv
    rcases le_total (|u|/|v|) 1 with h | h
    · have hu : |u| ≤ |v| := by have := (div_le_iff₀ hvp).mp h; linarith
      rw [max_eq_left h, max_eq_right hu, mul_one]
    · have hu : |v| ≤ |u| := by have := (le_div_iff₀ hvp).mp h; linarith
      rw [max_eq_right h, max_eq_left hu]
      field_simp [ne_of_gt hvp]
  calc
    _ ≤ |v|^d * (max 1 |u/v|)^d := mul_le_mul_of_nonneg_left (hP.2 _) (by positivity)
    _ = (max |u| |v|)^d := by rw [← mul_pow, hmul]
    _ = _ := by dsimp [u,v]; rw [max_abs_pair]

theorem reverse_derivative (d : ℕ) (P : Polynomial ℝ) (hd : P.natDegree ≤ d) :
    (reverse d P).derivative.eval 0 = 2 * P.derivative.eval 1 - (d:ℝ)*P.eval 1 := by
  unfold reverse
  rw [projective_derivative_unit d P _ _ 0 hd (by norm_num)]
  norm_num
  ring

/-- A pointwise version of the reverse bound, before taking suprema. -/
theorem upper_transfer (d : ℕ) (P : Polynomial ℝ) (hP : FHKLAdmissible d P) :
    ∃ h : Polynomial ℝ, HarrisAdmissible d h ∧
      2 * |P.derivative.eval 1| ≤ |h.derivative.eval 0| + (d:ℝ) := by
  refine ⟨reverse d P, reverse_admissible d P hP, ?_⟩
  have he : |P.eval 1| ≤ 1 := by simpa using hP.2 1
  have heq := reverse_derivative d P hP.1
  have hsum : 2 * P.derivative.eval 1 = (reverse d P).derivative.eval 0 + (d:ℝ)*P.eval 1 := by
    linarith
  have htri := abs_add_le ((reverse d P).derivative.eval 0) ((d:ℝ)*P.eval 1)
  rw [← hsum] at htri
  simp only [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)] at htri
  have := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) d)
  linarith

/-- The exact external input required for refutation. It is not postulated as
an axiom: callers must supply a proof. RS (2003), Thm 1, lower half + attainment. -/
def RSLower : Prop := ∃ c : ℝ, 0 < c ∧
  ∀ d : ℕ, 2 ≤ d → ∃ h : Polynomial ℝ, HarrisAdmissible d h ∧
    c * (d:ℝ) * Real.log (d:ℝ) ≤ |h.derivative.eval 0|

/-- RS (2003), Thm 1, upper half. Only degrees ≥ 2 are needed. -/
def RSUpper : Prop := ∀ (d : ℕ), 2 ≤ d → ∀ h : Polynomial ℝ,
  HarrisAdmissible d h → |h.derivative.eval 0| ≤ 3*(d:ℝ)*Real.log (d:ℝ)

/-- Refutation in the strongest useful witness form: every proposed slope and
every starting degree admit a violating polynomial. -/
theorem counterexample_at_arbitrarily_large_degrees (rs : RSLower)
    (C : ℝ) (D : ℕ) :
    ∃ d : ℕ, D ≤ d ∧ 2 ≤ d ∧ ∃ P : Polynomial ℝ,
      FHKLAdmissible d P ∧ C*(d:ℝ) < |P.derivative.eval 1| := by
  obtain ⟨c, hc, hrs⟩ := rs
  obtain ⟨d, hd⟩ := exists_nat_gt (max (max (D:ℝ) 2) (Real.exp (2*C/c)))
  have hdD : (D:ℝ) < (d:ℝ) := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd2 : (2:ℝ) < (d:ℝ) := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hdexp : Real.exp (2*C/c) < (d:ℝ) := lt_of_le_of_lt (le_max_right _ _) hd
  have hdD' : D ≤ d := by exact_mod_cast le_of_lt hdD
  have hd2' : 2 ≤ d := by exact_mod_cast le_of_lt hd2
  have hlog := Real.log_lt_log (Real.exp_pos _) hdexp
  rw [Real.log_exp] at hlog
  have hcLog : 2*C < Real.log (d:ℝ)*c := (div_lt_iff₀ hc).mp hlog
  have hdpos : 0 < (d:ℝ) := by linarith
  have hgrowth := mul_lt_mul_of_pos_right hcLog hdpos
  obtain ⟨h, hh, hl⟩ := hrs d hd2'
  obtain ⟨P, hP, hP'⟩ := lower_transfer d h hh
  refine ⟨d, hdD', hd2', P, hP, ?_⟩
  rw [hP']
  nlinarith [hgrowth, hl]

/-- Direct negation of eventual O(d), without any supremum conventions. -/
theorem not_eventual_linear_bound (rs : RSLower) :
    ¬ ∃ C : ℝ, ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ P : Polynomial ℝ,
      FHKLAdmissible d P → |P.derivative.eval 1| ≤ C*(d:ℝ) := by
  rintro ⟨C, D, h⟩
  obtain ⟨d, hd, _, P, hP, hlt⟩ := counterexample_at_arbitrarily_large_degrees rs C D
  exact (not_lt_of_ge (h d hd P hP)) hlt

/-- Literal growth-only formulation in Definition 5.5. -/
def PaperAdmissible (d : ℕ) (P : Polynomial ℝ) : Prop :=
  ∀ x : ℝ, |P.eval x| ≤ max 1 (|x|^d)

private theorem max_pow_nonneg (a : ℝ) (ha : 0 ≤ a) (d : ℕ) :
    (max 1 a)^d = max 1 (a^d) := by
  rcases le_total a 1 with h | h
  · have h' : a^d ≤ (1:ℝ)^d := pow_le_pow_left₀ ha h d
    simp only [one_pow] at h'
    rw [max_eq_left h, max_eq_left h', one_pow]
  · have h' : (1:ℝ)^d ≤ a^d := pow_le_pow_left₀ (by norm_num) h d
    simp only [one_pow] at h'
    rw [max_eq_right h, max_eq_right h']

theorem paper_admissible (d : ℕ) (P : Polynomial ℝ) (hP : FHKLAdmissible d P) :
    PaperAdmissible d P := by
  intro x
  have h := hP.2 x
  rwa [max_pow_nonneg _ (abs_nonneg x) d] at h

/-- Refutes the literal original growth-only conjecture; the witness has
actual degree at most d, so a separate converse degree theorem is unnecessary. -/
theorem not_paper_eventual_linear_of_RSLower (rs : RSLower) :
    ¬ ∃ C : ℝ, ∃ D : ℕ, ∀ d : ℕ, D ≤ d → ∀ P : Polynomial ℝ,
      PaperAdmissible d P → |P.derivative.eval 1| ≤ C*(d:ℝ) := by
  rintro ⟨C, D, h⟩
  obtain ⟨d, hd, _, P, hP, hlt⟩ := counterexample_at_arbitrarily_large_degrees rs C D
  exact (not_lt_of_ge (h d hd P (paper_admissible d P hP))) hlt

/-- Supremum versions of the two constants. -/
def HValues (d : ℕ) : Set ℝ := {z | ∃ h : Polynomial ℝ,
  HarrisAdmissible d h ∧ z = |h.derivative.eval 0|}
def KValues (d : ℕ) : Set ℝ := {z | ∃ P : Polynomial ℝ,
  FHKLAdmissible d P ∧ z = |P.derivative.eval 1|}
def M (d : ℕ) : ℝ := sSup (HValues d)
def K (d : ℕ) : ℝ := sSup (KValues d)

private theorem H_nonempty (d : ℕ) : (HValues d).Nonempty := by
  refine ⟨0, 0, ⟨by simp, ?_⟩, by simp⟩
  intro x
  simp only [Polynomial.eval_zero, abs_zero]
  positivity

private theorem K_nonempty (d : ℕ) : (KValues d).Nonempty := by
  refine ⟨0, 0, ⟨by simp, ?_⟩, by simp⟩
  intro x
  simp only [Polynomial.eval_zero, abs_zero]
  positivity

private theorem H_bdd (rs : RSUpper) (d : ℕ) (hd : 2 ≤ d) : BddAbove (HValues d) := by
  refine ⟨3*(d:ℝ)*Real.log (d:ℝ), ?_⟩
  rintro z ⟨h, hh, rfl⟩
  exact rs d hd h hh

private theorem K_bdd (rs : RSUpper) (d : ℕ) (hd : 2 ≤ d) : BddAbove (KValues d) := by
  refine ⟨(3*(d:ℝ)*Real.log (d:ℝ)+(d:ℝ))/2, ?_⟩
  rintro z ⟨P, hP, rfl⟩
  obtain ⟨h, hh, hle⟩ := upper_transfer d P hP
  linarith [rs d hd h hh]

/-- The comparison of the two actual extremal constants. -/
theorem compare_constants (rs : RSUpper) (d : ℕ) (hd : 2 ≤ d) :
    M d / 2 ≤ K d ∧ K d ≤ (M d + (d:ℝ))/2 := by
  constructor
  · have h : M d ≤ 2*K d := by
      apply csSup_le (H_nonempty d)
      rintro z ⟨p, hp, rfl⟩
      obtain ⟨P, hP, heq⟩ := lower_transfer d p hp
      have hk : |P.derivative.eval 1| ≤ K d :=
        le_csSup (K_bdd rs d hd) ⟨P, hP, rfl⟩
      linarith
    linarith
  · apply csSup_le (K_nonempty d)
    rintro z ⟨P, hP, rfl⟩
    obtain ⟨h, hh, hle⟩ := upper_transfer d P hP
    have hm : |h.derivative.eval 0| ≤ M d :=
      le_csSup (H_bdd rs d hd) ⟨h, hh, rfl⟩
    linarith

/-- Explicit two-sided d log d estimate, from RS lower and upper inputs. -/
theorem K_dlogd_bounds (rl : RSLower) (ru : RSUpper) :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d →
      c*(d:ℝ)*Real.log (d:ℝ) ≤ K d ∧
      K d ≤ (3*(d:ℝ)*Real.log (d:ℝ)+(d:ℝ))/2 := by
  obtain ⟨c, hc, hrl⟩ := rl
  refine ⟨c/2, by positivity, ?_⟩
  intro d hd
  constructor
  · obtain ⟨h, hh, hl⟩ := hrl d hd
    obtain ⟨P, hP, heq⟩ := lower_transfer d h hh
    have hk : |P.derivative.eval 1| ≤ K d := le_csSup (K_bdd ru d hd) ⟨P,hP,rfl⟩
    nlinarith [hl, hk, heq]
  · apply csSup_le (K_nonempty d)
    rintro z ⟨P, hP, rfl⟩
    obtain ⟨h, hh, hle⟩ := upper_transfer d P hP
    linarith [ru d hd h hh]

/-- The original conjecture's upper half fails, in terms of its actual K. -/
theorem not_K_eventual_linear (rl : RSLower) (ru : RSUpper) :
    ¬ ∃ C : ℝ, ∃ D : ℕ, ∀ d : ℕ, D ≤ d → K d ≤ C*(d:ℝ) := by
  rintro ⟨C,D,h⟩
  obtain ⟨d,hd,hd2,P,hP,hl⟩ := counterexample_at_arbitrarily_large_degrees rl C D
  have hk : |P.derivative.eval 1| ≤ K d := le_csSup (K_bdd ru d hd2) ⟨P,hP,rfl⟩
  exact (not_lt_of_ge (hk.trans (h d hd))) hl

end FHKL
end

#print axioms FHKL.lower_transfer
#print axioms FHKL.upper_transfer
#print axioms FHKL.not_eventual_linear_bound
#print axioms FHKL.not_paper_eventual_linear_of_RSLower
#print axioms FHKL.compare_constants
#print axioms FHKL.not_K_eventual_linear
#print axioms FHKL.K_dlogd_bounds
