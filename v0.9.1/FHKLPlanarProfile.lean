import FHKLPlanarNormBounds
import FHKLNormGeometry
import Mathlib.Analysis.Convex.Deriv

open Set
noncomputable section
namespace FHKL.MarkovV091.Spectral
open FHKL.NormGeometry

/-- Logarithmic profile of the norm on the positive coordinate ray. -/
def logProfile {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (u : ℝ) : ℝ := Real.log ‖x + Real.exp u • y‖

private theorem convexOn_log_nonneg_affine_exp {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < a+b) :
    ConvexOn ℝ univ (fun u : ℝ => Real.log (a+b*Real.exp u)) := by
  have hp (u : ℝ) : 0 < a+b*Real.exp u := by
    rcases eq_or_lt_of_le hb with rfl | hb'
    · simpa using h
    · exact add_pos_of_nonneg_of_pos ha (mul_pos hb' (Real.exp_pos u))
  have hd (u : ℝ) : HasDerivAt (fun v : ℝ => Real.log (a+b*Real.exp v))
      (b*Real.exp u/(a+b*Real.exp u)) u :=
    (((Real.hasDerivAt_exp u).const_mul b).const_add a).log (hp u).ne'
  apply Monotone.convexOn_univ_of_deriv (fun u => (hd u).differentiableAt)
  intro x y hxy
  rw [(hd x).deriv, (hd y).deriv, div_le_div_iff₀ (hp _) (hp _)]
  nlinarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy) hb) ha]

private theorem abs_add_bound_of_two {a b c : ℝ} (hp : |a+b| ≤ c) (hm : |a-b| ≤ c) :
    |a| + |b| ≤ c := by
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    exact (le_abs_self _).trans hp
  · rw [abs_of_nonneg ha, abs_of_nonpos hb]
    exact (le_abs_self _).trans hm
  · rw [abs_of_nonpos ha, abs_of_nonneg hb]
    linarith [le_abs_self (-(a-b)), abs_neg (a-b)]
  · rw [abs_of_nonpos ha, abs_of_nonpos hb]
    linarith [le_abs_self (-(a+b)), abs_neg (a+b)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x y : E}

private theorem abs_dual_affine_le (he : ∀ t : ℝ, ‖x + (-t) • y‖ = ‖x + t • y‖)
    (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (u : ℝ) :
    |L x| + |L y| * Real.exp u ≤ ‖x + Real.exp u • y‖ := by
  have hp := abs_apply_le L hL (x + Real.exp u • y)
  have hm := abs_apply_le L hL (x + (-Real.exp u) • y)
  rw [he] at hm
  rw [show |L y| * Real.exp u = |Real.exp u * L y| by
    rw [abs_mul, abs_of_pos (Real.exp_pos u), mul_comm]]
  apply abs_add_bound_of_two
  · simpa using hp
  · simpa [sub_eq_add_neg] using hm

private theorem norm_dual_affine_exists
    (he : ∀ t : ℝ, ‖x + (-t) • y‖ = ‖x + t • y‖) (u : ℝ) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      a+b*Real.exp u = ‖x + Real.exp u • y‖ ∧
      ∀ v : ℝ, a+b*Real.exp v ≤ ‖x + Real.exp v • y‖ := by
  obtain ⟨L,hL,heq⟩ := norms_exists (x + Real.exp u • y)
  refine ⟨|L x|, |L y|, abs_nonneg _, abs_nonneg _,
    le_antisymm (abs_dual_affine_le he L hL u) ?_, abs_dual_affine_le he L hL⟩
  rw [← heq, map_add, map_smul, smul_eq_mul]
  linarith only [le_abs_self (L x),
    mul_le_mul_of_nonneg_right (le_abs_self (L y)) (Real.exp_pos u).le,
    show Real.exp u * L y = L y * Real.exp u by ring]

/-- Duality makes the log profile convex even for nonsmooth norms. -/
theorem logProfile_convex (hpos : ∀ t : ℝ, 0 < ‖x + t • y‖)
    (he : ∀ t : ℝ, ‖x + (-t) • y‖ = ‖x + t • y‖) :
    ConvexOn ℝ univ (logProfile x y) := by
  refine ⟨convex_univ, ?_⟩
  intro u hu v hv a b ha hb hab
  simp only [smul_eq_mul]
  obtain ⟨c,d,hc,hd,heq,hdom⟩ := norm_dual_affine_exists he (a*u+b*v)
  have hcd : 0 < c+d := by
    by_contra! hh
    have hc' : c = 0 := by linarith
    have hd' : d = 0 := by linarith
    simp [hc',hd'] at heq
    exact (hpos _).ne' heq.symm
  have hp (u : ℝ) : 0 < c+d*Real.exp u := by
    rcases eq_or_lt_of_le hd with rfl | hd'
    · simpa using hcd
    · exact add_pos_of_nonneg_of_pos hc (mul_pos hd' (Real.exp_pos u))
  have hJ := (convexOn_log_nonneg_affine_exp hc hd hcd).2 hu hv ha hb hab
  simp only [smul_eq_mul] at hJ
  rw [heq] at hJ
  exact hJ.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.log_le_log (hp u) (hdom u)) ha)
    (mul_le_mul_of_nonneg_left (Real.log_le_log (hp v) (hdom v)) hb))

/-- The log profile is increasing with all secants between zero and one. -/
theorem logProfile_secant_bounds (hpos : ∀ t : ℝ, 0 < ‖x + t • y‖)
    (he : ∀ t : ℝ, ‖x + (-t) • y‖ = ‖x + t • y‖) {u v : ℝ} (huv : u ≤ v) :
    0 ≤ logProfile x y v - logProfile x y u ∧
      logProfile x y v - logProfile x y u ≤ v-u := by
  have hef := Real.exp_le_exp.mpr huv
  constructor
  · obtain ⟨a,b,ha,hb,heq,hdom⟩ := norm_dual_affine_exists he u
    apply sub_nonneg.mpr
    apply Real.log_le_log (hpos _)
    rw [← heq]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left hef hb) a).trans (hdom _)
  · obtain ⟨a,b,ha,hb,heq,hdom⟩ := norm_dual_affine_exists he v
    have hratio : 1 ≤ Real.exp (v-u) := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    have hab : a+b*Real.exp v ≤ Real.exp (v-u)*(a+b*Real.exp u) := by
      have he' : Real.exp (v-u) * Real.exp u = Real.exp v := by rw [← Real.exp_add]; congr 1; ring
      calc
        _ ≤ Real.exp (v-u)*a + b*Real.exp v := by
          linarith only [mul_le_mul_of_nonneg_right hratio ha]
        _ = _ := by rw [mul_add, mul_left_comm, he']
    have hcmp : ‖x + Real.exp v • y‖ ≤ Real.exp (v-u)*‖x + Real.exp u • y‖ := by
      rw [← heq]
      exact hab.trans (mul_le_mul_of_nonneg_left (hdom u) (Real.exp_pos _).le)
    have hh := Real.log_le_log (hpos (Real.exp v)) hcmp
    rw [Real.log_mul (Real.exp_ne_zero _) (hpos _).ne', Real.log_exp] at hh
    change Real.log ‖x + Real.exp v • y‖ - Real.log ‖x + Real.exp u • y‖ ≤ v-u
    linarith

theorem logProfile_lipschitz (hpos : ∀ t : ℝ, 0 < ‖x + t • y‖)
    (he : ∀ t : ℝ, ‖x + (-t) • y‖ = ‖x + t • y‖) :
    LipschitzWith 1 (logProfile x y) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  rcases le_total u v with huv | hvu
  · obtain ⟨h₀, h₁⟩ := logProfile_secant_bounds hpos he huv
    rw [abs_sub_comm (logProfile x y u), abs_sub_comm u, abs_of_nonneg h₀,
      abs_of_nonneg (sub_nonneg.mpr huv)]
    exact h₁
  · obtain ⟨h₀,h₁⟩ := logProfile_secant_bounds hpos he hvu
    rwa [abs_of_nonneg h₀, abs_of_nonneg (sub_nonneg.mpr hvu)]

end FHKL.MarkovV091.Spectral
