import FHKLScalarOrderLower
import FHKLGeneralWeighted
import FHKLCompletionPoisson
import FHKLScalarRatios

open Filter Polynomial MeasureTheory FHKL
open scoped Topology
noncomputable section
set_option maxHeartbeats 900000
namespace FHKL.MarkovV091

def smoothCircleWeight (t : ℝ) : ℝ := Real.log ‖(t:ℂ)+Complex.I‖

theorem smoothCircleWeight_formula (t : ℝ) :
    smoothCircleWeight t = (1/2:ℝ)*Real.log (1+t^2) := by
  have h : ‖(t:ℂ)+Complex.I‖^2 = 1+t^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [add_comm,pow_two]
  have he : 0 ≤ ‖(t:ℂ)+Complex.I‖ := norm_nonneg _
  unfold smoothCircleWeight
  rw [← h,Real.log_pow]
  ring

theorem smoothCircle_poisson_formula (x y : ℝ) (hy : 0 < y) :
    Integrable (fun t : ℝ => Completion.kernel x y t * smoothCircleWeight t) ∧
    Real.log ‖Completion.upperPoint x y + Complex.I‖ =
      (1/Real.pi)*∫ t : ℝ, Completion.kernel x y t*smoothCircleWeight t := by
  have hzero (w : ℂ) (hw : 0 ≤ w.im) :
      (Polynomial.X + C Complex.I : ℂ[X]).eval w ≠ 0 := by
    intro he
    have he' := congrArg Complex.im he
    simp only [Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C,Complex.add_im,
      Complex.I_im,Complex.zero_im] at he'
    linarith only [hw,he']
  simpa only [smoothCircleWeight,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C] using
    Completion.polynomial_log_eq_poisson_of_upperHalfPlane_zeroFree _ x y hy hzero

def smoothCircleWitness (x : ℝ) (d : ℕ) : ℝ[X] :=
  RootWitness.imPoly (C (Complex.I*exactPhase ((x:ℂ)+Complex.I) (d-1)) *
    (Polynomial.X+C Complex.I)^d)

theorem smoothCircleWitness_admissible (x : ℝ) (d : ℕ) :
    Weighted.admissible smoothCircleWeight d (smoothCircleWitness x d) := by
  constructor
  · unfold smoothCircleWitness
    refine (RootWitness.imPoly_degree _).trans (Polynomial.natDegree_mul_le.trans ?_)
    simp only [Polynomial.natDegree_C,zero_add,Polynomial.natDegree_pow,Polynomial.natDegree_X_add_C,mul_one,le_refl]
  · intro t
    have hp : 0 < ‖(t:ℂ)+Complex.I‖ := norm_pos_iff.mpr (by
      intro he
      have h := congrArg Complex.im he
      simp at h)
    rw [smoothCircleWitness,RootWitness.imPoly_eval,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_C]
    refine (Complex.abs_im_le_norm _).trans_eq ?_
    rw [norm_mul,norm_mul,Complex.norm_I,exactPhase_norm,one_mul,one_mul,norm_pow]
    exact (by simp [smoothCircleWeight,Real.exp_nat_mul,Real.exp_log hp])

theorem smoothCircleWitness_deriv (x : ℝ) (n : ℕ) :
    (smoothCircleWitness x (n+1)).derivative.eval x =
      ((n+1:ℕ):ℝ)*‖(x:ℂ)+Complex.I‖^n := by
  unfold smoothCircleWitness
  rw [RootWitness.imPoly_derivative,RootWitness.imPoly_eval,Polynomial.derivative_C_mul,
    Polynomial.derivative_pow,Polynomial.derivative_add,Polynomial.derivative_X,
    Polynomial.derivative_C,add_zero,mul_one,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_C,Nat.add_sub_cancel]
  rw [show ∀ a b c : ℂ, Complex.I*a*(b*c) = Complex.I*(b*(a*c)) by intros; ring,
    exactPhase_cancel,← Complex.ofReal_pow,← Complex.ofReal_natCast,← Complex.ofReal_mul]
  simp only [Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,zero_mul,one_mul,zero_add]

theorem smoothCircle_jet_lower (x : ℝ) (n : ℕ) :
    ((n+1:ℕ):ℝ)*‖(x:ℂ)+Complex.I‖^n ≤ Weighted.jet smoothCircleWeight x (n+1) 1 := by
  have h := smoothCircleWitness_deriv x n
  have hnon : 0 ≤ ((n+1:ℕ):ℝ)*‖(x:ℂ)+Complex.I‖^n := by positivity
  refine le_csSup (Weighted.jet_bddAbove smoothCircleWeight x (n+1) 1) ?_
  exact ⟨_,smoothCircleWitness_admissible x (n+1),by
    change _ = |(smoothCircleWitness x (n+1)).derivative.eval x|
    rw [h,abs_of_nonneg hnon]⟩

theorem K_div_degree_tendsto_atTop :
    Tendsto (fun d : ℕ => K d/(d:ℝ)) atTop atTop := by
  have hk : Tendsto (fun d : ℕ => K d/scale d) atTop (𝓝 (1/Real.pi)) := by
    simpa using (Completion.paper_main 1).1
  have hl : Tendsto (fun d : ℕ => Real.log (d:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let c := (1/2:ℝ)/Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have h := (tendsto_order.mp hk).1 c (by dsimp [c]; exact div_lt_div_of_pos_right (by norm_num) Real.pi_pos)
  refine tendsto_atTop.mpr (fun a => ?_)
  have hcl := (tendsto_atTop.mp (hl.const_mul_atTop hc)) a
  filter_upwards [h,hcl,eventually_ge_atTop 2] with d hk' hcl' hd
  have h1 : (1:ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hlp := Real.log_pos h1
  have hs : K d/(d:ℝ) = (K d/scale d)*Real.log (d:ℝ) := by
    unfold scale
    have hd0 : (d:ℝ) ≠ 0 := by linarith only [h1]
    field_simp [hd0,hlp.ne']
  rw [hs]
  exact hcl'.trans (mul_le_mul_of_nonneg_right hk'.le hlp.le)

end FHKL.MarkovV091
