import FHKLScalarRatios

open Filter Polynomial Set FHKL
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091

private theorem binomial_harris (d : ℕ) : HarrisAdmissible d ((1+X)^d) := by
  refine ⟨?_,?_⟩
  · refine natDegree_pow_le.trans ?_
    have h : (1+X:ℝ[X]).natDegree ≤ 1 := (natDegree_add_le _ _).trans (by simp)
    simpa only [mul_one] using Nat.mul_le_mul_left d h
  · intro t
    simp only [eval_pow,eval_add,eval_one,eval_X,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (by simpa only [abs_one] using abs_add_le (1:ℝ) t) d

private theorem binomial_jet (d : ℕ) : (((1+X:ℝ[X])^d).derivative.eval 0) = (d:ℝ) := by
  simp [derivative_pow]

/-- The absolute lower constant exists for all degrees, without invoking weighted
potential theory or importing a lower-bound axiom. The finite prefix uses binomials. -/
theorem RS_lower_unconditional : RSLower := by
  have hM : Tendsto (fun d : ℕ => M d / scale d) atTop (𝓝 (2 / Real.pi)) := by
    simpa using (FHKL.Completion.paper_main 1).2
  let c := 1 / Real.pi
  have hc : 0 < c := div_pos zero_lt_one Real.pi_pos
  have hcd : c < 2 / Real.pi := div_lt_div_of_pos_right (by norm_num) Real.pi_pos
  obtain ⟨D,hD⟩ := eventually_atTop.mp ((tendsto_order.mp hM).1 c hcd)
  let a := min c (1/(1+Real.log (D+2:ℕ)))
  have hlog : 0 ≤ Real.log (D+2:ℕ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ D+2))
  have ha : 0 < a := lt_min hc (one_div_pos.mpr (by linarith only [hlog]))
  refine ⟨a,ha,?_⟩
  intro d hd
  by_cases hbig : D ≤ d
  · have hs : 0 < scale d := scale_pos hd
    have ha' : a*scale d < M d := (lt_div_iff₀ hs).mp ((min_le_left _ _).trans_lt (hD _ hbig))
    have hne := derivativeValues_nonempty HarrisAdmissible 0 d 1 (zero_harris d)
    change a*scale d < MOrder d 1 at ha'
    obtain ⟨r,⟨p,hp,rfl⟩,hr⟩ := exists_lt_of_lt_csSup hne ha'
    refine ⟨p,hp,?_⟩
    change a*((d:ℝ)*Real.log (d:ℝ)) < |p.derivative.eval 0| at hr
    exact (by rw [mul_assoc]; exact hr.le)
  · refine ⟨(1+X)^d,binomial_harris d,?_⟩
    have hd0 : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
    have hd1 : (1:ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
    have hlogd : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg hd1
    have hlogD : Real.log (d:ℝ) ≤ Real.log (D+2:ℕ) := Real.log_le_log
      (zero_lt_one.trans_le hd1) (by exact_mod_cast (by omega : d ≤ D+2))
    have hh : a*Real.log (d:ℝ) ≤ 1 := by
      have h₁ := mul_le_mul_of_nonneg_right (min_le_right c (1/(1+Real.log (D+2:ℕ)))) hlogd
      refine h₁.trans ?_
      rw [one_div,inv_mul_le_iff₀ (by linarith only [hlog])]
      linarith only [hlogD]
    rw [binomial_jet,abs_of_nonneg hd0,mul_comm a (d:ℝ),mul_assoc]
    exact mul_le_of_le_one_right hd0 hh

/-- The manuscript's lower-half finite inequality for K. -/
theorem K_RS_lower_unconditional :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d → (c/2)*(d:ℝ)*Real.log d ≤ K d := by
  obtain ⟨c,hc,h⟩ := RS_lower_unconditional
  refine ⟨c,hc,?_⟩
  intro d hd
  obtain ⟨p,hp,hl⟩ := h d hd
  obtain ⟨P,hP,he⟩ := lower_transfer d p hp
  have hn := le_csSup (KOrder_bdd d 1) ⟨P,hP,rfl⟩
  change |P.derivative.eval 1| ≤ K d at hn
  linarith only [hl,he,hn]

end FHKL.MarkovV091
