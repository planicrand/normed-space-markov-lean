import FHKLCompletion

open Filter
open scoped Topology

namespace FHKL.MarkovV091

/-- The relative limit in the FHKL refutation corollary. -/
theorem K_div_M_tendsto :
    Tendsto (fun d : ℕ => FHKL.K d / FHKL.M d) atTop (𝓝 (1/2 : ℝ)) := by
  have hK : Tendsto (fun d : ℕ => FHKL.K d / FHKL.scale d) atTop (𝓝 (1 / Real.pi)) :=
    by simpa using (FHKL.Completion.paper_main 1).1
  have hM : Tendsto (fun d : ℕ => FHKL.M d / FHKL.scale d) atTop (𝓝 (2 / Real.pi)) :=
    by simpa using (FHKL.Completion.paper_main 1).2
  have hp : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hquot := hK.div hM (div_ne_zero (by norm_num) hp)
  have htarget : (1 / Real.pi) / (2 / Real.pi) = (1/2 : ℝ) := by field_simp
  rw [htarget] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with d hd
  have htwo : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs : FHKL.scale d ≠ 0 :=
    (mul_pos (by linarith) (Real.log_pos (by linarith))).ne'
  simp [div_div_div_cancel_right₀ hs]

end FHKL.MarkovV091

#print axioms FHKL.MarkovV091.K_div_M_tendsto
