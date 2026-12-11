import FHKLWeightedLimits
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

open Filter
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Weighted

private def cut (θ : ℝ) (d : ℕ) : ℕ := ⌊θ * (d:ℝ)⌋₊

private theorem cut_tendsto {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (cut θ) atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hθ)

private theorem cut_ratio {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun d : ℕ => (cut θ d:ℝ) / (d:ℝ)) atTop (𝓝 θ) := by
  have h := ((tendsto_nat_floor_div_atTop (R := ℝ)).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hθ)).mul
      (tendsto_const_nhds (x := θ))
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with d hd
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  change ((cut θ d:ℝ)/(θ*(d:ℝ)))*θ = _
  field_simp

private theorem cut_degreeLog_ratio {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (fun d : ℕ => degreeLog (cut θ d) / degreeLog d) atTop (𝓝 θ) := by
  have hrat := cut_ratio hθ
  have hln := (Real.continuousAt_log hθ.ne').tendsto.comp hrat
  have hld := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop :
    Tendsto (fun d : ℕ => (d:ℝ)) atTop atTop)
  have hlog : Tendsto (fun d : ℕ => Real.log (cut θ d:ℝ) / Real.log (d:ℝ))
      atTop (𝓝 1) := by
    have h := (hln.div_atTop hld).add (tendsto_const_nhds (x := (1:ℝ)))
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℕ), (cut_tendsto hθ).eventually (eventually_gt_atTop (0:ℕ))]
      with d hd hn
    have hdp : (1:ℝ) < d := by exact_mod_cast hd
    have hnp : (0:ℝ) < cut θ d := by exact_mod_cast hn
    change Real.log ((cut θ d:ℝ)/(d:ℝ)) / Real.log (d:ℝ) + 1 = _
    rw [Real.log_div hnp.ne' (zero_lt_one.trans hdp).ne']
    field_simp [(Real.log_pos hdp).ne']
    ring
  have h := hrat.mul hlog
  rw [mul_one] at h
  exact h.congr' (Eventually.of_forall (fun d => by unfold degreeLog; exact (div_mul_div_comm _ _ _ _)))

/-- General degree deficit, phrased as eventual lower bounds at every strict
subtarget of the claimed liminf, on the exact (dlog d) scale. -/
theorem paper_degree_deficit
    (Q : ℝ → ℝ) (x : ℝ) (hQ : ∀ t, 0 ≤ Q t) (hQx : Q x = 0)
    (Ω : ℕ → Polynomial ℂ) (κ σ : ℝ) (hκ : 0 < κ) (hσ : |σ| = 1) (k : ℕ)
    (hΩ : ∀ d, (Ω d).natDegree ≤ d ∧
      ∀ t : ℝ, ‖(Ω d).eval (t:ℂ)‖ ≤ Real.exp ((d:ℝ)*Q t))
    (hw : TendstoLocallyUniformlyOn (scaledComplexWitness Q x Ω)
      (fun z => Complex.exp ((((σ*κ/Real.pi : ℝ) : ℂ)*Complex.I)*z)) atTop Set.univ)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    {b : ℝ} (hb : b < (θ*κ/Real.pi)^k) :
    ∀ᶠ d : ℕ in atTop, b ≤ ((degreeLog d)⁻¹)^k * jet (fun t => θ * Q t) x d k := by
  have hc : 0 < θ^k := pow_pos hθ _
  have hb' : b / θ^k < (κ/Real.pi)^k := by
    apply (div_lt_iff₀ hc).mpr
    rw [show θ*κ/Real.pi = (κ/Real.pi)*θ by ring, mul_pow] at hb
    exact hb
  obtain ⟨a, ha, ha'⟩ := exists_between hb'
  have hwit := corner_witness_transfer Q x Ω κ σ hκ hσ k hΩ hw ha'
  have hlow := (cut_tendsto hθ).eventually hwit
  have ht : Tendsto (fun d : ℕ => (degreeLog (cut θ d) / degreeLog d)^k * a)
      atTop (𝓝 (θ^k * a)) := (((cut_degreeLog_ratio hθ).pow k).mul_const a)
  have hba : b < θ^k * a := by
    have hh := (div_lt_iff₀ hc).mp ha
    linarith
  filter_upwards [hlow, ht.eventually (lt_mem_nhds hba), eventually_ge_atTop (2:ℕ),
    (cut_tendsto hθ).eventually (eventually_ge_atTop (2:ℕ))] with d h₁ h₂ hd hn
  let n := cut θ d
  have hfloor : (n:ℝ) ≤ θ * (d:ℝ) := Nat.floor_le (by positivity)
  have hnd : n ≤ d := by
    have hh : (n:ℝ) ≤ (d:ℝ) := hfloor.trans (by simpa using mul_le_mul_of_nonneg_right hθ' (Nat.cast_nonneg d))
    exact_mod_cast hh
  have hjet := jet_degree_budget_mono Q hQ (k := k) hnd (by simpa [mul_comm] using hfloor) x
  have hlp (j : ℕ) (hj : 2 ≤ j) : 0 < degreeLog j := by
    have hR : (2:ℝ) ≤ j := by exact_mod_cast hj
    exact mul_pos (by linarith) (Real.log_pos (by linarith))
  change a ≤ (Real.exp (-(n:ℝ)*Q x) * ((degreeLog n)⁻¹)^k) * jet Q x n k at h₁
  rw [hQx, mul_zero, Real.exp_zero, one_mul] at h₁
  have hscale : (degreeLog n / degreeLog d)^k * ((degreeLog n)⁻¹)^k =
      ((degreeLog d)⁻¹)^k := by
    rw [← mul_pow, div_mul_eq_mul_div, mul_inv_cancel₀ (hlp n hn).ne', one_div]
  have hs := mul_le_mul_of_nonneg_left h₁ (pow_nonneg (div_nonneg (hlp n hn).le (hlp d hd).le) k)
  rw [← mul_assoc, hscale] at hs
  exact h₂.le.trans (hs.trans (mul_le_mul_of_nonneg_left hjet (pow_nonneg (inv_nonneg.mpr (hlp d hd).le) _)))

end FHKL.MarkovV091.Weighted
