import FHKLStabilityOscTails

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
set_option maxHeartbeats 2700000
namespace FHKL.MarkovV091.Spectral

def stabilityOscillationMass (l : ℝ) : ℝ := ∫ t, |stabilityOscillationD2 l t|

private theorem scaleCauchy {l : ℝ} (hl : 0 < l) :
    Integrable (fun t : ℝ => l/(1+(l*t)^2)) ∧
    (∫ t : ℝ, l/(1+(l*t)^2)) = Real.pi := by
  have h := integrable_inv_one_add_sq.comp_mul_left' hl.ne'
  have he (t : ℝ) : l/(1+(l*t)^2) = l*(1+(l*t)^2)⁻¹ := div_eq_mul_inv _ _
  simp_rw [he]
  refine ⟨h.const_mul l,?_⟩
  rw [integral_const_mul]
  have h' := Measure.integral_comp_mul_left (fun v : ℝ => (1+v^2)⁻¹) l
  rw [h',abs_of_pos (inv_pos.mpr hl),smul_eq_mul,integral_univ_inv_one_add_sq,
    ← mul_assoc,mul_inv_cancel₀ hl.ne',one_mul]

theorem stabilityOscillation_uniform_mass_tails :
    ∃ C : ℝ, 0 < C ∧ ∀ l ≥ 1,
      let Q := fun u => |stabilityOscillationD2 l u|
      let m := stabilityOscillationMass l
      Integrable (stabilityOscillationD2 l) ∧ Integrable (fun u => u*Q u) ∧
      0 ≤ m ∧ m ≤ C ∧
      (∀ u, leftMass Q u ≤ C*stabilityLogistic u) ∧
      (∀ u, m-leftMass Q u ≤ C*(1-stabilityLogistic u)) := by
  obtain ⟨B,hB,hbd⟩ := stabilityOscillation_uniform_curvature
  refine ⟨2*B*Real.pi,by positivity,?_⟩
  intro l hl
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  let Q (u : ℝ) := |stabilityOscillationD2 l u|
  let m := stabilityOscillationMass l
  let D (u : ℝ) := l/(1+(l*u)^2)
  have hD : Integrable D := (scaleCauchy hl0).1
  have hDmass : (∫ t, D t) = Real.pi := (scaleCauchy hl0).2
  have hD0 (u : ℝ) : 0 ≤ D u := by unfold D; positivity
  have hJ (u : ℝ) : Q u ≤ B*D u*Real.exp (-2*|u|) := hbd l hl u
  have hQ (u : ℝ) : 0 ≤ Q u := abs_nonneg _
  have hB0 (u : ℝ) : 0 ≤ B*D u := mul_nonneg hB.le (hD0 u)
  have hQle (u : ℝ) : Q u ≤ B*D u := (hJ u).trans
    (mul_le_of_le_one_right (hB0 _) (Real.exp_le_one_iff.mpr (by linarith only [abs_nonneg u])))
  have hG₂ := (stabilityOscillation_explicit_derivatives l).2.2
  have hi : Integrable (stabilityOscillationD2 l) :=
    (hD.const_mul B).mono' hG₂.aestronglyMeasurable (Eventually.of_forall hQle)
  have hmI : Integrable (fun u => u*Q u) := by
    apply (hD.const_mul B).mono' (continuous_id.mul hG₂.abs).aestronglyMeasurable
    apply Eventually.of_forall
    intro u
    change ‖u*Q u‖ ≤ B*D u
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hQ u)]
    have hh : |u| *Real.exp (-2*|u|) ≤ 1 := by
      have h : |u| ≤ Real.exp (2*|u|) := by linarith only [Real.add_one_le_exp (2*|u|),abs_nonneg u]
      rw [show (-2:ℝ)*|u| = -(2*|u|) by ring,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
      exact h
    refine (mul_le_mul_of_nonneg_left (hJ u) (abs_nonneg u)).trans ?_
    rw [mul_left_comm |u|,mul_assoc]
    simpa only [mul_assoc] using mul_le_of_le_one_right (hB0 u) hh
  have hm0 : 0 ≤ m := integral_nonneg hQ
  have hmB : m ≤ B*Real.pi := by
    have h := integral_mono hi.abs (hD.const_mul B) hQle
    rw [integral_const_mul,hDmass] at h
    exact h
  have hmP (u : ℝ) : m-leftMass Q u = ∫ t in Ioi u, Q t := by
    have h := integral_add_compl (μ:=volume) (s:=Iic u) measurableSet_Iic hi.abs
    rw [compl_Iic] at h
    change leftMass Q u + (∫ t in Ioi u, Q t) = m at h
    linarith only [h]
  have hLeft_mass (u : ℝ) : leftMass Q u ≤ m := by
    have h := setIntegral_le_integral (s:=Iic u) hi.abs (Eventually.of_forall hQ)
    exact h
  have hLeft_nonneg (u : ℝ) : 0 ≤ leftMass Q u := integral_nonneg hQ
  have hHalf (u : ℝ) (hu : 0 ≤ u) : (1/2:ℝ) ≤ stabilityLogistic u := by
    unfold stabilityLogistic
    apply (le_div_iff₀ (by positivity)).mpr
    have h := Real.one_le_exp (show 0 ≤ 2*u by positivity)
    linarith only [h]
  have hHalf' (u : ℝ) (hu : u ≤ 0) : (1/2:ℝ) ≤ 1-stabilityLogistic u := by
    have h := Real.exp_le_one_iff.mpr (show 2*u ≤ 0 by linarith only [hu])
    have hl : stabilityLogistic u ≤ (1/2:ℝ) := by
      unfold stabilityLogistic
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [h]
    linarith only [hl]
  change Integrable (stabilityOscillationD2 l) ∧ Integrable (fun u => u*Q u) ∧
      0 ≤ m ∧ m ≤ 2*B*Real.pi ∧
      (∀ u, leftMass Q u ≤ (2*B*Real.pi)*stabilityLogistic u) ∧
      (∀ u, m-leftMass Q u ≤ (2*B*Real.pi)*(1-stabilityLogistic u))
  have hbπ : 0 ≤ B*Real.pi := by positivity
  refine ⟨hi,hmI,hm0,by linarith only [hmB,hbπ],?_,?_⟩
  · intro u
    rcases le_or_gt 0 u with hu|hu
    · have h := mul_le_mul_of_nonneg_left (hHalf u hu) (show 0 ≤ 2*B*Real.pi by positivity)
      exact (hLeft_mass u).trans (hmB.trans (by linarith only [h]))
    · have hle (t : ℝ) (ht : t ∈ Iic u) : Q t ≤ (B*Real.exp (2*u))*D t := by
        have ht' : t ≤ u := ht
        have h := hJ t
        rw [abs_of_neg (ht'.trans_lt hu),show ∀ t : ℝ, (-2)*(-t)=2*t by intro t; ring] at h
        have he := Real.exp_le_exp.mpr (show 2*t ≤ 2*u by linarith only [ht'])
        exact h.trans ((mul_le_mul_of_nonneg_left he (hB0 t)).trans_eq (by ring))
      have hInt := setIntegral_mono_on hi.abs.integrableOn (hD.const_mul _).integrableOn
        measurableSet_Iic hle
      have huD : (∫ t in Iic u, D t) ≤ Real.pi := by
        have hh := setIntegral_le_integral (s:=Iic u) hD (Eventually.of_forall hD0)
        rwa [hDmass] at hh
      unfold leftMass
      rw [integral_const_mul] at hInt
      refine hInt.trans ((mul_le_mul_of_nonneg_left huD (show 0 ≤ B*Real.exp (2*u) by positivity)).trans ?_)
      have h := mul_le_mul_of_nonneg_left ((stabilityLogistic_tail_comparisons u).1 hu.le)
        (show 0 ≤ 2*B*Real.pi by positivity)
      convert h using 1
      ring
  · intro u
    rcases le_or_gt u 0 with hu|hu
    · have h := mul_le_mul_of_nonneg_left (hHalf' u hu) (show 0 ≤ 2*B*Real.pi by positivity)
      linarith only [h,hmB,hLeft_nonneg u]
    · have hle (t : ℝ) (ht : t ∈ Ioi u) : Q t ≤ (B*Real.exp (-2*u))*D t := by
        have ht' : u < t := ht
        have h := hJ t
        rw [abs_of_pos (hu.trans ht')] at h
        have he := Real.exp_le_exp.mpr (show -2*t ≤ -2*u by linarith only [ht'])
        exact h.trans ((mul_le_mul_of_nonneg_left he (hB0 t)).trans_eq (by ring))
      have hInt := setIntegral_mono_on hi.abs.integrableOn (hD.const_mul _).integrableOn
        measurableSet_Ioi hle
      have huD : (∫ t in Ioi u, D t) ≤ Real.pi := by
        have hh := setIntegral_le_integral (s:=Ioi u) hD (Eventually.of_forall hD0)
        rwa [hDmass] at hh
      rw [hmP]
      rw [integral_const_mul] at hInt
      refine hInt.trans ((mul_le_mul_of_nonneg_left huD (show 0 ≤ B*Real.exp (-2*u) by positivity)).trans ?_)
      have h := mul_le_mul_of_nonneg_left ((stabilityLogistic_tail_comparisons u).2 hu.le)
        (show 0 ≤ 2*B*Real.pi by positivity)
      convert h using 1
      ring
end FHKL.MarkovV091.Spectral
