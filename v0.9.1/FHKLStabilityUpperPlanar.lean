import FHKLStabilityDeconvExact
import FHKLPlanarInverseExact

open Filter Set MeasureTheory Module
noncomputable section
set_option maxHeartbeats 2200000
namespace FHKL.MarkovV091.Spectral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def logSlopeDiff (e : Basis (Fin 2) ℝ E) (f : Basis (Fin 2) ℝ F) (u : ℝ) : ℝ :=
    profileDifference e f (Real.exp u)

theorem planar_sech_difference (e : Basis (Fin 2) ℝ E) (f : Basis (Fin 2) ℝ F)
    (he : ∀ t, planarWeight e (-t) = planarWeight e t)
    (hf : ∀ t, planarWeight f (-t) = planarWeight f t) (u : ℝ) :
    stabilityConv sechKernel (logSlopeDiff e f) u =
      sechPressure (planarWeight e) u - sechPressure (planarWeight f) u := by
  unfold stabilityConv
  rw [← integral_neg_eq_self (μ:=volume)]
  unfold sechPressure
  have h₁ : Integrable (fun v => sechKernel v*Real.log (planarWeight e (Real.exp (u+v)))) :=
    planar_sechWeight_integrable e he u
  have h₂ : Integrable (fun v => sechKernel v*Real.log (planarWeight f (Real.exp (u+v)))) :=
    planar_sechWeight_integrable f hf u
  rw [← integral_sub h₁ h₂]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  dsimp only
  have hv : sechKernel (-v) = sechKernel v := by simp [sechKernel]
  rw [hv]
  unfold logSlopeDiff profileDifference
  rw [sub_neg_eq_add,mul_sub]

theorem planar_obj_bdd (e : Basis (Fin 2) ℝ E)
    (he₀ : ‖e 0‖ = 1) (he₁ : ‖e 1‖ = 1)
    (he : ∀ t, planarWeight e (-t) = planarWeight e t)
    {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    BddBelow (range (fun u => sechPressure (planarWeight e) u-a*u)) := by
  have hb := signInvariant_normalized_planar_bounds he₀ he₁ he
  apply bddBelow_pressure_objective _ _ ha.1.le ha.2.le
  intro u
  exact max_zero_le_sechPressure (fun t => (le_max_left _ _).trans (hb t).1)
    (fun t => (le_max_right _ _).trans (hb t).1) u (planar_sechWeight_integrable e he u)

theorem planar_pressure_stability (e : Basis (Fin 2) ℝ E) (f : Basis (Fin 2) ℝ F)
    (he₀ : ‖e 0‖ = 1) (he₁ : ‖e 1‖ = 1) (hf₀ : ‖f 0‖ = 1) (hf₁ : ‖f 1‖ = 1)
    (he : ∀ t, planarWeight e (-t) = planarWeight e t)
    (hf : ∀ t, planarWeight f (-t) = planarWeight f t)
    {ε : ℝ} (hS : ∀ a ∈ Ioo (0:ℝ) 1,
      |Spectrum.spectrum (sechPressure (planarWeight e)) a -
        Spectrum.spectrum (sechPressure (planarWeight f)) a| ≤ ε) (u : ℝ) :
    |stabilityConv sechKernel (logSlopeDiff e f) u| ≤ ε := by
  let P := sechPressure (planarWeight e)
  let Q := sechPressure (planarWeight f)
  rw [planar_sech_difference e f he hf]
  change |P u-Q u| ≤ ε
  have hi (a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
      Spectrum.spectrum P a+a*u ≤ P u ∧ Spectrum.spectrum Q a+a*u ≤ Q u := by
    constructor
    · have h := csInf_le (planar_obj_bdd e he₀ he₁ he ha) (mem_range_self u)
      change Spectrum.spectrum P a ≤ P u-a*u at h
      linarith only [h]
    · have h := csInf_le (planar_obj_bdd f hf₀ hf₁ hf ha) (mem_range_self u)
      change Spectrum.spectrum Q a ≤ Q u-a*u at h
      linarith only [h]
  have hPQ : P u ≤ Q u+ε := by
    have hPe : Spectrum.pressureFrom (Spectrum.spectrum P) u = P u :=
      planar_pressureFrom_spectrum e he₀ he₁ he u
    rw [← hPe]
    apply csSup_le ((show (Ioo (0:ℝ) 1).Nonempty from ⟨1/2,by norm_num⟩).image _)
    rintro _ ⟨a,ha,rfl⟩
    have h := (abs_le.mp (hS a ha)).2
    change Spectrum.spectrum P a-Spectrum.spectrum Q a ≤ ε at h
    change Spectrum.spectrum P a+a*u ≤ Q u+ε
    linarith only [h,(hi a ha).2]
  have hQP : Q u ≤ P u+ε := by
    have hQf : Spectrum.pressureFrom (Spectrum.spectrum Q) u = Q u :=
      planar_pressureFrom_spectrum f hf₀ hf₁ hf u
    rw [← hQf]
    apply csSup_le ((show (Ioo (0:ℝ) 1).Nonempty from ⟨1/2,by norm_num⟩).image _)
    rintro _ ⟨a,ha,rfl⟩
    have h := (abs_le.mp (hS a ha)).1
    change -ε ≤ Spectrum.spectrum P a-Spectrum.spectrum Q a at h
    change Spectrum.spectrum Q a+a*u ≤ P u+ε
    linarith only [h,(hi a ha).1]
  exact abs_le.mpr ⟨by linarith only [hQP],by linarith only [hPQ]⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem planar_log_profile_bound (e : Basis (Fin 2) ℝ E) (f : Basis (Fin 2) ℝ F)
    (he₀ : ‖e 0‖ = 1) (he₁ : ‖e 1‖ = 1) (hf₀ : ‖f 0‖ = 1) (hf₁ : ‖f 1‖ = 1)
    (he : ∀ t, planarWeight e (-t) = planarWeight e t)
    (hf : ∀ t, planarWeight f (-t) = planarWeight f t) :
    ∀ u, |logSlopeDiff e f u| ≤ Real.log 2 := by
  intro u
  let t := Real.exp u
  change |Real.log (planarWeight e t)-Real.log (planarWeight f t)| ≤ Real.log 2
  have hb := signInvariant_normalized_planar_bounds he₀ he₁ he t
  have hc := signInvariant_normalized_planar_bounds hf₀ hf₁ hf t
  have hm : 1+|t| ≤ 2*max 1 |t| := by linarith [le_max_left (1:ℝ) |t|,le_max_right (1:ℝ) |t|]
  have he2 : planarWeight e t ≤ 2*planarWeight f t :=
    hb.2.trans (hm.trans (mul_le_mul_of_nonneg_left hc.1 (by norm_num)))
  have hf2 : planarWeight f t ≤ 2*planarWeight e t :=
    hc.2.trans (hm.trans (mul_le_mul_of_nonneg_left hb.1 (by norm_num)))
  have hp := norm_pos_iff.mpr (planar_slice_ne_zero e t)
  have hq := norm_pos_iff.mpr (planar_slice_ne_zero f t)
  have h₁ := Real.log_le_log hp he2
  have h₂ := Real.log_le_log hq hf2
  rw [Real.log_mul (by norm_num) hq.ne'] at h₁
  rw [Real.log_mul (by norm_num) hp.ne'] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

private theorem planar_coordinate_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (g : Basis (Fin 2) ℝ V) (b : ℝ) {a : ℝ} (ha : a ≠ 0) :
    ‖a • g 0+b • g 1‖ = |a| *planarWeight g (b/a) := by
  change ‖a • g 0+b • g 1‖ = |a| *‖g 0+(b/a) • g 1‖
  rw [← Real.norm_eq_abs,← norm_smul,smul_add,smul_smul,show a*(b/a)=b by field_simp [ha]]

/-- The upper half of optimal planar stability, stated pointwise on all nonzero
coordinate pairs. Taking a supremum gives the upper bound in the manuscript. -/
theorem paper_planar_stability_upper :
    ∃ C e₀ : ℝ, 0 < C ∧ 0 < e₀ ∧ ∀
    (e : Basis (Fin 2) ℝ E) (f : Basis (Fin 2) ℝ F),
    ‖e 0‖ = 1 → ‖e 1‖ = 1 → ‖f 0‖ = 1 → ‖f 1‖ = 1 →
    (∀ t, planarWeight e (-t) = planarWeight e t) →
    (∀ t, planarWeight f (-t) = planarWeight f t) →
    ∀ ε : ℝ, 0 < ε → ε ≤ e₀ →
    (∀ a ∈ Ioo (0:ℝ) 1,
      |Spectrum.spectrum (sechPressure (planarWeight e)) a -
        Spectrum.spectrum (sechPressure (planarWeight f)) a| ≤ ε) →
    ∀ (a b : ℝ), (a,b) ≠ (0,0) →
      |Real.log (‖a • e 0+b • e 1‖/‖a • f 0+b • f 1‖)| ≤ C/Real.log (1/ε) := by
  obtain ⟨C,e₀,hC,he₀,hRule⟩ := sech_logarithmic_inversion (L:=2) (by norm_num)
  refine ⟨C,e₀,hC,he₀,?_⟩
  intro e f hE₀ hE₁ hF₀ hF₁ hE hF ε hε hε₀ hS
  let h := logSlopeDiff e f
  have hm : Measurable h := (planar_logWeight_continuous e).measurable.comp Real.continuous_exp.measurable |>.sub
    ((planar_logWeight_continuous f).measurable.comp Real.continuous_exp.measurable)
  have heL := logProfile_lipschitz (fun t => norm_pos_iff.mpr (planar_slice_ne_zero e t)) hE
  have hfL := logProfile_lipschitz (fun t => norm_pos_iff.mpr (planar_slice_ne_zero f t)) hF
  have hhL : ∀ x y, |h x-h y| ≤ 2*|x-y| := by
    intro x y
    have hE' := heL.dist_le_mul x y
    have hF' := hfL.dist_le_mul x y
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at hE' hF'
    change |(logProfile (e 0) (e 1) x-logProfile (f 0) (f 1) x)-
      (logProfile (e 0) (e 1) y-logProfile (f 0) (f 1) y)| ≤ _
    rw [show ∀ a b c d : ℝ, (a-b)-(c-d) = (a-c)-(b-d) by intros; ring]
    have hh := abs_sub_le (logProfile (e 0) (e 1) x-logProfile (e 0) (e 1) y) 0
      (logProfile (f 0) (f 1) x-logProfile (f 0) (f 1) y)
    rw [sub_zero,zero_sub,abs_neg] at hh
    exact hh.trans (by linarith only [hE',hF'])
  have hMain := hRule h hm ⟨Real.log 2,planar_log_profile_bound e f hE₀ hE₁ hF₀ hF₁ hE hF⟩
    hhL ε hε hε₀ (planar_pressure_stability e f hE₀ hE₁ hF₀ hF₁ hE hF hS)
  have hNN : 0 ≤ C/Real.log (1/ε) := (abs_nonneg _).trans (hMain 0)
  intro a b hz
  by_cases ha : a=0
  · subst a
    have hb : b ≠ 0 := fun h => hz (by simp [h])
    simpa [hE₁,hF₁,norm_smul,abs_ne_zero.mpr hb] using hNN
  by_cases hb : b=0
  · subst b
    simpa [hE₀,hF₀,norm_smul,abs_ne_zero.mpr ha] using hNN
  let t := b/a
  have ht : t ≠ 0 := div_ne_zero hb ha
  rw [planar_coordinate_norm e b ha,planar_coordinate_norm f b ha,mul_div_mul_left _ _ (abs_ne_zero.mpr ha),
    Real.log_div (norm_pos_iff.mpr (planar_slice_ne_zero e t)).ne'
      (norm_pos_iff.mpr (planar_slice_ne_zero f t)).ne']
  have hv := hMain (Real.log |t|)
  unfold h logSlopeDiff profileDifference at hv
  rw [Real.exp_log (abs_pos.mpr ht)] at hv
  rcases le_or_gt 0 t with ht₀|ht₀
  · rwa [abs_of_nonneg ht₀] at hv
  · rwa [abs_of_neg ht₀,hE,hF] at hv

end FHKL.MarkovV091.Spectral
