import FHKLEvenStieltjes
import FHKLPairedRecovery
import FHKLPlanarInverseExact

open Module Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual Poisson observation in the paired-coefficient theorem. -/
def pairedPressure (e : Basis (Fin 2) ℝ E) (s y : ℝ) : ℝ :=
  (1/Real.pi) * ∫ t : ℝ, FHKL.Completion.kernel 0 y t * Real.log (planarWeight e (s+t))

def reflectedDifference (e : Basis (Fin 2) ℝ E) (f : Basis (Fin 2) ℝ F) (s t : ℝ) : ℝ :=
  (Paired.profile (fun t => Real.log (planarWeight e t)) s t -
   Paired.profile (fun t => Real.log (planarWeight f t)) s t) / 2

theorem reflectedDifference_even (e : Basis (Fin 2) ℝ E)
    (f : Basis (Fin 2) ℝ F) (s t : ℝ) :
    reflectedDifference e f s (-t) = reflectedDifference e f s t := by
  simp only [reflectedDifference, Paired.profile, ← sub_eq_add_neg, sub_neg_eq_add]
  ring

theorem reflectedDifference_continuous (e : Basis (Fin 2) ℝ E)
    (f : Basis (Fin 2) ℝ F) (s : ℝ) : Continuous (reflectedDifference e f s) := by
  have h₁ : Continuous (fun t : ℝ => s+t) := continuous_const.add continuous_id
  have h₂ : Continuous (fun t : ℝ => s-t) := continuous_const.sub continuous_id
  have h₃ := (planar_logWeight_continuous e).comp h₁
  have h₄ := (planar_logWeight_continuous e).comp h₂
  have h₅ := (planar_logWeight_continuous f).comp h₁
  have h₆ := (planar_logWeight_continuous f).comp h₂
  exact ((h₃.add h₄).sub (h₅.add h₆)).div_const 2

theorem reflectedDifference_tendsto (e : Basis (Fin 2) ℝ E)
    (f : Basis (Fin 2) ℝ F) (s : ℝ) :
    Tendsto (reflectedDifference e f s) atTop (𝓝 (Real.log ‖e 1‖ - Real.log ‖f 1‖)) := by
  have he := Paired.profile_zero_tail (e 0+s • e 1) (e 1) (e.ne_zero 1)
  have hf := Paired.profile_zero_tail (f 0+s • f 1) (f 1) (f.ne_zero 1)
  apply (he.sub hf).congr
  intro t
  -- Write the two translations explicitly, keeping the source planes distinct.
  rw [show Paired.profile (fun r => Real.log ‖(e 0+s • e 1)+r • e 1‖) 0 t =
        Paired.profile (fun r => Real.log ‖e 0+r • e 1‖) s t from by
    simp only [Paired.profile, zero_add, add_smul, sub_eq_add_neg, neg_smul, add_assoc]]
  rw [show Paired.profile (fun r => Real.log ‖(f 0+s • f 1)+r • f 1‖) 0 t =
        Paired.profile (fun r => Real.log ‖f 0+r • f 1‖) s t from by
    simp only [Paired.profile, zero_add, add_smul, sub_eq_add_neg, neg_smul, add_assoc]]
  unfold reflectedDifference
  ring

private theorem even_continuous_bounded_of_tendsto {h : ℝ → ℝ} {c : ℝ}
    (hh : Continuous h) (he : ∀ t, h (-t) = h t) (hT : Tendsto h atTop (𝓝 c)) :
    ∃ M, ∀ t, |h t| ≤ M := by
  have hE := (Metric.tendsto_nhds.mp hT) 1 zero_lt_one
  obtain ⟨r,hr⟩ := eventually_atTop.mp hE
  let R := max r 1
  have hb : BddAbove ((fun t : ℝ => |h t|) '' Icc 0 R) := isCompact_Icc.bddAbove_image hh.abs.continuousOn
  obtain ⟨M,hM⟩ := hb
  refine ⟨max M (|c|+1),fun t => ?_⟩
  have heq : h |t| = h t := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht,he]
  rw [← heq]
  by_cases ht : |t| ≤ R
  · exact (hM ⟨|t|, ⟨abs_nonneg _,ht⟩,rfl⟩).trans (le_max_left _ _)
  · have htail := hr |t| ((le_max_left _ _).trans (le_of_not_ge ht))
    rw [Real.dist_eq] at htail
    have htriangle : |h (|t|)| ≤ |h (|t|) - c| + |c| := by
      simpa only [sub_add_cancel] using abs_add_le (h |t|-c) c
    exact (htriangle.trans (by linarith)).trans (le_max_right _ _)

theorem pairedPressure_integrable [FiniteDimensional ℝ E]
    (e : Basis (Fin 2) ℝ E) (s : ℝ) {y : ℝ} (hy : 0 < y) :
    Integrable (fun t : ℝ => FHKL.Completion.kernel 0 y t * Real.log (planarWeight e (s+t))) := by
  obtain ⟨q,B,_,hB,_,hq,hb,_,_⟩ := uniform_coordinate_planar_spectral_factor e s 2 (by norm_num)
  exact (FHKL.Completion.spectral_factor_poisson_pressure
    (by norm_num : 0 < (2:ℕ)) hB hq
    (show Continuous (fun t : ℝ => planarWeight e (s+t)) by fun_prop)
    (fun t => norm_pos_iff.mpr (planar_slice_ne_zero e (s+t))) hb 0 y hy).1

theorem pairedPressure_diff_eq_resolvent [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (e : Basis (Fin 2) ℝ E) (f : Basis (Fin 2) ℝ F) (s x₀ : ℝ) {y : ℝ} (hy : 0 < y) :
    pairedPressure e s y - pairedPressure f s y =
      (y/Real.pi)*J (reflectedDifference e f s) x₀ 0 (y^2) := by
  let G := fun t : ℝ => FHKL.Completion.kernel 0 y t *
    (Real.log (planarWeight e (s+t)) - Real.log (planarWeight f (s+t)))
  have he := pairedPressure_integrable e s hy
  have hf := pairedPressure_integrable f s hy
  have hG : Integrable G := by simpa only [G,mul_sub] using he.sub hf
  have hGn : Integrable (fun t : ℝ => G (-t)) :=
    (Measure.measurePreserving_neg volume).integrable_comp_of_integrable hG
  have hg : (fun t : ℝ => y * ((reflectedDifference e f s t * resolvent x₀ t ^ 0) *
      resolvent (y^2) t)) = fun t => (G t+G (-t))/2 := by
    funext t
    simp only [reflectedDifference, Paired.profile, G, FHKL.Completion.kernel, sub_zero,
      resolvent, pow_zero, mul_one, neg_sq, ← sub_eq_add_neg, div_eq_mul_inv]
    rw [add_comm (t^2)]
    ring
  unfold pairedPressure
  rw [← mul_sub,← integral_sub he hf]
  simp only [← mul_sub]
  change (1/Real.pi) * (∫ t : ℝ, G t) = _
  have hI := integral_neg_eq_self G volume
  have hsym : (∫ t : ℝ, (G t+G (-t))/2) = ∫ t : ℝ, G t := by
    rw [integral_div, integral_add hG hGn,hI,add_self_div_two]
  rw [← hsym, ← hg, integral_const_mul]
  unfold J
  ring

theorem reflected_profile_eq_of_pairedPressure_eq_on [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (e : Basis (Fin 2) ℝ E) (f : Basis (Fin 2) ℝ F) (s : ℝ)
    {l r : ℝ} (hl : 0 < l) (hlr : l < r)
    (he : EqOn (pairedPressure e s) (pairedPressure f s) (Ioo l r)) :
    Paired.profile (fun t => Real.log (planarWeight e t)) s =
      Paired.profile (fun t => Real.log (planarWeight f t)) s := by
  have hr : 0 < r := hl.trans hlr
  have hab : l^2 < r^2 := pow_lt_pow_left₀ hlr hl.le (by norm_num)
  obtain ⟨x₀,hlo,hhi⟩ := exists_between hab
  have h₀ : 0 < l^2 := by positivity
  have hD := reflectedDifference_continuous e f s
  have hE := reflectedDifference_even e f s
  have ht := reflectedDifference_tendsto e f s
  obtain ⟨M,hM⟩ := even_continuous_bounded_of_tendsto hD hE ht
  have hz (x : ℝ) (hx : x ∈ Ioo (l^2) (r^2)) :
      J (reflectedDifference e f s) x₀ 0 x = 0 := by
    let y := Real.sqrt x
    have hxpos := h₀.trans hx.1
    have hy : 0 < y := Real.sqrt_pos.mpr hxpos
    have hys : y^2 = x := Real.sq_sqrt hxpos.le
    have hyI : y ∈ Ioo l r := by
      constructor
      · by_contra! h
        exact hx.1.not_ge (hys ▸ pow_le_pow_left₀ hy.le h 2)
      · by_contra! h
        exact hx.2.not_ge (hys ▸ pow_le_pow_left₀ hr.le h 2)
    have h := pairedPressure_diff_eq_resolvent e f s x₀ hy
    rw [he hyI,sub_self,hys] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (div_ne_zero hy.ne' Real.pi_ne_zero)
  have h := even_stieltjes_profile_injective hD hE ht hM h₀ ⟨hlo,hhi⟩ hz
  funext t
  have ht' := h t
  unfold reflectedDifference at ht'
  linarith

/-- Two exact pressure windows suffice to determine an arbitrary plane.
This is the reconstruction half of §14, independently of finite-table approximation. -/
theorem paired_two_center_recovery [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (e : Basis (Fin 2) ℝ E) (f : Basis (Fin 2) ℝ F)
    {l₀ r₀ l₁ r₁ : ℝ} (hl₀ : 0 < l₀) (hlr₀ : l₀ < r₀)
    (hl₁ : 0 < l₁) (hlr₁ : l₁ < r₁)
    (h₀ : EqOn (pairedPressure e 0) (pairedPressure f 0) (Ioo l₀ r₀))
    (h₁ : EqOn (pairedPressure e 1) (pairedPressure f 1) (Ioo l₁ r₁)) :
    ∀ a b : ℝ, ‖a • e 0 + b • e 1‖ = ‖a • f 0 + b • f 1‖ := by
  exact Paired.affine_plane_norm_eq_of_profiles (e 0) (e 1) (f 0) (f 1)
    (e.ne_zero 1) (f.ne_zero 1) (planar_slice_ne_zero e) (planar_slice_ne_zero f)
    (reflected_profile_eq_of_pairedPressure_eq_on e f 0 hl₀ hlr₀ h₀)
    (reflected_profile_eq_of_pairedPressure_eq_on e f 1 hl₁ hlr₁ h₁)

end FHKL.MarkovV091.Spectral
