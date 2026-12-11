import FHKLDiamondPressure
import FHKLCurvatureRigidity

open Module Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace FHKL.MarkovV091.Spectral

theorem sech_score_compare
    {p q : ℝ → ℝ} (hp : Measurable p) (hq : Measurable q)
    (hpb : ∀ t, p t ∈ Icc (0:ℝ) 1) (hqb : ∀ t, q t ∈ Icc (0:ℝ) 1)
    (hcross : ∀ {x y : ℝ}, x ≤ y → q x ≤ p x → q y ≤ p y)
    (u : ℝ) (hmean : (∫ t : ℝ, sechKernel (u-t)*p t) = ∫ t : ℝ, sechKernel (u-t)*q t) :
    let D (f : ℝ → ℝ) := ∫ t : ℝ, (sechKernel (u-t)*f t)*sechScore (u-t)
    D q ≤ D p ∧ (D q = D p → p =ᵐ[volume] q) := by
  let H (t : ℝ) := sechKernel (u-t)*(p t-q t)
  let ψ (t : ℝ) := sechScore (u-t)
  have habs (t : ℝ) : |p t-q t| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [(hpb t).1,(hqb t).2],by linarith [(hpb t).2,(hqb t).1]⟩
  have habsp (t : ℝ) : |p t| ≤ 1 := (abs_of_nonneg (hpb t).1).symm ▸ (hpb t).2
  have habsq (t : ℝ) : |q t| ≤ 1 := (abs_of_nonneg (hqb t).1).symm ▸ (hqb t).2
  have hI : Integrable H := shiftedKernel_mul_integrable (hp.sub hq) habs u
  have hIψ : Integrable (fun t => H t*ψ t) := shiftedScore_mul_integrable (hp.sub hq) habs u
  have hZ : (∫ t : ℝ, H t) = 0 := by
    unfold H
    rw [show (fun t : ℝ => sechKernel (u-t)*(p t-q t)) =
        fun t => sechKernel (u-t)*p t-sechKernel (u-t)*q t from funext (fun t => mul_sub _ _ _),
      integral_sub (shiftedKernel_mul_integrable hp habsp u) (shiftedKernel_mul_integrable hq habsq u),
      hmean,sub_self]
  have hψ : StrictMono ψ := by
    intro x y h
    exact sechScore_strictAnti (by linarith)
  have heq : (∫ t : ℝ, H t*ψ t) =
      (∫ t : ℝ, (sechKernel (u-t)*p t)*sechScore (u-t)) -
        ∫ t : ℝ, (sechKernel (u-t)*q t)*sechScore (u-t) := by
    simp only [H,ψ,mul_sub,sub_mul]
    exact integral_sub (shiftedScore_mul_integrable hp habsp u) (shiftedScore_mul_integrable hq habsq u)
  have he (hae : H =ᵐ[volume] 0) : p =ᵐ[volume] q := by
    filter_upwards [hae] with t ht
    have ht' : sechKernel (u-t)*(p t-q t) = 0 := ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp ht').resolve_left (sechKernel_positive _).ne')
  have hcert : 0 ≤ (∫ t : ℝ, H t*ψ t) ∧
      ((∫ t : ℝ, H t*ψ t) = 0 → H =ᵐ[volume] 0) := by
    by_cases hpos : ∀ t, 0 ≤ H t
    · have h0 := (integral_eq_zero_iff_of_nonneg hpos hI).mp hZ
      have hh : (∫ t : ℝ, H t*ψ t) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [h0] with t ht
        simp [ht]
      exact ⟨hh.ge,fun _ => h0⟩
    by_cases hneg : ∀ t, H t ≤ 0
    · have h0 := (integral_eq_zero_iff_of_nonneg (fun t => neg_nonneg.mpr (hneg t))
          hI.neg).mp (by rw [integral_neg,hZ,neg_zero])
      have h0' : H =ᵐ[volume] 0 := by
        filter_upwards [h0] with t ht
        exact neg_eq_zero.mp ht
      have hh : (∫ t : ℝ, H t*ψ t) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [h0'] with t ht
        simp [ht]
      exact ⟨hh.ge,fun _ => h0'⟩
    push_neg at hpos hneg
    obtain ⟨x,hx⟩ := hpos
    obtain ⟨y,hy⟩ := hneg
    have hs (t : ℝ) : 0 ≤ H t ↔ q t ≤ p t := by
      unfold H
      rw [mul_nonneg_iff_of_pos_left (sechKernel_positive _),sub_nonneg]
    let T := {t : ℝ | 0 ≤ H t}
    have hT : T.Nonempty := ⟨y,hy.le⟩
    have hb : BddBelow T := ⟨x,by
      intro t ht
      by_contra! hn
      exact hx.not_ge ((hs x).mpr (hcross hn.le ((hs t).mp ht)))⟩
    let c := sInf T
    have hl (a : ℝ) (ha : a < c) : H a ≤ 0 := by
      by_contra! ha'
      exact ha.not_ge (csInf_le hb (show a ∈ T from ha'.le))
    have hr (a : ℝ) (ha : a > c) : 0 ≤ H a := by
      obtain ⟨b,hb,hba⟩ := exists_lt_of_csInf_lt hT ha
      exact (hs a).mpr (hcross hba.le ((hs b).mp hb))
    exact ⟨Spectrum.integral_score_nonneg_of_crossing hI hIψ hZ hψ.monotone hl hr,
      (Spectrum.integral_score_eq_zero_iff_of_crossing hI hIψ hZ (measure_singleton c) hψ hl hr).mp⟩
  rw [heq] at hcert
  dsimp only
  exact ⟨sub_nonneg.mp hcert.1,fun h => he (hcert.2 (sub_eq_zero.mpr h.symm))⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem planar_deriv_eq_shifted_slope
    (e : Basis (Fin 2) ℝ E)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t) (u : ℝ) :
    deriv (sechPressure (planarWeight e)) u =
      ∫ t : ℝ, sechKernel (u-t)*profileSlope (logProfile (e 0) (e 1)) t := by
  have hp (t : ℝ) : 0 < planarWeight e t := norm_pos_iff.mpr (planar_slice_ne_zero e t)
  have hm : Monotone (logProfile (e 0) (e 1)) := fun _ _ h =>
    sub_nonneg.mp (logProfile_secant_bounds hp he h).1
  have hD := (sechProfile_hasDerivAt (logProfile_convex hp he) (logProfile_lipschitz hp he)
    hm u (planar_sechWeight_integrable e he u)).2.deriv
  exact hD.trans (shiftedKernel_eq_original _ u).symm

/-- At a matched order ratio, the actual second pressure derivative is at
least the diamond's. Equality identifies the right slope almost everywhere. -/
theorem planar_pressure_curvature_lower_diamond
    (e : Basis (Fin 2) ℝ E) (hx : ‖e 0‖ = 1) (hy : ‖e 1‖ = 1)
    (he : ∀ t : ℝ, planarWeight e (-t) = planarWeight e t)
    {u v : ℝ} (hmatch : deriv (sechPressure (planarWeight e)) u = deriv diamondPressure v) :
    let P := sechPressure (planarWeight e)
    deriv (deriv diamondPressure) v ≤ deriv (deriv P) u ∧
    (deriv (deriv diamondPressure) v = deriv (deriv P) u →
      profileSlope (logProfile (e 0) (e 1)) =ᵐ[volume] (fun t => logistic (t-(u-v)))) := by
  let P := sechPressure (planarWeight e)
  let b := u-v
  let f := logProfile (e 0) (e 1)
  let p := profileSlope f
  let q := fun t => logistic (t-b)
  have hp (t : ℝ) : 0 < planarWeight e t := norm_pos_iff.mpr (planar_slice_ne_zero e t)
  have hpc : ConvexOn ℝ univ f := logProfile_convex hp he
  have hpm : Measurable p := (profileSlope_monotone hpc).measurable
  have hqm : Measurable q := (logistic_continuous.comp (continuous_id.sub continuous_const)).measurable
  have hpb (t : ℝ) : p t ∈ Icc (0:ℝ) 1 :=
    profileSlope_bounds hpc (logProfile_secant_bounds hp he) t
  have hqb (t : ℝ) : q t ∈ Icc (0:ℝ) 1 := mem_Icc_of_Ioo (logistic_mem_Ioo _)
  have hcross {x y : ℝ} (hxy : x ≤ y) (hx' : q x ≤ p x) : q y ≤ p y :=
    logProfile_one_crossing hx hy he b hxy hx'
  have hmean : (∫ t : ℝ, sechKernel (u-t)*p t) = ∫ t : ℝ, sechKernel (u-t)*q t := by
    rw [← planar_deriv_eq_shifted_slope e he, ← diamond_slope_shifted b u,
      show u-b=v by dsimp [b]; ring]
    exact hmatch
  have hcmp := sech_score_compare hpm hqm hpb hqb hcross u hmean
  have hI₁ := sech_shifted_hasDerivAt hpm (fun t => by
    rw [abs_of_nonneg (hpb t).1]; exact (hpb t).2) u
  have hI₂ := sech_shifted_hasDerivAt hqm (fun t => by
    rw [abs_of_nonneg (hqb t).1]; exact (hqb t).2) u
  have h₁ : deriv P = fun t : ℝ => ∫ a : ℝ, sechKernel (t-a)*p a :=
    funext (planar_deriv_eq_shifted_slope e he)
  have h₂ : (fun t : ℝ => deriv diamondPressure (t-b)) =
      fun t : ℝ => ∫ a : ℝ, sechKernel (t-a)*q a := funext (diamond_slope_shifted b)
  have htranslate : v+b=u := by dsimp [b]; ring
  rw [← h₁] at hI₁
  rw [← h₂] at hI₂
  have hI₂' : HasDerivAt (fun t : ℝ => deriv diamondPressure (t-b))
      (∫ a : ℝ, (sechKernel (u-a)*q a)*sechScore (u-a)) (v+b) := by
    rw [htranslate]
    exact hI₂
  have hh := hI₂'.comp v ((hasDerivAt_id v).add_const b)
  change HasDerivAt ((fun t : ℝ => deriv diamondPressure (t-b)) ∘ (fun t => id t+b))
    ((∫ a : ℝ, (sechKernel (u-a)*q a)*sechScore (u-a))*1) v at hh
  have hshift : (fun t : ℝ => deriv diamondPressure (t-b)) ∘ (fun t => id t+b)
      = deriv diamondPressure := by funext t; simp
  rw [hshift] at hh
  have hhh := hh.deriv
  rw [mul_one] at hhh
  change deriv (deriv diamondPressure) v ≤ deriv (deriv P) u ∧ _
  rw [hhh,hI₁.deriv]
  exact hcmp

end FHKL.MarkovV091.Spectral
