import FHKLNormCornerWeight
import Mathlib.Analysis.Calculus.Deriv.Shift

open Filter Set Module FHKL FHKL.NormGeometry FHKL.MarkovV091.Spectral
open scoped Topology
noncomputable section
set_option maxHeartbeats 1100000
namespace FHKL.MarkovV091

private theorem hasDerivAt_of_reflected_derivatives {F : ℝ → ℝ} {a : ℝ}
    (hplus : HasDerivWithinAt F a (Ioi 0) 0)
    (hminus : HasDerivWithinAt (fun t => F (-t)) (-a) (Ioi 0) 0) :
    HasDerivAt F a 0 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  refine ⟨?_,(hasDerivWithinAt_iff_tendsto_slope' notMem_Ioi_self).mp hplus⟩
  have hN : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · have hC : Continuous (fun t : ℝ => -t) := continuous_neg
      have h0 : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
        simpa only [neg_zero] using (hC.continuousAt (x:=0)).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · have h0 : ∀ᶠ s : ℝ in 𝓝[<] 0, s ∈ Iio 0 := self_mem_nhdsWithin
      exact h0.mono (fun s hs => show 0 < -s from neg_pos.mpr (show s < 0 from hs))
  have hm := (((hasDerivWithinAt_iff_tendsto_slope' notMem_Ioi_self).mp hminus).comp hN).neg
  rw [neg_neg] at hm
  convert hm using 1
  funext t
  simp [slope_def_field,div_neg]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The paper's norm corollary for an arbitrary translated basepoint and additive
weight constant, including its equivalent homogeneous-polynomial asymptotic. -/
theorem paper_planar_norm_corner_all (e : Basis (Fin 2) ℝ E) (c x₀ : ℝ)
    (hnd : ¬DifferentiableAt ℝ (fun t => c+Real.log ‖e 0+t • e 1‖) x₀) :
    ∃ κ : ℝ, 0 < κ ∧
      (∃ a b : ℝ, κ = a-b ∧
        HasDerivWithinAt (fun t : ℝ => c+Real.log ‖e 0+(x₀+t) • e 1‖) a (Ioi 0) 0 ∧
        HasDerivWithinAt (fun t : ℝ => c+Real.log ‖e 0+(x₀+(-t)) • e 1‖) (-b) (Ioi 0) 0) ∧
      (∀ k : ℕ, 1 ≤ k →
        Tendsto (fun d : ℕ => Weighted.jet (fun t => c+Real.log ‖e 0+t • e 1‖) x₀ d k /
          (Real.exp ((d:ℝ)*(c+Real.log ‖e 0+x₀ • e 1‖))*(scale d)^k))
          atTop (𝓝 ((κ/Real.pi)^k))) ∧
      (∀ k : ℕ, 1 ≤ k →
        Tendsto (fun d : ℕ => homogeneousDirectional (e 0+x₀ • e 1) (e 1) d k /
          (‖e 0+x₀ • e 1‖^d*(scale d)^k))
          atTop (𝓝 ((κ/Real.pi)^k))) := by
  let v := e 0+x₀ • e 1
  let y := e 1
  let m := ‖v‖
  let Q (t : ℝ) := c+Real.log ‖e 0+t • e 1‖
  let R (t : ℝ) := Real.log ‖v+t • y‖
  have hm : 0 < m := norm_pos_iff.mpr (planar_slice_ne_zero e x₀)
  have hchart (t : ℝ) : Q (x₀+t) = c+R t := by
    dsimp [Q,R,v,y]
    rw [add_smul,add_assoc]
  obtain ⟨f,g,hf,hg,hfg,hfd,hgd⟩ := two_norm_support_slopes v y
  let a := f y/m
  let b := g y/m
  have hpa : HasDerivWithinAt R a (Ioi 0) 0 := by
    simpa only [m,a,R,zero_smul,add_zero] using
      hfd.log (by simpa only [zero_smul,add_zero] using hm.ne')
  have hmb : HasDerivWithinAt (fun t => R (-t)) (-b) (Ioi 0) 0 := by
    simpa only [m,b,R,neg_div,neg_zero,zero_smul,add_zero] using
      hgd.log (by simpa only [neg_zero,zero_smul,add_zero] using hm.ne')
  have hle : b ≤ a := div_le_div_of_nonneg_right (hfg g hg).2 hm.le
  have hκ : 0 < a-b := by
    by_contra! hn
    have hab : a=b := le_antisymm (sub_nonpos.mp hn) hle
    have hR := hasDerivAt_of_reflected_derivatives hpa (by rwa [hab])
    have hF : HasDerivAt (fun t => c+R t) a 0 := hR.const_add _
    have hF' : HasDerivAt (fun t => c+R t) a (x₀+(-x₀)) := by simpa only [add_neg_cancel] using hF
    have hg := HasDerivAt.comp_add_const x₀ (-x₀) hF'
    have he : (fun t => c+R (t + -x₀)) = Q := by
      funext t
      rw [← hchart, show x₀+(t+ -x₀)=t by ring]
    rw [he] at hg
    exact hnd hg.differentiableAt
  obtain ⟨δ,ω,hR⟩ := cornerH2_of_reflected_derivatives hpa hmb
  have hQ : CornerH2 Q x₀ δ a b ω := by
    obtain ⟨hδ,hδ1,hM,hω,hrem⟩ := hR
    refine ⟨hδ,hδ1,hM,hω,?_⟩
    intro t ht
    have h := hrem t ht
    have hc : centeredWeight Q x₀ t = centeredWeight R 0 t := by
      unfold centeredWeight
      rw [hchart, zero_add, ← show Q (x₀+0) = Q x₀ by simp, hchart]
      ring
    rwa [hc]
  have hmin (t : ℝ) : R 0+Real.log (max |1+b*t| |1+a*t|) ≤ R t := by
    have hbound (F : E →L[ℝ] ℝ) (hF : Norms F v) :
        m * |1+(F y/m)*t| ≤ ‖v+t • y‖ := by
      have h := abs_apply_le F hF.1 (v+t • y)
      rw [map_add,map_smul,smul_eq_mul,hF.2] at h
      have he : m*(1+(F y/m)*t)=m+t*F y := by field_simp [hm.ne']
      rw [← show |m*(1+(F y/m)*t)| = m*|1+(F y/m)*t| by rw [abs_mul,abs_of_pos hm],he]
      exact h
    have hp : 0 < max |1+b*t| |1+a*t| := by
      by_contra! hh
      have ha : 1+a*t = 0 := abs_eq_zero.mp (le_antisymm ((le_max_right _ _).trans hh) (abs_nonneg _))
      have hb : 1+b*t = 0 := abs_eq_zero.mp (le_antisymm ((le_max_left _ _).trans hh) (abs_nonneg _))
      have hn : (a-b)*t = 0 := by nlinarith only [ha,hb]
      have ht := (mul_eq_zero.mp hn).resolve_left hκ.ne'
      simp [ht] at ha
    change Real.log ‖v+(0:ℝ) • y‖ + _ ≤ _
    rw [zero_smul,add_zero,← Real.log_mul hm.ne' hp.ne']
    exact Real.log_le_log (mul_pos hm hp) (by
      rw [mul_max_of_nonneg _ _ hm.le]; exact max_le (hbound g hg) (hbound f hf))
  have hQmin (t : ℝ) : Q x₀+Real.log (max |1+b*(t-x₀)| |1+a*(t-x₀)|) ≤ Q t := by
    have h₁ := hchart (t-x₀)
    rw [show x₀+(t-x₀)=t by ring] at h₁
    have h₀ : Q x₀ = c+R 0 := by simpa only [add_zero] using hchart 0
    rw [h₀,h₁]
    linarith only [hmin (t-x₀)]
  refine ⟨a-b,hκ,?_,?_,?_⟩
  · refine ⟨a,b,rfl,?_,?_⟩
    · have he : (fun t : ℝ => Q (x₀+t)) = fun t : ℝ => c+R t := funext hchart
      change HasDerivWithinAt (fun t : ℝ => Q (x₀+t)) a (Ioi 0) 0
      rw [he]
      exact hpa.const_add _
    · have he : (fun t : ℝ => Q (x₀+(-t))) = fun t : ℝ => c+R (-t) :=
        funext (fun t => hchart (-t))
      change HasDerivWithinAt (fun t : ℝ => Q (x₀+(-t))) (-b) (Ioi 0) 0
      rw [he]
      exact hmb.const_add _
  · intro k hk
    exact paper_parallelogram_criterion (planar_norm_weight_H1 e c) hQ hκ hQmin k hk
  · intro k hk
    have hLI : LinearIndependent ℝ (![v,y]:Fin 2→E) := by
      apply linearIndependent_fin2.mpr
      refine ⟨by simp [y, e.ne_zero 1],?_⟩
      intro a ha
      have h := congrArg (fun z => e.repr z 0) ha
      simp [v,y,Basis.repr_self] at h
    have hdim : Module.finrank ℝ E = Fintype.card (Fin 2) := Module.finrank_eq_card_basis e
    let e' := basisOfLinearIndependentOfCardEqFinrank hLI hdim.symm
    have he : ⇑e' = (![v,y]:Fin 2→E) := coe_basisOfLinearIndependentOfCardEqFinrank hLI hdim.symm
    have h0 : e' 0 = v := by simp [he]
    have h1 : e' 1 = y := by simp [he]
    have hH : poissonH1 R := by simpa [R,h0,h1] using planar_norm_weight_H1 e' 0
    have hlim := paper_parallelogram_criterion hH hR hκ
      (fun t => by simpa only [sub_zero] using hmin t) k hk
    have heq (d : ℕ) : Weighted.jet R 0 d k = homogeneousDirectional v y d k := by
      simpa only [h0,h1] using (homogeneousDirectional_eq_jet e' d k).symm
    have hm' : 0 < ‖v‖ := hm
    simpa only [heq,R,zero_smul,add_zero,Real.exp_nat_mul,Real.exp_log hm'] using hlim

end FHKL.MarkovV091
