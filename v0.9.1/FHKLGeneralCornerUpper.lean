import FHKLGeneralCornerLimits
import FHKLUniformDini
import FHKLWeightedLimits

open Filter Set Polynomial FHKL FHKL.Completion
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
namespace FHKL.MarkovV091

def unitAdmissible (Q : ℝ → ℝ) (x : ℝ) := Weighted.admissible (fun t => Q t-Q x)

theorem unitAdmissible_unscale {Q : ℝ → ℝ} {x : ℝ} {d : ℕ} {p : ℝ[X]}
    (hp : unitAdmissible Q x d p) :
    Weighted.admissible Q d (C (Real.exp ((d:ℝ)*Q x))*p) := by
  refine ⟨(natDegree_C_mul_le _ _).trans hp.1,?_⟩
  intro t
  rw [Polynomial.eval_mul,Polynomial.eval_C,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (hp.2 t) (Real.exp_pos _).le).trans_eq (by
    rw [← Real.exp_add]; congr 1; ring)

theorem weighted_poisson_unit {Q : ℝ → ℝ} (hQ : poissonH1 Q) {x : ℝ} {d : ℕ} {p : ℝ[X]}
    (hp : unitAdmissible Q x d p) (z : ℂ) (hz : 0 < z.im) :
    ‖(complexify p).eval z‖ ≤ Real.exp ((d:ℝ)*(generalPoisson Q z.re z.im-Q x)) := by
  let A := Real.exp ((d:ℝ)*Q x)
  let q : ℝ[X] := C A*p
  have hq : Weighted.admissible Q d q := unitAdmissible_unscale hp
  have h := paper_general_poisson_majorant hQ (natDegree_map_le.trans hq.1)
    (p := complexify q) (fun t => by rw [complexify_eval_ofReal',Complex.norm_real,Real.norm_eq_abs]; exact hq.2 t)
    z hz
  have he : ‖(complexify q).eval z‖ = A*‖(complexify p).eval z‖ := by
    unfold q complexify
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.eval_mul,Polynomial.eval_C,norm_mul]
    change ‖(A:ℂ)‖ * _ = _
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < A from Real.exp_pos _)]
  rw [he] at h
  have hEq : Real.exp ((d:ℝ)*(generalPoisson Q z.re z.im-Q x)) =
      Real.exp ((d:ℝ)*generalPoisson Q z.re z.im)/A := by
    unfold A
    rw [← Real.exp_sub]
    congr 1
    ring
  rw [hEq]
  exact (le_div_iff₀ (show 0 < A from Real.exp_pos _)).mpr ((mul_comm _ _).le.trans h)

theorem general_corner_envelope {Q : ℝ → ℝ} {x δ a b : ℝ} {ω : ℝ → ℝ}
    (hQ : poissonH1 Q) (hC : CornerH2 Q x δ a b ω) (hκ : 0 < a-b) :
    UniformEnvelope (unitAdmissible Q x) x ((a-b)/Real.pi) := by
  intro R _ τ hτ
  let S := max 1 R
  let σ := (a-b)/Real.pi
  have hS : 1 ≤ S := le_max_left _ _
  have hS' : 0 < S := zero_lt_one.trans_le hS
  have hσ : 0 < σ := div_pos hκ Real.pi_pos
  have hεpos : ∀ᶠ d : ℕ in atTop, 0 < epsScale d :=
    (eventually_ge_atTop 2).mono (fun _ hd => inv_pos.mpr (FHKL.scale_pos hd))
  have hε := tendsto_nhdsWithin_iff.mpr ⟨eps_tendsto,hεpos⟩
  have hErr := hε.eventually (paper_general_corner_little_o hQ hC hS
    (show 0 < τ/4 by positivity))
  let t := fun d : ℕ => (d:ℝ)*epsScale d*Real.log (epsScale d)⁻¹
  have ht₀ : ∀ᶠ d in atTop, t d < 2 := degree_mul_eps_log.eventually (Iio_mem_nhds (by norm_num))
  have ht₁ : ∀ᶠ d in atTop, |t d-1| < τ/(2*(σ*S)) :=
    ((degree_mul_eps_log.sub_const 1).abs).eventually (Iio_mem_nhds (by simpa using
      (show 0 < τ/(2*(σ*S)) by positivity)))
  let A := (|a|+|b|+ω δ)*S
  have hA : 0 ≤ A :=
    mul_nonneg (by linarith [abs_nonneg a,abs_nonneg b,corner_omega_nonneg hC hC.1 le_rfl]) hS'.le
  have ht₂ : ∀ᶠ d : ℕ in atTop, A*((d:ℝ)*epsScale d) < τ := by
    exact (degree_mul_eps.const_mul A).eventually (Iio_mem_nhds (by simpa using hτ))
  have ht₃ : ∀ᶠ d in atTop, epsScale d < δ/S :=
    eps_tendsto.eventually (Iio_mem_nhds (div_pos hC.1 hS'))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hεpos.and (hErr.and (ht₀.and (ht₁.and (ht₂.and ht₃)))))
  refine ⟨N,?_⟩
  intro d hd p hp w hw
  obtain ⟨hep,heR,ht2,htsmall,hReal,hNear⟩ := hN d hd
  have hd0 : 0 ≤ (d:ℝ) := by positivity
  have hwS := hw.trans (le_max_right 1 R)
  have hpos (z : ℂ) (hz : ‖z‖ ≤ S) (hzi : 0 < z.im) :
      ‖scaled x d p z‖ ≤ Real.exp (σ*|z.im|+τ) := by
    let v : ℂ := (x:ℂ)+(epsScale d:ℂ)*z
    have hvi : 0 < v.im := by
      simpa [v,Complex.mul_im] using mul_pos hep hzi
    have h := weighted_poisson_unit hQ hp v hvi
    change ‖scaled x d p z‖ ≤ _ at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hie : generalPoisson Q v.re v.im-Q x =
        σ*(epsScale d*z.im)*Real.log (1/epsScale d)+
          cornerError Q x a b (epsScale d) z := by
      unfold v cornerError σ
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,add_zero]
      ring
    rw [hie,abs_of_pos hzi]
    have hE := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (heR z hz hzi)) hd0
    have hE' : (d:ℝ)*cornerError Q x a b (epsScale d) z ≤ (τ/4)*t d := by
      unfold t
      rw [one_div] at hE
      nlinarith only [hE]
    have hprod : σ*z.im*(t d-1) ≤ τ/2 := by
      have hh : σ*z.im ≤ σ*S :=
        mul_le_mul_of_nonneg_left ((Complex.im_le_norm z).trans hz) hσ.le
      have hp : 0 ≤ σ*z.im := mul_nonneg hσ.le hzi.le
      have ht : σ*z.im*(t d-1) ≤ (σ*S)*|t d-1| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) hp).trans
          (mul_le_mul_of_nonneg_right hh (abs_nonneg _))
      have hn := (lt_div_iff₀ (show 0 < 2*(σ*S) by positivity)).mp htsmall
      nlinarith only [ht,hn]
    rw [one_div]
    dsimp only [t] at ht2 hE' hprod
    nlinarith only [ht2,hE',hprod, mul_lt_mul_of_pos_left ht2 (show 0 < τ/4 by positivity)]
  rcases lt_trichotomy w.im 0 with hn | h0 | hp'
  · have hh := hpos (conj w) (by simpa only [Complex.norm_conj] using hwS) (by simpa using hn)
    have heq : scaled x d p (conj w) = conj (scaled x d p w) := by
      unfold scaled
      rw [← complexify_eval_conj]
      simp
    simpa only [heq,Complex.norm_conj,Complex.conj_im,abs_neg] using hh
  · have hw' : w = (w.re:ℂ) := by apply Complex.ext <;> simp [h0]
    let u := epsScale d*w.re
    have hu : |u| ≤ epsScale d*S := by
      unfold u
      rw [abs_mul,abs_of_pos hep]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm w).trans hwS) hep.le
    have hud : |u| ≤ δ := hu.trans ((lt_div_iff₀ hS').mp hNear).le
    have hEval : scaled x d p w = ((p.eval (x+u):ℝ):ℂ) := by
      unfold scaled
      rw [hw',← Complex.ofReal_mul,← Complex.ofReal_add,complexify_eval_ofReal']
    rw [hEval,Complex.norm_real,Real.norm_eq_abs,h0,abs_zero,mul_zero,zero_add]
    refine (hp.2 (x+u)).trans (Real.exp_le_exp.mpr ?_)
    have hL : cornerLinear a b u ≤ (|a|+|b|)*|u| := by
      unfold cornerLinear
      have h₁ : max u 0 ≤ |u| := max_le (le_abs_self _) (abs_nonneg _)
      have h₂ : max (-u) 0 ≤ |u| := max_le (neg_le_abs _) (abs_nonneg _)
      nlinarith only [mul_le_mul (le_abs_self a) h₁ (le_max_right _ _) (abs_nonneg a),
        mul_le_mul (neg_le_abs b) h₂ (le_max_right _ _) (abs_nonneg b)]
    have hW : |u| * ω |u| ≤ |u| * ω δ := by
      by_cases hu0 : u = 0
      · simp [hu0]
      · exact mul_le_mul_of_nonneg_left (hC.2.2.1 ⟨abs_pos.mpr hu0,hud⟩ ⟨hC.1,le_rfl⟩ hud) (abs_nonneg _)
    have hq : Q (x+u)-Q x ≤ (|a|+|b|+ω δ)*|u| := by
      have hm := (abs_le.mp (hC.2.2.2.2 u hud)).2
      unfold centeredWeight at hm
      nlinarith only [hm,hW,hL]
    have hcoef : 0 ≤ |a|+|b|+ω δ := by
      linarith [abs_nonneg a,abs_nonneg b,corner_omega_nonneg hC hC.1 le_rfl]
    have h := mul_le_mul_of_nonneg_left (hq.trans (mul_le_mul_of_nonneg_left hu hcoef)) hd0
    unfold A at hReal
    nlinarith only [h,hReal]
  · exact hpos w hwS hp'


theorem general_corner_jet_eventual {Q : ℝ → ℝ} {x δ a b : ℝ} {ω : ℝ → ℝ}
    (hQ : poissonH1 Q) (hC : CornerH2 Q x δ a b ω) (hκ : 0 < a-b)
    (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop,
      Weighted.jet Q x d k/(Real.exp ((d:ℝ)*Q x)*(FHKL.scale d)^k) ≤ ((a-b)/Real.pi)^k+η := by
  obtain ⟨N,hN⟩ := FHKL.jetUpper_of_envelope _ _ _ k (div_pos hκ Real.pi_pos).le
    (general_corner_envelope hQ hC hκ) normal_family_proved entire_bernstein_proved
    jet_convergence_proved η hη
  filter_upwards [eventually_ge_atTop (2:ℕ),eventually_ge_atTop N] with d hd hNd
  let A := Real.exp ((d:ℝ)*Q x)
  let L := (FHKL.scale d)^k
  have hAp : 0 < A := Real.exp_pos _
  have hLp : 0 < L := pow_pos (FHKL.scale_pos hd) _
  apply (div_le_iff₀ (mul_pos hAp hLp)).mpr
  apply csSup_le (Weighted.derivativeValues_nonempty Q x d k)
  rintro _ ⟨p,hp,rfl⟩
  let f : ℝ[X] := C A⁻¹*p
  have hf : unitAdmissible Q x d f := by
    refine ⟨(natDegree_C_mul_le _ _).trans hp.1,?_⟩
    intro t
    unfold f
    rw [Polynomial.eval_mul,Polynomial.eval_C,abs_mul,abs_of_pos (inv_pos.mpr hAp)]
    refine (mul_le_mul_of_nonneg_left (hp.2 t) (inv_nonneg.mpr hAp.le)).trans_eq ?_
    unfold A
    rw [← Real.exp_neg,← Real.exp_add]
    congr 1
    ring
  have h := hN d hNd f hf
  change |(polyDeriv k f).eval x|/L ≤ _ at h
  unfold f at h
  rw [polyDeriv_C_mul,Polynomial.eval_mul,Polynomial.eval_C,abs_mul,
    abs_of_pos (inv_pos.mpr hAp)] at h
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hLp).mp h) hAp.le
  rw [← mul_assoc,mul_inv_cancel₀ hAp.ne',one_mul] at hh
  convert hh using 1
  ring

/-- The actual limsup of the normalized real extremal jets, including order zero. -/
theorem paper_general_corner_upper {Q : ℝ → ℝ} {x δ a b : ℝ} {ω : ℝ → ℝ}
    (hQ : poissonH1 Q) (hC : CornerH2 Q x δ a b ω) (hκ : 0 < a-b) (k : ℕ) :
    limsup (fun d : ℕ =>
      Weighted.jet Q x d k/(Real.exp ((d:ℝ)*Q x)*(FHKL.scale d)^k)) atTop ≤ ((a-b)/Real.pi)^k := by
  let D := fun d : ℕ => Weighted.jet Q x d k/(Real.exp ((d:ℝ)*Q x)*(FHKL.scale d)^k)
  have hJ (d : ℕ) : 0 ≤ Weighted.jet Q x d k := by
    apply le_csSup (Weighted.jet_bddAbove Q x d k)
    refine ⟨0,⟨by simp,?_⟩,?_⟩
    · intro t; simpa only [Polynomial.eval_zero,abs_zero] using Real.exp_nonneg ((d:ℝ)*Q t)
    · simp only [polyDeriv_zero_poly,Polynomial.eval_zero,abs_zero]
  have hlo : ∀ᶠ d : ℕ in atTop, 0 ≤ D d := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with d hd
    exact div_nonneg (hJ d) (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (FHKL.scale_pos hd).le _))
  have hcob := isCoboundedUnder_le_of_eventually_le atTop hlo
  change limsup D atTop ≤ _
  by_contra! h
  obtain ⟨u,hu,hlt⟩ := exists_between h
  have hη : 0 < (u-((a-b)/Real.pi)^k)/2 := by linarith
  have h' := limsup_le_of_le hcob (general_corner_jet_eventual hQ hC hκ k hη)
  linarith

end FHKL.MarkovV091
