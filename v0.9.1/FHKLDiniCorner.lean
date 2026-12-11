import FHKLGeneralNormalFamily

open Set Filter Polynomial FHKL FHKL.Completion
open scoped Topology ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
namespace FHKL.MarkovV091

def diniScaled (x : ℝ) (d : ℕ) (p : ℝ[X]) (z : ℂ) : ℂ :=
  (complexify p).eval ((x:ℂ)+(((d:ℝ)⁻¹:ℝ):ℂ)*z)

theorem diniScaled_diff (x : ℝ) (d : ℕ) (p : ℝ[X]) : Differentiable ℂ (diniScaled x d p) := by
  unfold diniScaled
  fun_prop

theorem corner_real_upper {Q : ℝ → ℝ} {x δ a b : ℝ} {ω : ℝ → ℝ}
    (hC : CornerH2 Q x δ a b ω) {u : ℝ} (hud : |u| ≤ δ) :
    Q (x+u)-Q x ≤ (|a|+|b|+ω δ)*|u| := by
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
  have hm := (abs_le.mp (hC.2.2.2.2 u hud)).2
  unfold centeredWeight at hm
  nlinarith only [hm,hW,hL]

theorem dini_corner_envelope {Q : ℝ → ℝ} {x δ a b : ℝ} {ω : ℝ → ℝ}
    (hQ : poissonH1 Q) (hC : CornerH2 Q x δ a b ω) (hD : CornerDini ω δ)
    {R : ℝ} (_hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ d : ℕ in atTop, ∀ p : ℝ[X], unitAdmissible Q x d p →
      ∀ w : ℂ, ‖w‖ ≤ R →
      ‖diniScaled x d p w‖ ≤ Real.exp (((a-b)/Real.pi)*|w.im| *Real.log (d:ℝ)+C) := by
  let S := max 1 R
  have hS : 1 ≤ S := le_max_left _ _
  have hS' : 0 < S := by linarith
  obtain ⟨C,hC₀,hCE⟩ := paper_general_corner_dini hQ hC hD hS
  let B := (|a|+|b|+ω δ)*S
  refine ⟨max C B, hC₀.trans (le_max_left _ _),?_⟩
  have ht : Tendsto (fun d : ℕ => (d:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Iio_mem_nhds (div_pos hC.1 (show 0 < 4*S by positivity))),
    eventually_ge_atTop (2:ℕ)] with d hde hd
  intro p hp w hw
  let e := (d:ℝ)⁻¹
  have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by omega)
  have he : 0 < e := inv_pos.mpr hd0
  have hProd : (d:ℝ)*e = 1 := mul_inv_cancel₀ hd0.ne'
  have hwS := hw.trans (le_max_right 1 R)
  have happly (z : ℂ) (hz : ‖z‖ ≤ S) (hzi : 0 < z.im) :
      ‖diniScaled x d p z‖ ≤ Real.exp (((a-b)/Real.pi)*|z.im| *Real.log (d:ℝ)+max C B) := by
    let v : ℂ := (x:ℂ)+(e:ℂ)*z
    have hvi : 0 < v.im := by
      simpa [v,Complex.mul_im] using mul_pos he hzi
    have h := weighted_poisson_unit hQ hp v hvi
    change ‖diniScaled x d p z‖ ≤ _ at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    have hE := (le_abs_self _).trans (hCE e he hde.le z hz hzi)
    have hV : generalPoisson Q v.re v.im-Q x =
        (a-b)*(e*z.im)/Real.pi*Real.log (1/e)+cornerError Q x a b e z := by
      unfold v cornerError
      simp only [Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.mul_re,Complex.mul_im,zero_mul,sub_zero,add_zero]
      ring
    have hlog : Real.log (1/e) = Real.log (d:ℝ) := by simp [e]
    rw [hV,abs_of_pos hzi,hlog]
    have h1 := mul_le_mul_of_nonneg_left hE hd0.le
    have hS₁ : (d:ℝ)*(C*e) = C := by rw [mul_comm C e,← mul_assoc,hProd,one_mul]
    rw [hS₁] at h1
    have hS₂ : (d:ℝ)*((a-b)*(e*z.im)/Real.pi*Real.log (d:ℝ)) =
        (a-b)/Real.pi*z.im*Real.log (d:ℝ) := by
      linear_combination ((a-b)/Real.pi*z.im*Real.log (d:ℝ))*hProd
    rw [mul_add,hS₂]
    exact add_le_add_left (h1.trans (le_max_left _ _)) _
  rcases lt_trichotomy w.im 0 with hn | h0 | hp'
  · have hh := happly (conj w) (by simpa only [Complex.norm_conj] using hwS) (by simpa using hn)
    have heq : diniScaled x d p (conj w) = conj (diniScaled x d p w) := by
      unfold diniScaled
      rw [← complexify_eval_conj]
      simp
    simpa only [heq,Complex.norm_conj,Complex.conj_im,abs_neg] using hh
  · have hw' : w = (w.re:ℂ) := by apply Complex.ext <;> simp [h0]
    let u := e*w.re
    have hu : |u| ≤ e*S := by
      unfold u
      rw [abs_mul,abs_of_pos he]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm w).trans hwS) he.le
    have hud : |u| ≤ δ := by
      have hh := (lt_div_iff₀ (show 0 < 4*S by positivity)).mp hde
      have hrob : 0 ≤ e*S := by positivity
      change e*(4*S) < δ at hh
      linarith [hu]
    have hEval : diniScaled x d p w = ((p.eval (x+u):ℝ):ℂ) := by
      unfold diniScaled
      rw [hw',← Complex.ofReal_mul,← Complex.ofReal_add,complexify_eval_ofReal']
    rw [hEval,Complex.norm_real,Real.norm_eq_abs,h0,abs_zero,mul_zero,zero_mul,zero_add]
    refine (hp.2 (x+u)).trans (Real.exp_le_exp.mpr ?_)
    have hcoef : 0 ≤ |a|+|b|+ω δ := by
      linarith [abs_nonneg a,abs_nonneg b,corner_omega_nonneg hC hC.1 le_rfl]
    have h := mul_le_mul_of_nonneg_left ((corner_real_upper hC hud).trans
      (mul_le_mul_of_nonneg_left hu hcoef)) hd0.le
    have hb : (d:ℝ)*((|a|+|b|+ω δ)*(e*S)) = B := by
      unfold B
      linear_combination ((|a|+|b|+ω δ)*S)*hProd
    rw [hb] at h
    exact h.trans (le_max_right _ _)
  · exact happly w hwS hp'


theorem diniScaled_deriv_norm (x : ℝ) {d : ℕ} (_hd : 0 < d) (p : ℝ[X]) (k : ℕ) :
    ‖iteratedDeriv k (diniScaled x d p) 0‖ = |(polyDeriv k p).eval x|/(d:ℝ)^k := by
  let c : ℂ := (((d:ℝ)⁻¹:ℝ):ℂ)
  let f := fun z : ℂ => (complexify p).eval (z+(x:ℂ))
  have hf : ContDiff ℂ k f := by
    unfold f
    exact ((AnalyticOnNhd.eval_polynomial (complexify p)).contDiff).comp (by fun_prop)
  have he : diniScaled x d p = fun z => f (c*z) := by
    funext z
    unfold diniScaled f c
    rw [add_comm]
  rw [he,iteratedDeriv_comp_const_mul hf]
  simp only [mul_zero,norm_mul,norm_pow]
  rw [iteratedDeriv_comp_add_const k (fun z : ℂ => (complexify p).eval z) (x:ℂ),
    Weighted.iteratedDeriv_eval_complex]
  have h : ((Polynomial.derivative^[k]) (complexify p)).eval (x:ℂ) =
      (((polyDeriv k p).eval x : ℝ) : ℂ) := by
    unfold complexify
    rw [Polynomial.iterate_derivative_map,← NormMarkov.polyDeriv_eq_iterate]
    exact complexify_eval_ofReal' (polyDeriv k p) x
  simp only [zero_add]
  change ‖c‖^k*‖((Polynomial.derivative^[k]) (complexify p)).eval (x:ℂ)‖ = _
  rw [h,Complex.norm_real,Real.norm_eq_abs]

  rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),inv_pow,div_eq_mul_inv,mul_comm]
  rw [Complex.norm_real,Real.norm_eq_abs]

theorem dini_corner_deriv_bounded {Q : ℝ → ℝ} {x δ a b : ℝ} {ω : ℝ → ℝ}
    (hQ : poissonH1 Q) (hC : CornerH2 Q x δ a b ω) (hD : CornerDini ω δ)
    (hs : a-b ≤ 0) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ d : ℕ in atTop, ∀ p : ℝ[X], unitAdmissible Q x d p →
      ‖iteratedDeriv k (diniScaled x d p) 0‖ ≤ M := by
  obtain ⟨C,_,hCe⟩ := dini_corner_envelope hQ hC hD (R:=1) zero_lt_one
  refine ⟨(k.factorial:ℝ)*Real.exp C,by positivity,?_⟩
  filter_upwards [hCe,eventually_ge_atTop (2:ℕ)] with d he hd
  intro p hp
  have hlog : 0 ≤ Real.log (d:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d by omega))
  have hcircle (z : ℂ) (hz : z ∈ Metric.sphere (0:ℂ) 1) : ‖diniScaled x d p z‖ ≤ Real.exp C := by
    have hh : ‖z‖ = 1 := by simpa [Metric.mem_sphere,dist_eq_norm] using hz
    refine (he p hp z hh.le).trans (Real.exp_le_exp.mpr ?_)
    have hg := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hs Real.pi_pos.le) (abs_nonneg z.im)) hlog
    exact (add_le_add_right hg _).trans_eq (zero_add _)
  simpa only [one_pow,div_one] using FHKL.MarkovV09.norm_iteratedDeriv_le_circle
    one_pos (diniScaled_diff x d p) hcircle k

theorem dini_corner_deriv_vanishes {Q : ℝ → ℝ} {x δ a b : ℝ} {ω : ℝ → ℝ}
    (hQ : poissonH1 Q) (hC : CornerH2 Q x δ a b ω) (hD : CornerDini ω δ)
    (hs : a-b < 0) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ d : ℕ in atTop, ∀ p : ℝ[X], unitAdmissible Q x d p →
      ‖iteratedDeriv k (diniScaled x d p) 0‖ ≤ η := by
  by_contra hbad
  have hSeq : ∀ n : ℕ, ∃ d ≥ n, ∃ p : ℝ[X], unitAdmissible Q x d p ∧
      η < ‖iteratedDeriv k (diniScaled x d p) 0‖ := by
    intro n
    by_contra! h
    exact hbad (eventually_atTop.mpr ⟨n,fun d hd p hp => (h d hd p hp)⟩)
  choose d hd p hg using hSeq
  let f (n : ℕ) := diniScaled x (d n) (p n)
  have hf (n : ℕ) : Differentiable ℂ (f n) := diniScaled_diff _ _ _
  have hdT : Tendsto d atTop atTop := tendsto_atTop_mono hd tendsto_id
  have hEnv (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ w : ℂ, ‖w‖ ≤ R → ‖f n w‖ ≤ Real.exp (((a-b)/Real.pi)*|w.im| *Real.log (d n:ℝ)+C) := by
    obtain ⟨C,hCp,he⟩ := dini_corner_envelope hQ hC hD hR
    exact ⟨C,hCp,(hdT.eventually he).mono (fun n hn w hw => hn _ (hg n).1 w hw)⟩
  have hBound (R : ℝ) (hR : 0 < R) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ w : ℂ, ‖w‖ ≤ R → ‖f n w‖ ≤ C := by
    obtain ⟨C,_,hC'⟩ := hEnv R hR
    refine ⟨Real.exp C,Real.exp_nonneg _,?_⟩
    filter_upwards [hC',hdT.eventually (eventually_ge_atTop (2:ℕ))] with n hn hdn
    intro w hw
    apply (hn w hw).trans (Real.exp_le_exp.mpr _)
    have hlog : 0 ≤ Real.log (d n:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ d n by omega))
    have hg := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hs.le Real.pi_pos.le) (abs_nonneg w.im)) hlog
    exact (add_le_add_right hg _).trans_eq (zero_add _)
  obtain ⟨φ,F,hφ,hF,hL⟩ := normal_family_disk_eventually_bounded f hf hBound
  have hzero (w : ℂ) (hw : 0 < w.im) : F w = 0 := by
    obtain ⟨C,_,he⟩ := hEnv (‖w‖+1) (by positivity)
    have ht : Tendsto (fun n : ℕ => Real.log (d n:ℝ)) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp hdT
    have hs' : ((a-b)/Real.pi)*|w.im| < 0 :=
      mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hs Real.pi_pos) (abs_pos.mpr hw.ne')
    have ht' := Real.tendsto_exp_atBot.comp
      (tendsto_atBot_add_const_right _ C (ht.const_mul_atTop_of_neg hs'))
    have hFn : Tendsto (fun n => ‖f n w‖) atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
        (he.mono (fun n hn => hn w (by linarith))) ht'
    have hF' := ((hL.tendsto_at (mem_univ w)).norm)
    have hz := tendsto_nhds_unique hF' (hFn.comp hφ.tendsto_atTop)
    exact norm_eq_zero.mp hz
  have hId : F = 0 := by
    have hI : 0 < (Complex.I).im := by norm_num
    have he : ∀ᶠ z : ℂ in 𝓝 Complex.I, 0 < z.im :=
      (Complex.continuous_im.continuousAt (x:=Complex.I)).eventually (Ioi_mem_nhds hI)
    exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hF.analyticAt z)
      (fun _ _ => analyticAt_const) (he.mono (fun z hz => hzero z hz))
  have hDer := (Weighted.locally_uniform_iteratedDeriv hL (fun n => (hf (φ n)).contDiff) k).tendsto_at
    (mem_univ (0:ℂ))
  have he : ∀ᶠ n in atTop, ‖iteratedDeriv k (f (φ n)) 0‖ < η := by
    have h := hDer.norm
    have hzeroDer (j : ℕ) : iteratedDeriv j (0 : ℂ → ℂ) = 0 := by
      induction j with
      | zero => rw [iteratedDeriv_zero]
      | succ j ih => rw [iteratedDeriv_succ, ih]; ext z; simp
    rw [hId,hzeroDer] at h
    simp only [Pi.zero_apply,norm_zero] at h
    exact h.eventually (Iio_mem_nhds hη)
  obtain ⟨n,hn⟩ := he.exists
  exact (hg (φ n)).2.not_gt hn


theorem dini_corner_jet_transfer {Q : ℝ → ℝ} (x : ℝ) {d k : ℕ} (hd : 0 < d)
    {M : ℝ} (hM : ∀ p : ℝ[X], unitAdmissible Q x d p →
      ‖iteratedDeriv k (diniScaled x d p) 0‖ ≤ M) :
    Weighted.jet Q x d k/(Real.exp ((d:ℝ)*Q x)*(d:ℝ)^k) ≤ M := by
  let A := Real.exp ((d:ℝ)*Q x)
  let L := (d:ℝ)^k
  have hAp : 0 < A := Real.exp_pos _
  have hLp : 0 < L := pow_pos (by exact_mod_cast hd) _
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
  have h := hM f hf
  rw [diniScaled_deriv_norm x hd] at h
  change |(polyDeriv k f).eval x|/L ≤ _ at h
  unfold f at h
  rw [polyDeriv_C_mul,Polynomial.eval_mul,Polynomial.eval_C,abs_mul,
    abs_of_pos (inv_pos.mpr hAp)] at h
  have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hLp).mp h) hAp.le
  rw [← mul_assoc,mul_inv_cancel₀ hAp.ne',one_mul] at hh
  convert hh using 1
  ring

/-- The precise bounded and vanishing alternatives at the Dini scale. -/
theorem paper_dini_smooth_and_concave {Q : ℝ → ℝ} {x δ a b : ℝ} {ω : ℝ → ℝ}
    (hQ : poissonH1 Q) (hC : CornerH2 Q x δ a b ω) (hD : CornerDini ω δ) (k : ℕ) :
    (a-b = 0 → ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ d : ℕ in atTop,
      Weighted.jet Q x d k ≤ M*(Real.exp ((d:ℝ)*Q x)*(d:ℝ)^k)) ∧
    (a-b < 0 → Tendsto (fun d : ℕ =>
      Weighted.jet Q x d k/(Real.exp ((d:ℝ)*Q x)*(d:ℝ)^k)) atTop (𝓝 0)) := by
  constructor
  · intro he
    obtain ⟨M,hM,h⟩ := dini_corner_deriv_bounded hQ hC hD he.le k
    refine ⟨M,hM,?_⟩
    filter_upwards [h,eventually_gt_atTop (0:ℕ)] with d h hd
    exact (div_le_iff₀ (mul_pos (Real.exp_pos _) (pow_pos (by exact_mod_cast hd) _))).mp
      (dini_corner_jet_transfer x hd h)
  · intro hn
    have hJ (d : ℕ) : 0 ≤ Weighted.jet Q x d k := by
      apply le_csSup (Weighted.jet_bddAbove Q x d k)
      refine ⟨0,⟨by simp,?_⟩,?_⟩
      · intro t; simpa only [Polynomial.eval_zero,abs_zero] using Real.exp_nonneg ((d:ℝ)*Q t)
      · simp only [polyDeriv_zero_poly,Polynomial.eval_zero,abs_zero]
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro v hv
      exact Eventually.of_forall (fun d => hv.trans_le (div_nonneg (hJ d) (by positivity)))
    · intro v hv
      filter_upwards [dini_corner_deriv_vanishes hQ hC hD hn k (show 0 < v/2 by positivity),
        eventually_gt_atTop (0:ℕ)] with d h hd
      exact (dini_corner_jet_transfer x hd h).trans_lt (by linarith)

end FHKL.MarkovV091
