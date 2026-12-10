import FHKLNormLower
import FHKLNormPoisson
import FHKLCompletion

/-! The sharp upper bound and the unconditional norm-space endpoint. -/

open Polynomial Filter Set
open scoped Topology
noncomputable section
namespace FHKL.NormMarkov
open Completion NormGeometry

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem slice_log_majorant {d : ℕ} {A : Form X d} (hA : admissible A)
    {x y : X} {f g : X →L[ℝ] ℝ} {δ : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : Norms f (x+δ • y)) (hg : Norms g (x-δ • y))
    (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ t, (slicePoly A x y).eval t ≠ 0 →
      Real.log |(slicePoly A x y).eval t| ≤ (d:ℝ)*affineWeight δ (f y) (g y) t := by
  intro t ht
  have hf1 : |f y| ≤ 1 := by simpa [hy] using abs_apply_le f hf.1 y
  have hg1 : |g y| ≤ 1 := by simpa [hy] using abs_apply_le g hg.1 y
  have hb := diagonal_slice_majorant hA hx hy hf hg hδ (t := t)
  rw [← slicePoly_eval] at hb
  have hlog := Real.log_le_log (abs_pos.mpr ht) hb
  rw [affineWeight]
  split_ifs with hs hts
  · rw [if_pos hs, if_pos hts, Real.log_pow] at hlog
    have hz : |t*f y| ≤ δ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hf1 (abs_nonneg t)).trans (by simpa using hs)
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1+t*f y by linarith [(abs_le.1 hz).1])
    apply hlog.trans
    gcongr
    linarith
  · rw [if_pos hs, if_neg hts, Real.log_pow] at hlog
    have hz : |t*g y| ≤ δ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hg1 (abs_nonneg t)).trans (by simpa using hs)
    have hl := Real.log_le_sub_one_of_pos (show 0 < 1+t*g y by linarith [(abs_le.1 hz).1])
    apply hlog.trans
    gcongr
    linarith
  · simpa only [if_neg hs, Real.log_pow] using hlog

def unitSliceClass (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (d : ℕ) (p : ℝ[X]) : Prop :=
  ∃ (A : Form X d) (x y : X), admissible A ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ p = slicePoly A x y

theorem unit_slice_envelope (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    UniformEnvelope (unitSliceClass X) 0 (2*initialSlope X/Real.pi) := by
  intro R hR ε hε
  let γ := 2*initialSlope X
  let η := ε*Real.pi/(4*R)
  have hη : 0 < η := by dsimp [η]; positivity
  have hγη := Metric.tendsto_nhdsWithin_nhds.1
    (width_tendsto_twice_initialSlope X) η hη
  obtain ⟨r, hr, hclose⟩ := hγη
  let δ := min (r/2) (1/2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hgap : width X δ ≤ γ+η := by
    have h := @hclose δ hδ (by simpa [Real.dist_eq,abs_of_pos hδ] using hδr)
    rw [Real.dist_eq] at h
    dsimp [γ]
    linarith [(abs_lt.1 h).2]
  obtain ⟨C,τ,hC,hτ,henv⟩ := affine_polynomial_envelope hδ hδ1.le hR
  have hlim : Tendsto (fun d : ℕ => C*((d:ℝ)*epsScale d) +
      (2*R/Real.pi)*|((d:ℝ)*epsScale d*Real.log (epsScale d)⁻¹)-1|)
      atTop (𝓝 0) := by
    have h := ((degree_mul_eps_log.sub_const 1).abs.const_mul (2*R/Real.pi))
    simpa using (degree_mul_eps.const_mul C).add h
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((eventually_ge_atTop (2:ℕ)).and (((tendsto_order.1 eps_tendsto).2 τ hτ).and
      ((tendsto_order.1 hlim).2 (ε/2) (by positivity))))
  refine ⟨N,fun d hd p hp w hw => ?_⟩
  obtain ⟨hd2,he,herr⟩ := hN d hd
  obtain ⟨A,x,y,hA,hx,hy,rfl⟩ := hp
  obtain ⟨f,hf⟩ := norms_exists (x+δ • y)
  obtain ⟨g,hg⟩ := norms_exists (x-δ • y)
  have hf1 : |f y| ≤ 1 := by simpa [hy] using abs_apply_le f hf.1 y
  have hg1 : |g y| ≤ 1 := by simpa [hy] using abs_apply_le g hg.1 y
  have her := henv _ (inv_pos.mpr (FHKL.scale_pos hd2)) he.le d (slicePoly A x y)
    (f y) (g y) (slicePoly_degree A x y) hf1 hg1
    (slice_log_majorant hA hx hy hf hg hδ hδ1) w hw
  have hfg : f y-g y ≤ γ+η := (realized_le_width hx hy hf hg).trans hgap
  have hfg_abs : |f y-g y| ≤ 2 := by
    simpa using (abs_sub_le (f y) 0 (g y)).trans (by simp; linarith)
  have hi := (Complex.abs_im_le_norm w).trans hw
  let t := (d:ℝ)*epsScale d*Real.log (epsScale d)⁻¹
  have hnorm : abs ((f y-g y)/Real.pi*abs w.im) ≤ 2*R/Real.pi := by
    rw [abs_mul, abs_abs, abs_div, abs_of_pos Real.pi_pos]
    rw [div_mul_eq_mul_div]
    gcongr
  have h1 : (f y-g y)/Real.pi * |w.im| * (t-1) ≤ (2*R/Real.pi) * |t-1| := by
    calc
      _ ≤ abs ((f y-g y)/Real.pi * |w.im| * (t-1)) := le_abs_self _
      _ = abs ((f y-g y)/Real.pi * |w.im|) * |t-1| := abs_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hnorm (abs_nonneg _)
  have h2 : (f y-g y)/Real.pi * |w.im| ≤ γ/Real.pi * |w.im| + ε/4 := by
    have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hfg Real.pi_pos.le) (abs_nonneg w.im)
    have h'' := mul_le_mul_of_nonneg_left hi (show 0 ≤ η/Real.pi by positivity)
    have heq : η/Real.pi*R = ε/4 := by dsimp [η]; field_simp [Real.pi_ne_zero,hR.ne']
    linarith only [hh,h'',heq, show (γ+η)/Real.pi * |w.im| =
      γ/Real.pi * |w.im|+η/Real.pi * |w.im| by ring]
  change ‖(complexify (slicePoly A x y)).eval ((0:ℂ)+(epsScale d:ℂ)*w)‖ ≤ _
  rw [zero_add]
  refine her.trans (Real.exp_le_exp.mpr ?_)
  calc
    _ = (f y-g y)/Real.pi * |w.im| + (C*((d:ℝ)*epsScale d)+(f y-g y)/Real.pi * |w.im| * (t-1)) := by
      dsimp only [t, epsScale]; ring
    _ ≤ (γ/Real.pi * |w.im| + ε/4) + (C*((d:ℝ)*epsScale d)+(2*R/Real.pi) * |t-1|) :=
      add_le_add h2 (add_le_add_left h1 _)
    _ ≤ _ := by
      change C*((d:ℝ)*epsScale d)+(2*R/Real.pi) * |t-1| < ε/2 at herr
      change _ ≤ γ / Real.pi * |w.im| + ε
      exact (add_le_add_left herr.le _).trans (by linarith only [hε])

theorem diagonal_smul {d : ℕ} (A : Form X d) (x : X) (r : ℝ) :
    diagonal A (r • x) = r^d * diagonal A x := by
  simpa only [diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    using A.map_smul_univ (fun _ : Fin d => r) (fun _ => x)

theorem directional_smul_both {d : ℕ} (k : ℕ) (A : Form X d) (x y : X) {r : ℝ} (hr : r ≠ 0)
    (s : ℝ) :
    directional k A (r • x) (s • y) = r^d*(s/r)^k*directional k A x y := by
  unfold directional
  have hf : ContDiff ℝ k (fun t : ℝ => diagonal A (x+t • y)) := by
    simp_rw [← slicePoly_eval A x y]
    exact (AnalyticOnNhd.eval_polynomial (slicePoly A x y)).contDiff
  have hh : (fun t : ℝ => diagonal A (r • x+t • s • y)) =
      fun t => r^d * (fun u => diagonal A (x+u • y)) ((s/r)*t) := by
    funext t
    rw [← diagonal_smul]
    congr 1
    rw [smul_add, smul_smul, smul_smul]
    congr 2
    field_simp [hr]
  have hfc : ContDiff ℝ k (fun t : ℝ => diagonal A (x+((s/r)*t) • y)) :=
    hf.comp (by fun_prop : ContDiff ℝ k (fun t : ℝ => s/r*t))
  rw [hh, iteratedDeriv_const_mul hfc.contDiffAt, iteratedDeriv_comp_const_mul hf]
  simp [mul_assoc]

theorem polyDeriv_eq_iterate (k : ℕ) (p : ℝ[X]) :
    polyDeriv k p = (Polynomial.derivative^[k]) p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [polyDeriv_succ, ih, Function.iterate_succ_apply']

theorem directional_zero_center {d k : ℕ} (hkd : k < d) (A : Form X d) (y : X) :
    directional k A 0 y = 0 := by
  have hh : slicePoly A 0 y = C (diagonal A y) * Polynomial.X^d := by
    apply Polynomial.funext
    intro t
    rw [slicePoly_eval, zero_add, diagonal_smul, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  rw [directional_eq_eval, hh, polyDeriv_C_mul, polyDeriv_eq_iterate,
    Polynomial.iterate_derivative_X_pow_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, zero_pow (by omega : d-k ≠ 0), mul_zero, mul_zero]

theorem directional_zero_direction {d k : ℕ} (hk : 0 < k) (A : Form X d) (x : X) :
    directional k A x 0 = 0 := by
  unfold directional
  simp only [smul_zero, add_zero]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [iteratedDeriv_succ']
  have h0 : deriv (fun _ : ℝ => diagonal A x) = fun _ => 0 := by ext t; simp
  rw [h0]
  have haux (j : ℕ) : iteratedDeriv j (fun _ : ℝ => (0:ℝ)) = fun _ => 0 := by
    induction j with
    | zero => rfl
    | succ j hj => rw [iteratedDeriv_succ, hj]; ext t; simp
  rw [haux]

theorem normed_directional_comparison {d k : ℕ} (hkd : k ≤ d)
    (A : Form X d) {x y : X} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hx0 : x ≠ 0) (hy0 : y ≠ 0) :
    ∃ u v : X, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ |directional k A x y| ≤ |directional k A u v| := by
  let r := ‖x‖
  let s := ‖y‖
  have hr : 0 < r := norm_pos_iff.mpr hx0
  have hs : 0 < s := norm_pos_iff.mpr hy0
  let u := r⁻¹ • x
  let v := s⁻¹ • y
  have hu : ‖u‖ = 1 := by
    change ‖r⁻¹ • x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have hv : ‖v‖ = 1 := by
    change ‖s⁻¹ • y‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs)]
    exact inv_mul_cancel₀ hs.ne'
  have hxu : r • u = x := by simp [u, smul_smul, hr.ne']
  have hyv : s • v = y := by simp [v, smul_smul, hs.ne']
  have h := directional_smul_both k A u v hr.ne' s
  rw [hxu,hyv] at h
  refine ⟨u,v,hu,hv,?_⟩
  rw [h]
  have hh : r^d*(s/r)^k = r^(d-k)*s^k := by
    have hp : r^d = r^(d-k)*r^k := by rw [← pow_add, Nat.sub_add_cancel hkd]
    rw [div_pow, hp]
    field_simp [hr.ne']
  rw [hh, abs_mul, abs_of_nonneg (show 0 ≤ r^(d-k)*s^k by positivity)]
  have hprod : r^(d-k)*s^k ≤ 1 := mul_le_one₀
    (pow_le_one₀ hr.le hx) (by positivity) (pow_le_one₀ hs.le hy)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hprod (abs_nonneg (directional k A u v))

theorem uniformJetUpper_proved (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : ℕ) (hk : 0 < k) : UniformJetUpper X k := by
  intro ε hε
  obtain ⟨N,hN⟩ := jetUpper_of_envelope _ _ _ k (by have := initialSlope_nonneg X; positivity)
    (unit_slice_envelope X) normal_family_proved entire_bernstein_proved jet_convergence_proved ε hε
  refine ⟨max N (k+1),?_⟩
  intro d hd v hv
  have hkd : k < d := (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans hd)
  have hnonneg : 0 ≤ target X k + ε := by linarith [target_nonneg X k]
  rcases Set.mem_insert_iff.mp hv with rfl | hv
  · simpa
  obtain ⟨A,x,y,hA,hx,hy,rfl⟩ := hv
  by_cases hx0 : x = 0
  · rw [hx0,directional_zero_center hkd,abs_zero,zero_div]
    exact hnonneg
  by_cases hy0 : y = 0
  · rw [hy0,directional_zero_direction hk,abs_zero,zero_div]
    exact hnonneg
  obtain ⟨u,w,hu,hw,hm⟩ := normed_directional_comparison hkd.le A hx hy hx0 hy0
  have hqu := hN d ((le_max_left _ _).trans hd) _ ⟨A,u,w,hA,hu,hw,rfl⟩
  have hs : 0 ≤ (scale d)^k := pow_nonneg (scale_pos (by omega)).le _
  refine (div_le_div_of_nonneg_right hm hs).trans ?_
  rwa [directional_eq_eval]

/-- The v0.7 main asymptotic: fixed positive derivative order, any real
normed space. No compactness or attainment hypothesis on the space is needed. -/
theorem markov_asymptotic (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : ℕ) (hk : 0 < k) :
    Tendsto (fun d : ℕ => markovConstant X d k / (scale d)^k) atTop
      (𝓝 ((2*initialSlope X/Real.pi)^k)) :=
  markov_asymptotic_of_jet_bounds X k (uniformJetUpper_proved X k hk)
    (witnessJetLower_proved X k hk)

end FHKL.NormMarkov
