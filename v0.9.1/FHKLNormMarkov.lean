import FHKLNormGeometry
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic

/-! The homogeneous Markov problem and the geometric transfer lemmas.
The analytical inputs to the final squeeze are explicit hypotheses, not axioms. -/

open Set Filter
open scoped Topology

noncomputable section
namespace FHKL.NormMarkov

open NormGeometry

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A homogeneous polynomial is the diagonal of a continuous multilinear map. -/
abbrev Form (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (d : ℕ) :=
  ContinuousMultilinearMap ℝ (fun _ : Fin d => X) ℝ

def diagonal {d : ℕ} (A : Form X d) (x : X) : ℝ :=
  A (fun _ => x)

def admissible {d : ℕ} (A : Form X d) : Prop :=
  ∀ x : X, |diagonal A x| ≤ ‖x‖ ^ d

/-- The ordinary k-th directional derivative, without division by k!. -/
def directional {d : ℕ} (k : ℕ) (A : Form X d) (x y : X) : ℝ :=
  iteratedDeriv k (fun t : ℝ => diagonal A (x+t • y)) 0

/-- The growth constraint is precisely the usual closed unit ball constraint. -/
theorem admissible_iff_unitBall {d : ℕ} (A : Form X d) :
    admissible A ↔ ∀ x : X, ‖x‖ ≤ 1 → |diagonal A x| ≤ 1 := by
  constructor
  · intro h x hx
    exact (h x).trans (pow_le_one₀ (norm_nonneg _) hx)
  · intro h x
    by_cases hz : x = 0
    · subst x
      by_cases hd : d = 0
      · subst d
        simpa using h (0 : X) (by simp)
      · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
        have hzero : diagonal A (0 : X) = 0 := by
          unfold diagonal
          exact A.map_coord_zero (0 : Fin (n+1)) rfl
        simp [hzero]
    · have hp : 0 < ‖x‖ := norm_pos_iff.mpr hz
      let y : X := ‖x‖⁻¹ • x
      have hy : ‖y‖ = 1 := by
        change ‖‖x‖⁻¹ • x‖ = 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le),
          inv_mul_cancel₀ hp.ne']
      have hxy : x = ‖x‖ • y := by
        unfold y
        rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
      have hm : diagonal A x = ‖x‖ ^ d * diagonal A y := by
        conv_lhs => rw [hxy]
        simpa [diagonal, Finset.prod_const, smul_eq_mul] using
          A.map_smul_univ (fun _ : Fin d => ‖x‖) (fun _ => y)
      rw [hm, abs_mul, abs_of_nonneg (by positivity)]
      simpa using mul_le_mul_of_nonneg_left (h y hy.le) (by positivity : 0 ≤ ‖x‖ ^ d)

/-- The polynomial majorant on unit-vector slices, before complex analysis. -/
theorem diagonal_slice_majorant {d : ℕ} {A : Form X d} (hA : admissible A)
    {x y : X} {f g : X →L[ℝ] ℝ} {δ t : ℝ}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hf : Norms f (x+δ • y)) (hg : Norms g (x-δ • y)) (hδ : 0 < δ) :
    |diagonal A (x+t • y)| ≤
      (if |t| ≤ δ then (if 0 ≤ t then 1+t*f y else 1+t*g y) else 1+|t|)^d := by
  apply (hA _).trans
  apply pow_le_pow_left₀ (norm_nonneg _)
  split_ifs with ht hsign
  · simpa only [if_pos hsign] using norm_slice_le_piecewise hx hf hg hδ ht
  · simpa only [if_neg hsign] using norm_slice_le_piecewise hx hf hg hδ ht
  · simpa only [norm_smul, Real.norm_eq_abs, hx, hy, mul_one] using norm_add_le x (t • y)

/-- Pullback of a homogeneous polynomial through a contraction. -/
def pullback {d : ℕ} (T : X →L[ℝ] Y) (A : Form Y d) : Form X d :=
  A.compContinuousLinearMap (fun _ => T)

theorem pullback_admissible {d : ℕ} (T : X →L[ℝ] Y) (hT : ∀ x, ‖T x‖ ≤ ‖x‖)
    {A : Form Y d} (hA : admissible A) : admissible (pullback T A) := by
  intro x
  change |diagonal A (T x)| ≤ ‖x‖^d
  exact (hA _).trans (pow_le_pow_left₀ (norm_nonneg _) (hT x) _)

/-- A contraction into the max-norm plane, realizing prescribed affine slopes. -/
theorem nearby_plane_lift {x y : X} {δ : ℝ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hδ : 0 ≤ δ) (hδ' : δ < 1/2) {f g : X →L[ℝ] ℝ}
    (hf : Norms f (x+δ • y)) (hg : Norms g (x-δ • y)) :
    ∃ (T : X →L[ℝ] ℝ × ℝ) (a b : ℝ),
      (∀ z, ‖T z‖ ≤ ‖z‖) ∧
      (∀ t : ℝ, T (x+t • y) = ((1-2*δ)*(1+a*t), (1-2*δ)*(1+b*t))) ∧
      |(a-b)-(f y-g y)| ≤ 4*δ/(1-2*δ) := by
  obtain ⟨f',g',hf',hg',_,_,a,b,ha,hb,he⟩ := nearby_normalized_pair hx hy hδ hδ' hf hg
  refine ⟨f'.prod g',a,b,?_,?_,he⟩
  · intro z
    rw [ContinuousLinearMap.prod_apply, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (abs_apply_le f' hf' z) (abs_apply_le g' hg' z)
  · intro t
    rw [ContinuousLinearMap.prod_apply, ha, hb]

/-- Actual derivative values in the closed unit balls. Zero is adjoined explicitly. -/
def derivativeValues (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (d k : ℕ) : Set ℝ :=
  insert 0 {v | ∃ (A : Form X d) (x y : X),
    admissible A ∧ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧ v = |directional k A x y|}

def markovConstant (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (d k : ℕ) : ℝ :=
  sSup (derivativeValues X d k)

def scale (d : ℕ) : ℝ := (d:ℝ)*Real.log (d:ℝ)

theorem scale_pos {d : ℕ} (hd : 2 ≤ d) : 0 < scale d := by
  have h : (1:ℝ) < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  exact mul_pos (by linarith) (Real.log_pos h)

/-- The constant claimed in v0.7. -/
def target (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) : ℝ :=
  (2 * initialSlope X / Real.pi)^k

theorem target_nonneg (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) :
    0 ≤ target X k := by
  unfold target
  exact pow_nonneg (div_nonneg (mul_nonneg (by norm_num) (initialSlope_nonneg X)) Real.pi_pos.le) k

/-- For positive derivative order the proposed coefficient vanishes exactly with the slope. -/
theorem target_eq_zero_iff (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    {k : ℕ} (hk : 0 < k) : target X k = 0 ↔ initialSlope X = 0 := by
  unfold target
  constructor
  · intro h
    by_contra! hn
    have hp : 0 < initialSlope X := lt_of_le_of_ne (initialSlope_nonneg X) (Ne.symm hn)
    have hpos : 0 < (2 * initialSlope X / Real.pi)^k :=
      pow_pos (div_pos (mul_pos (by norm_num) hp) Real.pi_pos) _
    linarith
  · intro h
    simp [h, hk.ne']

/-- Uniform complex-analytic upper estimate. -/
def UniformJetUpper (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ d ≥ N, ∀ v ∈ derivativeValues X d k,
    v / (scale d)^k ≤ target X k + ε

/-- Jet limits of the moving polynomial witnesses. -/
def WitnessJetLower (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ d ≥ N, ∃ v ∈ derivativeValues X d k,
    target X k - ε ≤ v / (scale d)^k

/-- Generic squeeze; the unconditional v0.7 endpoint is in FHKLNormUpper. -/
theorem markov_asymptotic_of_jet_bounds (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (k : ℕ) (hu : UniformJetUpper X k) (hl : WitnessJetLower X k) :
    Tendsto (fun d : ℕ => markovConstant X d k / (scale d)^k) atTop (𝓝 (target X k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Nu,hu⟩ := hu (ε/2) (by positivity)
  obtain ⟨Nl,hl⟩ := hl (ε/2) (by positivity)
  refine ⟨max 2 (max Nu Nl), ?_⟩
  intro d hd
  have hd2 : 2 ≤ d := (le_max_left _ _).trans hd
  have hu' : Nu ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hl' : Nl ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hs : 0 < (scale d)^k := pow_pos (scale_pos hd2) _
  have hb : ∀ v ∈ derivativeValues X d k, v ≤ (target X k+ε/2)*(scale d)^k :=
    fun v hv => (div_le_iff₀ hs).1 (hu d hu' v hv)
  have hB : BddAbove (derivativeValues X d k) := ⟨_, hb⟩
  have hsup : markovConstant X d k ≤ (target X k+ε/2)*(scale d)^k :=
    csSup_le (Set.insert_nonempty _ _) hb
  have hsup' := (div_le_iff₀ hs).2 hsup
  obtain ⟨v,hv,hvl⟩ := hl d hl'
  have hv' : v ≤ markovConstant X d k := le_csSup hB hv
  have hlow := hvl.trans (div_le_div_of_nonneg_right hv' hs.le)
  rw [Real.dist_eq]
  exact abs_lt.2 ⟨by linarith, by linarith⟩


/-- Near-maximizers can be chosen without norm attainment of the width supremum. -/
theorem exists_large_slope_gap {δ c : ℝ} (hc : 0 ≤ c) (hlt : c < width X δ) :
    ∃ (x y : X) (f g : X →L[ℝ] ℝ), ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      Norms f (x+δ • y) ∧ Norms g (x-δ • y) ∧ c < f y-g y := by
  let S : Set ℝ := insert 0 {u | ∃ (x y : X) (f g : X →L[ℝ] ℝ),
    ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ Norms f (x+δ • y) ∧ Norms g (x-δ • y) ∧ u = f y-g y}
  have hB : BddAbove S := by
    use 2
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | hz
    · norm_num
    · obtain ⟨x,y,f,g,_,hy,hf,hg,rfl⟩ := hz
      have h₁ := (abs_le.mp (abs_apply_le f hf.1 y)).2
      have h₂ := (abs_le.mp (abs_apply_le g hg.1 y)).1
      linarith
  have hn : S.Nonempty := Set.insert_nonempty _ _
  obtain ⟨z,hz,hcz⟩ := (lt_csSup_iff hB hn).1 hlt
  rcases Set.mem_insert_iff.mp hz with rfl | hz
  · exact (not_lt_of_ge hc hcz).elim
  · obtain ⟨x,y,f,g,hx,hy,hf,hg,rfl⟩ := hz
    exact ⟨x,y,f,g,hx,hy,hf,hg,hcz⟩

/-- The exact geometric lower-witness data. No compactness or maximizer is assumed. -/
theorem plane_witness_approaches_initialSlope
    (hL : 0 < initialSlope X) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ : ℝ, 0 < δ → δ < δ₀ →
      ∃ (x y : X) (T : X →L[ℝ] ℝ × ℝ) (a b : ℝ),
        ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ (∀ z, ‖T z‖ ≤ ‖z‖) ∧
        (∀ t : ℝ, T (x+t • y) = ((1-2*δ)*(1+a*t),(1-2*δ)*(1+b*t))) ∧
        |(a-b) - 2 * initialSlope X| < ε := by
  let η : ℝ := min (initialSlope X) (ε/4)
  have hη : 0 < η := lt_min hL (by positivity)
  have hηL : η ≤ initialSlope X := min_le_left _ _
  have hηε : η ≤ ε/4 := min_le_right _ _
  obtain ⟨r,hr,hlim⟩ := Metric.tendsto_nhdsWithin_nhds.1
    (width_tendsto_twice_initialSlope X) (η/2) (by positivity)
  refine ⟨min r (min (1/4) (ε/32)), lt_min hr (lt_min (by norm_num) (by positivity)), ?_⟩
  intro δ hδ hd
  have hdr : δ < r := hd.trans_le (min_le_left _ _)
  have hdf : δ < 1/4 := hd.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hdε : δ < ε/32 := hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hclose : |width X δ - 2*initialSlope X| < η/2 := by
    simpa only [Real.dist_eq] using (@hlim δ hδ
      (by simpa [Real.dist_eq, abs_of_pos hδ] using hdr))
  have hc₀ : 0 ≤ 2 * initialSlope X - η := by linarith
  have hc : 2 * initialSlope X - η < width X δ := by linarith [(abs_lt.1 hclose).1]
  obtain ⟨x,y,f,g,hx,hy,hf,hg,hgap⟩ := exists_large_slope_gap hc₀ hc
  obtain ⟨T,a,b,hT,ha,he⟩ := nearby_plane_lift hx hy hδ.le (by linarith) hf hg
  have hfrac : 4*δ/(1-2*δ) ≤ 8*δ := by
    apply (div_le_iff₀ (by linarith : 0 < 1-2*δ)).2
    nlinarith only [mul_nonneg hδ.le (show 0 ≤ 1/4-δ by linarith)]
  have hfg : f y-g y ≤ width X δ := by
    let S : Set ℝ := insert 0 {u | ∃ (x y : X) (f g : X →L[ℝ] ℝ),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ Norms f (x+δ • y) ∧ Norms g (x-δ • y) ∧ u = f y-g y}
    change f y-g y ≤ sSup S
    have hm : f y-g y ∈ S := by
      apply Set.mem_insert_of_mem
      exact ⟨x,y,f,g,hx,hy,hf,hg,rfl⟩
    apply le_csSup _ hm
    use 2
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · norm_num
    · obtain ⟨x',y',f',g',_,hy',hf',hg',rfl⟩ := hu
      have h₁ := (abs_le.mp (abs_apply_le f' hf'.1 y')).2
      have h₂ := (abs_le.mp (abs_apply_le g' hg'.1 y')).1
      linarith
  refine ⟨x,y,T,a,b,hx,hy,hT,ha,abs_lt.2 ⟨?_,?_⟩⟩
  · linarith [(abs_le.1 he).1, hfrac]
  · linarith [(abs_le.1 he).2, (abs_lt.1 hclose).2, hfrac]


/-- A normalized factor of the roots-of-unity product, viewed as a real-linear map. -/
def planeFactor (zeta : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (1-zeta)⁻¹ • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
    zeta • Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))

@[simp] theorem planeFactor_apply (zeta : ℂ) (a b : ℝ) :
    planeFactor zeta (a,b) = ((a:ℂ)-zeta*(b:ℂ))/(1-zeta) := by
  simp [planeFactor, div_eq_mul_inv, mul_comm]

/-- A real homogeneous form whose diagonal is the phase-rotated product. -/
def rootProductForm {d : ℕ} (c : ℂ) (zeta : Fin d → ℂ) : Form (ℝ × ℝ) d :=
  Complex.reCLM.compContinuousMultilinearMap
    (c • (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin d) ℂ).compContinuousLinearMap
      (fun j => planeFactor (zeta j)))

theorem rootProduct_diagonal {d : ℕ} (c : ℂ) (zeta : Fin d → ℂ) (a b : ℝ) :
    diagonal (rootProductForm c zeta) (a,b) =
      (c * ∏ j : Fin d, ((a:ℂ)-(zeta j)*(b:ℂ))/(1-zeta j)).re := by
  change (c * ∏ j : Fin d, planeFactor (zeta j) (a,b)).re = _
  simp

/-- The normalized product pulled back to the selected real affine line. -/
theorem pullback_rootProduct_slice {d : ℕ} (c : ℂ) (zeta : Fin d → ℂ)
    (T : X →L[ℝ] ℝ × ℝ) (x y : X) (r a b : ℝ)
    (hT : ∀ t : ℝ, T (x+t • y) = (r*(1+a*t),r*(1+b*t))) (t : ℝ) :
    diagonal (pullback T (rootProductForm c zeta)) (x+t • y) =
      (c * ∏ j : Fin d,
        (((r*(1+a*t) : ℝ):ℂ) - (zeta j)*((r*(1+b*t) : ℝ):ℂ))/(1-zeta j)).re := by
  change diagonal (rootProductForm c zeta) (T (x+t • y)) = _
  rw [hT, rootProduct_diagonal]

/-- A scalar modulus estimate for the complex product suffices for admissibility. -/
theorem rootProduct_admissible_of_bound {d : ℕ} (c : ℂ) (zeta : Fin d → ℂ)
    (hc : ‖c‖ ≤ 1)
    (h : ∀ a b : ℝ, ‖∏ j : Fin d, ((a:ℂ)-(zeta j)*(b:ℂ))/(1-zeta j)‖
      ≤ (max |a| |b|)^d) : admissible (rootProductForm c zeta) := by
  intro z
  rcases z with ⟨a,b⟩
  rw [rootProduct_diagonal, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans
    (by simpa only [one_mul] using h a b)

end FHKL.NormMarkov
