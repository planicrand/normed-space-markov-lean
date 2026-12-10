import FHKLAnalytic
import FHKLRSFinite

/-! Conditional assembly of the paper's main theorem. -/
open Polynomial Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace FHKL

def JetUpper (A : ℕ → ℝ[X] → Prop) (x σ : ℝ) (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ d ≥ N, ∀ p : ℝ[X], A d p →
    normalizedJet x d k p ≤ σ^k + ε

/-- Normal-family contradiction: no finite-dimensional maximizer is assumed. -/
theorem jetUpper_of_envelope (A : ℕ → ℝ[X] → Prop) (x σ : ℝ) (k : ℕ)
    (hσ : 0 ≤ σ) (henv : UniformEnvelope A x σ) (hm : NormalFamily)
    (hb : EntireBernstein) (hj : JetConvergence) : JetUpper A x σ k := by
  unfold JetUpper
  intro ε hε
  by_contra! h
  choose d hd p hp hv using h
  let f : ℕ → ℂ → ℂ := fun n => scaled x (d n) (p n)
  have hdiff (n : ℕ) : Differentiable ℂ (f n) := by
    unfold f scaled
    fun_prop
  have hf : ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
      ∀ w : ℂ, ‖w‖ ≤ R → ‖f n w‖ ≤ Real.exp (σ * |w.im| + δ) := by
    intro R hR δ hδ
    obtain ⟨N,hN⟩ := henv R hR δ hδ
    exact ⟨N,fun n hn => hN (d n) (hn.trans (hd n)) (p n) (hp n)⟩
  obtain ⟨φ,F,hφ,hF,hconv,hbound⟩ := hm f σ hdiff hf
  have hφn (n : ℕ) : n ≤ φ n := by
    induction n with
    | zero => omega
    | succ n ih =>
      have h : φ n < φ (n + 1) := hφ (Nat.lt_succ_self n)
      change n + 1 ≤ φ (n + 1)
      omega
  have hlim := hj x (fun n => d (φ n)) (fun n => p (φ n)) F
    (fun n => (hφn n).trans (hd (φ n))) hF hconv k
  have hBern := hb σ F hσ hF hbound k
  obtain ⟨N,hN⟩ := hlim ε hε
  have hnear := hN N le_rfl
  have hbad := hv (φ N)
  have hnear' := (abs_lt.mp hnear).2
  linarith

/-- Generic extremal squeeze; positive normalization and sSup are explicit. -/
theorem extremal_limit (A : ℕ → ℝ[X] → Prop) (x σ : ℝ) (k : ℕ)
    (hbdd : ∀ d, BddAbove (derivativeValues A x d k))
    (hz : ∀ d, A d 0) (hupper : JetUpper A x σ k)
    (p : ℕ → ℝ[X]) (hp : ∀ d, A d (p d))
    (hlower : realConverges (fun d => normalizedJet x d k (p d)) (σ^k)) :
    Tendsto (fun d : ℕ => sSup (derivativeValues A x d k) / (scale d)^k) atTop (𝓝 (σ^k)) := by
  apply realConverges_tendsto
  intro ε hε
  obtain ⟨Nu,hu⟩ := hupper (ε/2) (by positivity)
  obtain ⟨Nl,hl⟩ := hlower (ε/2) (by positivity)
  refine ⟨max 2 (max Nu Nl), ?_⟩
  intro d hd
  have hd2 : 2 ≤ d := (le_max_left _ _).trans hd
  have hdu : Nu ≤ d := (le_max_left _ _).trans ((le_max_right _ _).trans hd)
  have hdl : Nl ≤ d := (le_max_right _ _).trans ((le_max_right _ _).trans hd)
  have hs : 0 < (scale d)^k := pow_pos (scale_pos hd2) _
  have hsup : sSup (derivativeValues A x d k) ≤ (σ^k+ε/2)*(scale d)^k := by
    apply csSup_le (derivativeValues_nonempty A x d k (hz d))
    rintro z ⟨q,hq,rfl⟩
    exact (div_le_iff₀ hs).mp (hu d hdu q hq)
  have hw : |(polyDeriv k (p d)).eval x| ≤ sSup (derivativeValues A x d k) :=
    le_csSup (hbdd d) ⟨p d,hp d,rfl⟩
  have hlow := div_le_div_of_nonneg_right hw hs.le
  have hnear := abs_lt.mp (hl d hdl)
  have hhi := (div_le_iff₀ hs).2 hsup
  change |sSup (derivativeValues A x d k) / (scale d)^k - σ^k| < ε
  change - (ε/2) < |(polyDeriv k (p d)).eval x| / (scale d)^k - σ^k ∧
    |(polyDeriv k (p d)).eval x| / (scale d)^k - σ^k < ε/2 at hnear
  exact abs_lt.mpr ⟨by linarith [hnear.1], by linarith⟩

/-- Paper Theorem 1.1, conditional on the named analytic obligations. -/
theorem sharp_asymptotics (henv : UniformEnvelope FHKLAdmissible 1 (1/Real.pi))
    (hm : NormalFamily) (hb : EntireBernstein) (hj : JetConvergence)
    (hr : RootLocalLimit) (hw : PhaseWitnessLimit) (ht : ProjectiveLimitTransfer) (hc : PhaseDerivative)
    (k : ℕ) :
    Tendsto (fun d : ℕ => KOrder d k / (scale d)^k) atTop (𝓝 ((1/Real.pi)^k)) ∧
    Tendsto (fun d : ℕ => MOrder d k / (scale d)^k) atTop (𝓝 ((2/Real.pi)^k)) := by
  obtain ⟨hpa,hpl⟩ := hw hr k
  obtain ⟨hfd,hfder⟩ := hc (1/Real.pi) k (by positivity)
  obtain ⟨hgd,hgder⟩ := hc (2/Real.pi) k (by positivity)
  have hK := hj 1 (fun n => n) (fun d => phaseWitness d k) _ (fun _ => le_rfl) hfd hpl k
  rw [hfder] at hK
  have hM := hj 0 (fun n => n) (fun d => reverse d (phaseWitness d k)) _
    (fun _ => le_rfl) hgd (ht.2 k hpl) k
  rw [hgder] at hM
  constructor
  · exact extremal_limit FHKLAdmissible 1 _ k (fun d => KOrder_bdd d k) zero_fhkl
      (jetUpper_of_envelope _ _ _ _ (by positivity) henv hm hb hj) _ hpa hK
  · exact extremal_limit HarrisAdmissible 0 _ k (fun d => MOrder_bdd d k) zero_harris
      (jetUpper_of_envelope _ _ _ _ (by positivity) (ht.1 henv) hm hb hj) _
      (fun d => reverse_admissible d _ (hpa d)) hM

theorem sharp_sensitivity (henv : UniformEnvelope FHKLAdmissible 1 (1/Real.pi))
    (hm : NormalFamily) (hb : EntireBernstein) (hj : JetConvergence)
    (hr : RootLocalLimit) (hw : PhaseWitnessLimit) (ht : ProjectiveLimitTransfer) (hc : PhaseDerivative) :
    Tendsto (fun d : ℕ => S d / scale d) atTop (𝓝 (2/Real.pi)) := by
  have h := (sharp_asymptotics henv hm hb hj hr hw ht hc 1).2
  simpa only [MOrder_one, pow_one, homogeneous_walsh_sensitivity_eq] using h

end FHKL
end
