import FHKLCotAsymptotic

/-! Precise complex-analytic interfaces for paper v0.4, Sections 4–5.
These propositions are obligations, not asserted axioms. -/
open Polynomial Finset Filter MeasureTheory
open scoped BigOperators Topology
noncomputable section
namespace FHKL

def scale (d : ℕ) : ℝ := (d:ℝ) * Real.log (d:ℝ)
def epsScale (d : ℕ) : ℝ := (scale d)⁻¹

theorem scale_pos {d : ℕ} (hd : 2 ≤ d) : 0 < scale d := by
  have h : (1:ℝ) < (d:ℝ) := by exact_mod_cast (show 1 < d by omega)
  unfold scale
  exact mul_pos (by linarith) (Real.log_pos h)

def complexify (p : ℝ[X]) : ℂ[X] := p.map (algebraMap ℝ ℂ)
def scaled (x : ℝ) (d : ℕ) (p : ℝ[X]) (z : ℂ) : ℂ :=
  (complexify p).eval ((x:ℂ) + (epsScale d : ℂ) * z)

def normalizedJet (x : ℝ) (d k : ℕ) (p : ℝ[X]) : ℝ :=
  |(polyDeriv k p).eval x| / (scale d)^k

def diskConverges (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∀ z : ℂ, ‖z‖ ≤ R → ‖f n z - g z‖ < ε

def realConverges (f : ℕ → ℝ) (l : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, |f n - l| < ε

theorem realConverges_tendsto {f : ℕ → ℝ} {l : ℝ} (h : realConverges f l) :
    Tendsto f atTop (𝓝 l) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N,hN⟩ := h ε hε
  exact ⟨N, fun n hn => by simpa [Real.dist_eq] using hN n hn⟩

def weightLog (t : ℝ) : ℝ := Real.log (max 1 |t|)
def poisson (z : ℂ) : ℝ :=
  if z.im = 0 then weightLog z.re else
  (1/Real.pi) * ∫ t : ℝ, |z.im| * weightLog t /
    ((t-z.re)^2 + z.im^2)

/-- Lemma 4.1 including reflection. -/
def PoissonMajorant : Prop := ∀ d p, FHKLAdmissible d p → ∀ z : ℂ,
  ‖(complexify p).eval z‖ ≤ Real.exp ((d:ℝ) * poisson z)

/-- Lemma 4.2, uniform even when Im w tends to zero. -/
def CornerScaling : Prop := ∀ R : ℝ, 0 < R → ∃ C η : ℝ, 0 ≤ C ∧ 0 < η ∧
  ∀ e : ℝ, 0 < e → e ≤ η → ∀ w : ℂ, ‖w‖ ≤ R →
    |poisson (1 + (e:ℂ)*w) - e * |w.im| / Real.pi * Real.log e⁻¹| ≤ C*e

/-- Uniform exponential envelope on compact disks. -/
def UniformEnvelope (A : ℕ → ℝ[X] → Prop) (x σ : ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ,
    ∀ d ≥ N, ∀ p : ℝ[X], A d p → ∀ w : ℂ, ‖w‖ ≤ R →
      ‖scaled x d p w‖ ≤ Real.exp (σ * |w.im| + δ)

/-- Elementary scalar estimates after the Poisson bounds. -/
def ScaleEnvelopeTransfer : Prop := PoissonMajorant → CornerScaling →
  UniformEnvelope FHKLAdmissible 1 (1/Real.pi)

/-- General normal-family principle, not the desired extremal bound. -/
def NormalFamily : Prop := ∀ (f : ℕ → ℂ → ℂ) (σ : ℝ),
  (∀ n, Differentiable ℂ (f n)) →
  (∀ R : ℝ, 0 < R → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
    ∀ w : ℂ, ‖w‖ ≤ R → ‖f n w‖ ≤ Real.exp (σ * |w.im| + δ)) →
  ∃ (φ : ℕ → ℕ) (F : ℂ → ℂ), StrictMono φ ∧ Differentiable ℂ F ∧
    diskConverges (fun n => f (φ n)) F ∧ ∀ w : ℂ, ‖F w‖ ≤ Real.exp (σ*|w.im|)

/-- Classical entire-function Bernstein inequality, iterated at the origin. -/
def EntireBernstein : Prop := ∀ (σ : ℝ) (F : ℂ → ℂ), 0 ≤ σ → Differentiable ℂ F →
  (∀ w : ℂ, ‖F w‖ ≤ Real.exp (σ*|w.im|)) → ∀ k : ℕ,
    ‖iteratedDeriv k F 0‖ ≤ σ^k

/-- Cauchy convergence of derivatives and the affine chain rule. -/
def JetConvergence : Prop := ∀ (x : ℝ) (d : ℕ → ℕ) (p : ℕ → ℝ[X]) (F : ℂ → ℂ),
  (∀ n, n ≤ d n) → Differentiable ℂ F →
  diskConverges (fun n => scaled x (d n) (p n)) F → ∀ k : ℕ,
  realConverges (fun n => normalizedJet x (d n) k (p n)) ‖iteratedDeriv k F 0‖

/-- Root-product limit before taking real coefficients (Lemma 5.1). -/
def RootLocalLimit : Prop := diskConverges
  (fun d w => (RootWitness.Q d).eval (1+(epsScale d:ℂ)*w))
  (fun w => Complex.exp (Complex.I*w/(Real.pi:ℂ)))

/-- Real part via Im(i z), using the audited coefficient extraction. -/
def phaseWitness (d k : ℕ) : ℝ[X] :=
  RootWitness.imPoly (C (Complex.I * (Complex.I⁻¹)^k) * RootWitness.Q d)

def phaseLimit (σ : ℝ) (k : ℕ) (w : ℂ) : ℂ :=
  Complex.cos ((σ:ℂ)*w - (k:ℂ)*(Real.pi:ℂ)/2)

/-- Real-part projection, phase rotation, admissibility, and limit transfer. -/
def PhaseWitnessLimit : Prop := RootLocalLimit → ∀ k : ℕ,
  (∀ d, FHKLAdmissible d (phaseWitness d k)) ∧
  diskConverges (fun d => scaled 1 d (phaseWitness d k)) (phaseLimit (1/Real.pi) k)

/-- Projective correspondence at the scaled level in both directions. -/
def ProjectiveLimitTransfer : Prop :=
  (UniformEnvelope FHKLAdmissible 1 (1/Real.pi) →
    UniformEnvelope HarrisAdmissible 0 (2/Real.pi)) ∧
  (∀ k : ℕ, diskConverges (fun d => scaled 1 d (phaseWitness d k)) (phaseLimit (1/Real.pi) k) →
    diskConverges (fun d => scaled 0 d (reverse d (phaseWitness d k))) (phaseLimit (2/Real.pi) k))

/-- Elementary calculus for the limiting cosine, separate from Bernstein. -/
def PhaseDerivative : Prop := ∀ (σ : ℝ) (k : ℕ), 0 ≤ σ →
  Differentiable ℂ (phaseLimit σ k) ∧ ‖iteratedDeriv k (phaseLimit σ k) 0‖ = σ^k

end FHKL
end
