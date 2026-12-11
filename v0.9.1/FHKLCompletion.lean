import FHKLCompletionVerified
import FHKLCompletionBernstein

/-! The original completion of the FHKL manuscript, with all eleven inputs
proved. The three manuscript endpoints at the end of this file are
unconditional. See AuditCompletion.lean for the explicit axiom audit. -/
open Polynomial Filter
open scoped Topology
noncomputable section
namespace FHKL.Completion

-- Paper Section 2: removable singularity, primitive log(sin t/t), and mesh estimate.
theorem cot_riemann : CotRiemannEstimate := cot_riemann_proved

-- Paper Lemma 4.1: half-plane Poisson majorant, including reflection.
theorem poisson_majorant : PoissonMajorant := poisson_majorant_proved

-- Paper Lemma 4.2: three-region estimate, uniform up to the real boundary.
theorem corner_scaling : CornerScaling := corner_scaling_proved

-- Paper Section 4: d*eps -> 0 and d*eps*log(1/eps) -> 1.
theorem envelope_transfer : ScaleEnvelopeTransfer := envelope_transfer_proved

-- Montel and preservation of the exponential envelope.
theorem normal_family : NormalFamily := normal_family_proved

-- Bernstein for entire functions of exponential type, fixed derivative order.
theorem entire_bernstein : EntireBernstein := entire_bernstein_proved

-- Cauchy convergence of all fixed derivatives and affine polynomial chain rule.
theorem jet_convergence : JetConvergence := jet_convergence_proved

-- Lemma 5.1: logarithmic product expansion for the root witness.
theorem root_local_limit : RootLocalLimit := root_local_limit_proved

-- Phase rotation and coefficient real part, including admissibility.
theorem phase_witness_limit : PhaseWitnessLimit := phase_witness_limit_proved

-- Scaled projective transformation in both directions.
theorem projective_limit_transfer : ProjectiveLimitTransfer := projective_limit_transfer_proved

-- Derivatives of the limiting cosine.
theorem phase_derivative : PhaseDerivative := phase_derivative_proved

/-- The manuscript’s sharp extremal limits in every fixed derivative order. -/
theorem paper_main (k : ℕ) :
    Tendsto (fun d : ℕ => KOrder d k / (scale d)^k) atTop (𝓝 ((1/Real.pi)^k)) ∧
    Tendsto (fun d : ℕ => MOrder d k / (scale d)^k) atTop (𝓝 ((2/Real.pi)^k)) :=
  sharp_asymptotics (envelope_transfer poisson_majorant corner_scaling)
    normal_family entire_bernstein jet_convergence root_local_limit phase_witness_limit
    projective_limit_transfer phase_derivative k

theorem paper_walsh_asymptotic : Tendsto (fun d : ℕ => S d / scale d) atTop (𝓝 (2/Real.pi)) :=
  sharp_sensitivity (envelope_transfer poisson_majorant corner_scaling)
    normal_family entire_bernstein jet_convergence root_local_limit phase_witness_limit
    projective_limit_transfer phase_derivative

theorem paper_witness_second_term : RootSecondTerm := witness_second_term_verified

end FHKL.Completion
end
