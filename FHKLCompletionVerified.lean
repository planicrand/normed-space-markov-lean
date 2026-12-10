import FHKLCompletionRootLimit
import FHKLCompletionCorner
import FHKLCompletionPoisson
import FHKLCompletionProjective
import FHKLSharp
import FHKLCompletionCalculus
import FHKLCompletionCot
import FHKLCompletionMontel
import FHKLCompletionPhase

/-! Verified progress on the completion, independent of the experimental file
that contains admissions. The only open analytic inputs occur as explicit
parameters of the conditional extremal statements. -/
open Filter
open scoped Topology
noncomputable section
namespace FHKL.Completion

/-- The paper's explicit witness has its stated two-term asymptotic. -/
theorem witness_second_term_verified : RootSecondTerm :=
  root_second_term_of_riemann cot_riemann_proved

theorem main_from_remaining (hp : PoissonMajorant) (hc : CornerScaling)
    (hb : EntireBernstein) (hr : RootLocalLimit) (ht : ProjectiveLimitTransfer) (k : ℕ) :
    Tendsto (fun d : ℕ => KOrder d k / (scale d)^k) atTop (𝓝 ((1/Real.pi)^k)) ∧
    Tendsto (fun d : ℕ => MOrder d k / (scale d)^k) atTop (𝓝 ((2/Real.pi)^k)) :=
  sharp_asymptotics (envelope_transfer_proved hp hc) normal_family_proved hb
    jet_convergence_proved hr phase_witness_limit_proved ht phase_derivative_proved k

theorem sensitivity_from_remaining (hp : PoissonMajorant) (hc : CornerScaling)
    (hb : EntireBernstein) (hr : RootLocalLimit) (ht : ProjectiveLimitTransfer) :
    Tendsto (fun d : ℕ => S d / scale d) atTop (𝓝 (2/Real.pi)) :=
  sharp_sensitivity (envelope_transfer_proved hp hc) normal_family_proved hb
    jet_convergence_proved hr phase_witness_limit_proved ht phase_derivative_proved

end FHKL.Completion
