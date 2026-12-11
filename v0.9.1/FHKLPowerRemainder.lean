import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

open Set Real
noncomputable section
set_option maxHeartbeats 1300000
namespace FHKL.MarkovV091

def absPowerDeriv (p x : ℝ) : ℝ := p * (x⁺ ^ (p-1 : ℝ) - x⁻ ^ (p-1 : ℝ))

private theorem absPowerDeriv_eq (p x : ℝ) (hp : 1 < p) :
    absPowerDeriv p x = p*|x|^(p-2 : ℝ)*x := by
  have hx0 := sub_pos.mpr hp
  by_cases hz : x = 0
  · subst x
    simp [absPowerDeriv]
  · by_cases h : 0 ≤ x
    · have hx : 0 < x := lt_of_le_of_ne h (Ne.symm hz)
      rw [abs_of_nonneg h]
      simp only [absPowerDeriv,posPart_eq_self.mpr h,negPart_eq_zero.mpr h,
        zero_rpow hx0.ne',sub_zero]
      rw [mul_assoc p, ← rpow_add_one hz, show p-2+1=p-1 by ring]
    · have hx : x < 0 := lt_of_not_ge h
      rw [abs_of_neg hx]
      simp only [absPowerDeriv,posPart_eq_zero.mpr hx.le,negPart_eq_neg.mpr hx.le,
        zero_rpow hx0.ne',zero_sub]
      have he : (-x)^(p-2 : ℝ)*(-x) = (-x)^(p-1 : ℝ) := by
        rw [← rpow_add_one (neg_ne_zero.mpr hz),show p-2+1=p-1 by ring]
      calc
        _ = -(p*((-x)^(p-2 : ℝ)*(-x))) := by rw [he,mul_neg]
        _ = _ := by ring

theorem absPower_hasDerivAt (p x : ℝ) (hp : 1 < p) :
    HasDerivAt (fun t : ℝ => |t|^p) (absPowerDeriv p x) x := by
  rw [absPowerDeriv_eq p x hp]
  exact hasDerivAt_abs_rpow x hp

private theorem positive_rpow_hölder_ordered (s u v : ℝ) (hs : 0 < s)
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 2) :
    v^s-u^s ≤ (1+s*2^(s-1 : ℝ))*(v-u)^(min 1 s) := by
  have hv0 := hu.trans huv
  have hD : 0 ≤ v-u := sub_nonneg.mpr huv
  have hC : 1 ≤ 1+s*2^(s-1 : ℝ) := le_add_of_nonneg_right (by positivity)
  by_cases h : s ≤ 1
  · rw [min_eq_right h]
    have hh := rpow_add_le_add_rpow hu hD hs.le h
    rw [show u+(v-u)=v by ring] at hh
    exact (sub_le_iff_le_add'.mpr hh).trans (le_mul_of_one_le_left (rpow_nonneg hD _) hC)
  · have hs1 : 1 < s := lt_of_not_ge h
    rw [min_eq_left hs1.le,rpow_one]
    rcases huv.lt_or_eq with huv|rfl
    · have hCf : Continuous (fun t : ℝ => t^s) :=
        continuous_id.rpow_const (fun _ => Or.inr hs.le)
      obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t^s)
        (fun t => s*t^(s-1 : ℝ)) huv hCf.continuousOn (fun x hx =>
          by
          have hh := hasDerivAt_rpow_const (x := x) (p := s) (Or.inl (ne_of_gt (hu.trans_lt hx.1)))
          simpa only [mul_comm] using hh)
      have hx0 : 0 ≤ x := hu.trans hx.1.le
      have hx2 : x ≤ 2 := hx.2.le.trans hv
      have hpow := rpow_le_rpow hx0 hx2 (sub_nonneg.mpr hs1.le)
      rw [← (eq_div_iff (sub_ne_zero.mpr huv.ne')).mp hx']
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hs.le) hD,hD]
    · simp

private theorem positive_rpow_hölder (s u v : ℝ) (hs : 0 < s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hu2 : u ≤ 2) (hv2 : v ≤ 2) :
    |u^s-v^s| ≤ (1+s*2^(s-1 : ℝ))*|u-v|^(min 1 s) := by
  rcases le_total u v with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (rpow_le_rpow hu h hs.le)),
      abs_of_nonpos (sub_nonpos.mpr h),neg_sub,neg_sub]
    exact positive_rpow_hölder_ordered s u v hs hu h hv2
  · rw [abs_of_nonneg (sub_nonneg.mpr (rpow_le_rpow hv h hs.le)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact positive_rpow_hölder_ordered s v u hs hv h hu2

theorem absPowerDeriv_hölder (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, |x| ≤ 2 → |y| ≤ 2 →
      |absPowerDeriv p x-absPowerDeriv p y| ≤ C*|x-y|^(min 1 (p-1)) := by
  let s := p-1
  let c := 1+s*2^(s-1 : ℝ)
  have hs : 0 < s := sub_pos.mpr hp
  have hp0 : 0 ≤ p := by linarith only [hp]
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hh (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
      |x⁺ ^ s-y⁺ ^ s| ≤ c*|x-y|^(min 1 s) := by
    have hxf : x⁺ ≤ |x| := max_le (le_abs_self _) (abs_nonneg _)
    have hyf : y⁺ ≤ |y| := max_le (le_abs_self _) (abs_nonneg _)
    refine (positive_rpow_hölder s x⁺ y⁺ hs (posPart_nonneg _) (posPart_nonneg _)
      (hxf.trans hx) (hyf.trans hy)).trans ?_
    apply mul_le_mul_of_nonneg_left _ hc
    apply rpow_le_rpow (abs_nonneg _)
    · rw [abs_le]
      constructor
      · have hb : y ≤ x⁺ + |x-y| := by linarith only [le_abs_self (y-x),le_posPart x,abs_sub_comm y x]
        have hh : y⁺ ≤ x⁺ + |x-y| := max_le hb (by positivity)
        linarith only [hh]
      · have hb : x ≤ y⁺+|x-y| := by linarith only [le_abs_self (x-y),le_posPart y]
        have hh : x⁺ ≤ y⁺+|x-y| := max_le hb (by positivity)
        linarith only [hh]
    · exact le_min zero_le_one hs.le
  refine ⟨p*(2*c),mul_nonneg hp0 (mul_nonneg (by norm_num) hc),?_⟩
  intro x y hx hy
  have h1 := hh x y hx hy
  have h2 := hh (-x) (-y) (by simpa only [abs_neg] using hx) (by simpa only [abs_neg] using hy)
  change |x⁻ ^ s-y⁻ ^ s| ≤ c*|-x- -y|^(min 1 s) at h2
  rw [show -x- -y = -(x-y) by ring,abs_neg] at h2
  unfold absPowerDeriv
  rw [← mul_sub,abs_mul,abs_of_nonneg hp0]
  rw [mul_assoc p]
  apply mul_le_mul_of_nonneg_left _ hp0
  change |(x⁺^s-x⁻^s)-(y⁺^s-y⁻^s)| ≤ _
  rw [show (x⁺^s-x⁻^s)-(y⁺^s-y⁻^s) = (x⁺^s-y⁺^s)-(x⁻^s-y⁻^s) by ring]
  have hh := abs_sub_le (x⁺^s-y⁺^s) 0 (x⁻^s-y⁻^s)
  rw [sub_zero,zero_sub,abs_neg] at hh
  exact hh.trans (by linarith only [h1,h2])

/-- Uniform power remainder on the compact scalar interval needed for ℓp. -/
theorem absPower_remainder (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a t : ℝ, |a| ≤ 1 → |t| ≤ 1 →
      |(|a+t|^p-|a|^p)-absPowerDeriv p a*t| ≤ C*|t|^(1+min 1 (p-1)) := by
  obtain ⟨C,hC,hH⟩ := absPowerDeriv_hölder p hp
  refine ⟨C,hC,?_⟩
  intro a t ha ht
  let F (u : ℝ) := |a+u*t|^p
  have hder (u : ℝ) : HasDerivAt F (absPowerDeriv p (a+u*t)*t) u := by
    have hh := (absPower_hasDerivAt p (a+u*t) hp).scomp u
      (((hasDerivAt_id u).mul_const t).const_add a)
    simpa only [F,Function.comp_def,id_eq,one_mul,smul_eq_mul,mul_comm t] using hh
  have hcont : Continuous F := continuous_iff_continuousAt.mpr (fun u => (hder u).continuousAt)
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope F _ (by norm_num : (0:ℝ) < 1)
    hcont.continuousOn (fun u _ => hder u)
  have hu' : |u| ≤ 1 := by rw [abs_of_pos hu.1]; exact hu.2.le
  have harg : |a+u*t| ≤ 2 := (abs_add_le _ _).trans (by
    rw [abs_mul]
    linarith only [ha,ht,mul_le_of_le_one_left (abs_nonneg t) hu'])
  have hh := hH (a+u*t) a harg (ha.trans (by norm_num))
  rw [add_sub_cancel_left] at hh
  have hsmall : |u*t| ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hu'
  have hq : 0 ≤ min 1 (p-1) := le_min zero_le_one (by linarith only [hp])
  have hpower := rpow_le_rpow (abs_nonneg (u*t)) hsmall hq
  have hF : |a+t|^p-|a|^p = absPowerDeriv p (a+u*t)*t := by simpa [F] using he.symm
  rw [hF,← sub_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left hpower hC)) (abs_nonneg _)).trans_eq ?_
  by_cases hz : t = 0
  · subst t
    rw [abs_zero,mul_zero,zero_rpow (by linarith only [hq] : 1+min (1:ℝ) (p-1) ≠ 0),mul_zero]
  · rw [mul_assoc, ← rpow_add_one (abs_ne_zero.mpr hz),add_comm (min (1:ℝ) (p-1)) 1]

end FHKL.MarkovV091
