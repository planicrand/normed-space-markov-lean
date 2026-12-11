import FHKLPowerRemainder
import FHKLUniformDini
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Normed.Lp.PiLp

open Set Filter MeasureTheory Finset Real FHKL.NormGeometry FHKL.NormMarkov
open scoped ENNReal Topology Asymptotics
noncomputable section
set_option maxHeartbeats 1500000
namespace FHKL.MarkovV091

theorem uniformSmooth_dini_of_power_modulus {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C q : ℝ} (_hC : 0 ≤ C) (hq : 0 < q)
    (h : ∀ t ∈ Ioc (0:ℝ) (1/2), modulus X t ≤ C*t^(1+q)) :
    UniformSmooth X ∧ diniMass X < ⊤ := by
  constructor
  · unfold UniformSmooth
    have hcont : ContinuousAt (fun t : ℝ => C*t^q) 0 :=
      continuousAt_const.mul (continuousAt_rpow_const 0 q (Or.inr hq.le))
    have hlim : Tendsto (fun t : ℝ => C*t^q) (𝓝[>] 0) (𝓝 0) := by
      simpa only [zero_rpow hq.ne',mul_zero] using
        hcont.tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact div_nonneg (modulus_nonneg X t) (show 0 < t from ht).le
    · have hc : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1/2 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
      filter_upwards [self_mem_nhdsWithin,hc] with t ht hc
      have ht' : 0 < t := ht
      apply (div_le_iff₀ ht').mpr
      have hb := h t ⟨ht',hc.le⟩
      rw [add_comm 1 q,rpow_add_one ht'.ne',← mul_assoc] at hb
      exact hb
  · have hi : IntegrableOn (fun t : ℝ => C*t^(q-1 : ℝ)) (Ioc 0 (1/2)) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ)≤1/2)).1
        (intervalIntegral.intervalIntegrable_rpow' (show -1 < q-1 by linarith only [hq]))).const_mul C
    unfold diniMass
    apply lt_of_le_of_lt _ hi.lintegral_lt_top
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ (pow_pos ht.1 2)).mpr
    have he : t^(q-1 : ℝ)*t^2 = t^(1+q) := by
      rw [← rpow_natCast,← rpow_add ht.1,show q-1+(2:ℕ)=1+q by push_cast; ring]
    rw [mul_assoc,he]
    exact h t ht

/-- The finite ℓp modulus has the power type min(p,2), proved directly on coordinates. -/
theorem finite_lp_power_modulus (ι : Type*) [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0:ℝ) (1/2),
      modulus (PiLp p (fun _ : ι => ℝ)) t ≤ C*t^(1+min 1 (p.toReal-1)) := by
  let P := p.toReal
  let q := 1+min 1 (P-1)
  let E := PiLp p (fun _ : ι => ℝ)
  have hP : 0 < P := zero_lt_one.trans hp
  have hq : 0 ≤ q := add_nonneg zero_le_one (le_min zero_le_one (sub_nonneg.mpr hp.le))
  obtain ⟨D,hD,hpow⟩ := absPower_remainder P hp
  let C := (Fintype.card ι:ℝ)*D
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) hD
  refine ⟨C,hC,?_⟩
  intro t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2.trans (by norm_num)
  apply csSup_le (Set.insert_nonempty _ _)
  rintro _ (rfl | ⟨x,y,hx,hy,rfl⟩)
  · exact mul_nonneg hC (rpow_nonneg ht0.le _)
  · let S (z : E) := ∑ i, |z i|^P
    have hS (z : E) : 0 ≤ S z := Finset.sum_nonneg fun _ _ => rpow_nonneg (abs_nonneg _) _
    have hn (z : E) : ‖z‖ = (S z)^(1/P) := by
      simpa only [S,Real.norm_eq_abs] using PiLp.norm_eq_sum hP z
    have hxS : S x = 1 := by
      have hh := congrArg (fun r : ℝ => r^P) ((hn x).symm.trans hx)
      change ((S x)^(1/P))^P = (1:ℝ)^P at hh
      rwa [← rpow_mul (hS x),div_mul_cancel₀ _ hP.ne',rpow_one,one_rpow] at hh
    have hcoord (i : ι) : |x i| ≤ 1 ∧ |y i| ≤ 1 := by
      constructor
      · rw [← Real.norm_eq_abs,← hx]; exact PiLp.norm_apply_le x i
      · rw [← Real.norm_eq_abs,← hy]; exact PiLp.norm_apply_le y i
    have hsum : (S (x+t • y)+S (x-t • y))/2 ≤ 1+C*t^q := by
      have hb (i : ι) :
          |(x+t • y) i|^P + |(x-t • y) i|^P ≤ 2*|x i|^P+2*(D*t^q) := by
        obtain ⟨hi,hj⟩ := hcoord i
        have hti : |t*y i| ≤ t := by
          rw [abs_mul,abs_of_pos ht0]; simpa only [mul_one] using mul_le_mul_of_nonneg_left hj ht0.le
        have hpw := mul_le_mul_of_nonneg_left (rpow_le_rpow (abs_nonneg _) hti hq) hD
        have hp₁ := (abs_le.mp (hpow (x i) (t*y i) hi (hti.trans ht1))).2.trans hpw
        have hp₂ := (abs_le.mp (hpow (x i) (-(t*y i)) hi
          (by rw [abs_neg]; exact hti.trans ht1))).2
        rw [abs_neg] at hp₂
        have hp₂' := hp₂.trans hpw
        change |x i+t*y i|^P + |x i-t*y i|^P ≤ _
        rw [sub_eq_add_neg]
        linarith only [hp₁,hp₂']
      have hh := sum_le_sum (fun i (_ : i ∈ Finset.univ) => hb i)
      rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hh
      change S (x+t • y)+S (x-t • y) ≤ 2*S x + _ at hh
      unfold C
      nlinarith only [hh,hxS]
    have hr0 : 0 ≤ 1/P := by positivity
    have hr1 : 1/P ≤ 1 := (div_le_iff₀ hP).mpr (by simpa using hp.le)
    have hConc := concaveOn_rpow hr0 hr1
    have H := hConc.2 (show S (x+t • y) ∈ Set.Ici 0 from hS _)
      (show S (x-t • y) ∈ Set.Ici 0 from hS _)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ)+1/2=1 by norm_num)
    have H' : (‖x+t • y‖+‖x-t • y‖)/2 ≤ ((S (x+t • y)+S (x-t • y))/2)^(1/P) := by
      rw [hn,hn]
      simp only [smul_eq_mul] at H
      convert H using 1 <;> ring
    have hnon : 0 ≤ (S (x+t • y)+S (x-t • y))/2 := by positivity
    have hbase : 1 ≤ 1+C*t^q := le_add_of_nonneg_right (mul_nonneg hC (rpow_nonneg ht0.le _))
    have Ha := (rpow_le_rpow hnon hsum hr0).trans
      (show (1+C*t^q)^(1/P) ≤ 1+C*t^q from
        by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hbase hr1)
    change symmetricIncrement x y t ≤ C*t^q
    unfold symmetricIncrement
    linarith only [H'.trans Ha]

theorem finite_lp_uniformSmooth_dini (ι : Type*) [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp : 1 < p.toReal) :
    UniformSmooth (PiLp p (fun _ : ι => ℝ)) ∧ diniMass (PiLp p (fun _ : ι => ℝ)) < ⊤ := by
  obtain ⟨C,hC,h⟩ := finite_lp_power_modulus ι p hp
  exact uniformSmooth_dini_of_power_modulus hC (lt_min zero_lt_one (sub_pos.mpr hp)) h

end FHKL.MarkovV091
