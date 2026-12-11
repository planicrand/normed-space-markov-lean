import FHKLCotSharpFinite
import FHKLAnalytic

open Finset Complex FHKL
open scoped BigOperators
noncomputable section
namespace FHKL.MarkovV091

def witnessCoeff (d j : ℕ) : ℂ := (1-RootWitness.zeta d^j)⁻¹
def witnessPowerSum (d m : ℕ) : ℂ := ∑ j ∈ Icc 1 d, witnessCoeff d j ^ m
def witnessSqSum (d : ℕ) : ℝ := ∑ j ∈ Icc 1 d, ‖witnessCoeff d j‖^2

private theorem angle_between {d j : ℕ} (hj : j ∈ Icc 1 d) :
    0 < RootWitness.angle d j ∧ RootWitness.angle d j ≤ Real.pi/2 := by
  have hj0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by have h := (mem_Icc.mp hj).1; omega)
  have hjd : (j:ℝ) ≤ d := by exact_mod_cast (mem_Icc.mp hj).2
  unfold RootWitness.angle
  constructor
  · positivity
  · apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hjd Real.pi_pos.le,Real.pi_pos]

theorem witnessCoeff_data {d j : ℕ} (hj : j ∈ Icc 1 d) :
    (witnessCoeff d j).re = 1/2 ∧
    (witnessCoeff d j).im = Real.cot (RootWitness.angle d j)/2 ∧
    ‖witnessCoeff d j‖ = 1/(2*Real.sin (RootWitness.angle d j)) := by
  let θ := RootWitness.angle d j
  obtain ⟨hθ,hθ'⟩ := angle_between hj
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ (by linarith [Real.pi_pos])
  have hZ : RootWitness.zeta d^j = Complex.exp ((((2*θ:ℝ)):ℂ)*Complex.I) := by
    rw [RootWitness.zeta,← Complex.exp_nat_mul]
    congr 1
    unfold θ RootWitness.angle
    push_cast
    ring
  have hNr : Complex.normSq (1-RootWitness.zeta d^j) = 4*(Real.sin θ)^2 := by
    rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
      hZ,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,Real.cos_two_mul,Real.sin_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq θ,congrArg (fun x : ℝ => x*(Real.sin θ)^2) (Real.sin_sq_add_cos_sq θ)]
  refine ⟨?_,?_,?_⟩
  · unfold witnessCoeff
    rw [Complex.inv_re,Complex.sub_re,Complex.one_re,hNr,hZ,Complex.exp_ofReal_mul_I_re,Real.cos_two_mul]
    field_simp [hs.ne']
    nlinarith [Real.sin_sq_add_cos_sq θ]
  · unfold witnessCoeff
    rw [Complex.inv_im,Complex.sub_im,Complex.one_im,zero_sub,neg_neg,hNr,hZ,
      Complex.exp_ofReal_mul_I_im,Real.sin_two_mul,Real.cot_eq_cos_div_sin]
    change _ = (Real.cos θ / Real.sin θ)/2
    field_simp [hs.ne']
    ring
  · unfold witnessCoeff
    rw [norm_inv]
    have h : ‖1-RootWitness.zeta d^j‖ = 2*Real.sin θ := by
      have he := hNr
      rw [Complex.normSq_eq_norm_sq,← show (2*Real.sin θ)^2 = 4*(Real.sin θ)^2 by ring] at he
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) (by norm_num : (2:ℕ) ≠ 0)).mp he
    rw [h,one_div]

private theorem sum_Icc_natural_cast (d : ℕ) :
    ∑ j ∈ Icc 1 d, (j:ℝ) = (d:ℝ)*((d:ℝ)+1)/2 := by
  have he : Icc 1 d = Ico 1 (d+1) := by
    ext j
    simp only [mem_Icc,mem_Ico]
    omega
  rw [he,sum_Ico_eq_sum_range,Nat.add_sub_cancel,show (fun j : ℕ => ((1+j:ℕ):ℝ)) =
    (fun j : ℕ => (1:ℝ)+(j:ℝ)) by funext j; push_cast; ring, sum_add_distrib,sum_const,
    card_range,nsmul_eq_mul,mul_one]
  have hn := Finset.sum_range_id_mul_two d
  by_cases h0 : d = 0
  · simp [h0]
  · have hd : 1 ≤ d := by omega
    have hn' := congrArg (fun k : ℕ => (k:ℝ)) hn
    push_cast [Nat.cast_sub hd] at hn'
    linarith only [hn']

theorem witnessPowerSum_one_im (d : ℕ) :
    (witnessPowerSum d 1).im = (RootWitness.P d).derivative.eval 1 := by
  unfold witnessPowerSum
  change Complex.imAddGroupHom (∑ j ∈ Icc 1 d, witnessCoeff d j ^ 1) = _
  rw [map_sum]
  rw [RootWitness.P_derivative]
  apply sum_congr rfl
  intro j hj
  simpa [RootWitness.angle,Real.cot_eq_cos_div_sin] using (witnessCoeff_data hj).2.1

theorem finite_root_slope_lower {d : ℕ} (hd : 2 ≤ d) :
    scale d/Real.pi ≤ (RootWitness.P d).derivative.eval 1 := by
  let m := mesh d
  let n : ℝ := d
  have hn : 2 ≤ n := by dsimp [n]; exact_mod_cast hd
  have hmp : 0 < m := mesh_pos d
  have hrem : cotRemainderSum d ≥
      -(4*m^2/Real.pi^2)*(n*(n+1)/2) := by
    unfold cotRemainderSum
    change _ ≤ m*∑ j ∈ Icc 1 d, cotRemainder (m*(j:ℝ))
    have hi (j : ℕ) (hj : j ∈ Icc 1 d) :
        -(4*m/Real.pi^2)*(j:ℝ) ≤ cotRemainder (m*(j:ℝ)) := by
      have h := cotRemainder_linear_lower (angle_between hj).1 (angle_between hj).2
      have he : m*(j:ℝ) = RootWitness.angle d j := by unfold m mesh RootWitness.angle; ring
      rw [← he] at h
      convert h using 1; ring
    have h := mul_le_mul_of_nonneg_left (sum_le_sum hi) hmp.le
    rw [← Finset.mul_sum, sum_Icc_natural_cast] at h
    dsimp [n]
    convert h using 1; ring
  have hμ := root_slope_decomposition d
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  have hH := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' d
  rw [Real.eulerMascheroniSeq',if_neg (by omega : d ≠ 0)] at hH
  have hL : (1/2:ℝ) ≤ Real.log n := by
    have ht := Real.one_sub_inv_le_log_of_pos (by norm_num : 0 < (2:ℝ))
    norm_num at ht
    exact ht.trans (Real.log_le_log (by norm_num) hn)
  have hμ' : 2*m*(RootWitness.P d).derivative.eval 1 ≥ Real.log n + 1/2 -
      (4*m^2/Real.pi^2)*(n*(n+1)/2) := by
    change 2*m*(RootWitness.P d).derivative.eval 1 = _ at hμ
    linarith only [hμ,hH,hγ,hrem]
  have hDen : 0 < 2*n+1 := by linarith
  have hmR : m = Real.pi/(2*n+1) := rfl
  have hsmall : (4*m^2/Real.pi^2)*(n*(n+1)/2) ≤ 1/2 := by
    rw [hmR]
    have he : (4*(Real.pi/(2*n+1))^2/Real.pi^2)*(n*(n+1)/2) =
      2*n*(n+1)/(2*n+1)^2 := by field_simp [Real.pi_ne_zero,hDen.ne']; ring
    rw [he,div_le_iff₀ (sq_pos_of_pos hDen)]
    nlinarith
  have hleft : 2*m*(scale d/Real.pi) ≤ Real.log n := by
    change 2*m*(n*Real.log n/Real.pi) ≤ _
    rw [hmR]
    have he : 2*(Real.pi/(2*n+1))*(n*Real.log n/Real.pi) =
      (2*n/(2*n+1))*Real.log n := by field_simp [Real.pi_ne_zero,hDen.ne']
    rw [he]
    exact (mul_le_mul_of_nonneg_right ((div_le_one hDen).mpr (by linarith))
      (by linarith [hL])).trans_eq (one_mul _)
  exact (mul_le_mul_iff_right₀ (show 0 < 2*m by positivity)).mp (hleft.trans (by linarith only [hμ',hsmall]))


theorem witnessCoeff_norm_upper {d j : ℕ} (hj : j ∈ Icc 1 d) :
    ‖witnessCoeff d j‖ ≤ (2*(d:ℝ)+1)/(4*(j:ℝ)) := by
  obtain ⟨hp,hu⟩ := angle_between hj
  have hsin := Real.sin_pos_of_pos_of_lt_pi hp (by linarith [Real.pi_pos])
  have h := Real.mul_le_sin hp.le hu
  have hjp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by have h := (mem_Icc.mp hj).1; omega)
  have hd : 0 < 2*(d:ℝ)+1 := by positivity
  rw [(witnessCoeff_data hj).2.2]
  apply (div_le_div_iff₀ (mul_pos (by norm_num) hsin) (by positivity)).mpr
  have he : (2/Real.pi)*RootWitness.angle d j = 2*(j:ℝ)/(2*(d:ℝ)+1) := by
    unfold RootWitness.angle
    field_simp [Real.pi_ne_zero,hd.ne']
  rw [he,div_le_iff₀ hd] at h
  nlinarith only [h]

private theorem cot_nonneg_le_reciprocal {x : ℝ} (hx : 0 < x) (hπ : x ≤ Real.pi/2) :
    0 ≤ Real.cot x ∧ Real.cot x ≤ 1/x := by
  have hs : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos x := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hπ⟩
  rw [Real.cot_eq_cos_div_sin]
  refine ⟨div_nonneg hc hs.le,?_⟩
  rcases eq_or_lt_of_le hπ with he | he
  · rw [he,Real.cos_pi_div_two,zero_div]
    positivity
  have hcos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],he⟩
  have ht := Real.le_tan hx.le he
  rw [Real.tan_eq_sin_div_cos,le_div_iff₀ hcos] at ht
  exact (div_le_div_iff₀ hs hx).mpr (by simpa only [one_mul,mul_comm] using ht)

theorem witnessSqSum_bound (d : ℕ) : witnessSqSum d ≤ (d:ℝ)/4+(2*(d:ℝ)+1)^2/24 := by
  let D : ℝ := 2*(d:ℝ)+1
  have hD : 0 < D := by dsimp [D]; positivity
  have hBase : ∑ j ∈ Icc 1 d, (1:ℝ)/(j:ℝ)^2 ≤ Real.pi^2/6 := by
    rw [← hasSum_zeta_two.tsum_eq]
    exact hasSum_zeta_two.summable.sum_le_tsum _ (fun j _ => by positivity)
  have hCoef (j : ℕ) (hj : j ∈ Icc 1 d) :
      ‖witnessCoeff d j‖^2 ≤ 1/4 + (D^2/(4*Real.pi^2))*(1/(j:ℝ)^2) := by
    obtain ⟨hp,hu⟩ := angle_between hj
    obtain ⟨hre,him,_⟩ := witnessCoeff_data hj
    obtain ⟨hn,hle⟩ := cot_nonneg_le_reciprocal hp hu
    have hsq := pow_le_pow_left₀ hn hle 2
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,hre,him]
    have h := add_le_add_left (mul_le_mul_of_nonneg_right hsq (show (0:ℝ) ≤ 1/4 by norm_num)) (1/4)
    refine (show _ ≤ (1/4:ℝ)+(1/RootWitness.angle d j)^2*(1/4) by nlinarith only [h]).trans_eq ?_
    have hjp : (0:ℝ) < j := by exact_mod_cast (show 0 < j by have h := (mem_Icc.mp hj).1; omega)
    unfold RootWitness.angle D
    field_simp [Real.pi_ne_zero,hjp.ne',hD.ne']
  unfold witnessSqSum
  calc
    _ ≤ ∑ j ∈ Icc 1 d, ((1/4:ℝ) + (D^2/(4*Real.pi^2))*(1/(j:ℝ)^2)) := sum_le_sum hCoef
    _ = (d:ℝ)/4+(D^2/(4*Real.pi^2))*∑ j ∈ Icc 1 d, (1:ℝ)/(j:ℝ)^2 := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Nat.card_Icc]
      simp [nsmul_eq_mul,div_eq_mul_inv]
    _ ≤ (d:ℝ)/4+(D^2/(4*Real.pi^2))*(Real.pi^2/6) :=
      add_le_add_left (mul_le_mul_of_nonneg_left hBase (by positivity)) _
    _ = _ := by dsimp [D]; field_simp [Real.pi_ne_zero]; ring

def witnessMax (d : ℕ) : ℝ :=
  (insert 0 ((Icc 1 d).image (fun j => ‖witnessCoeff d j‖))).sup' (by simp) id

theorem paper_explicit_witness_data (d : ℕ) (hd : 2 ≤ d) :
    (witnessPowerSum d 1).re = (d:ℝ)/2 ∧
    (witnessPowerSum d 1).im ≤ ‖witnessPowerSum d 1‖ ∧
    scale d/Real.pi ≤ (witnessPowerSum d 1).im ∧
    witnessMax d ≤ (2*(d:ℝ)+1)/4 ∧ (2*(d:ℝ)+1)/4 ≤ 5*(d:ℝ)/8 ∧
    witnessSqSum d ≤ (d:ℝ)/4+(2*(d:ℝ)+1)^2/24 ∧
      (d:ℝ)/4+(2*(d:ℝ)+1)^2/24 ≤ (d:ℝ)^2/2 := by
  have hdR : (2:ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨?_,Complex.im_le_norm _,?_,?_,by linarith,witnessSqSum_bound d,?_⟩
  · unfold witnessPowerSum
    change Complex.reAddGroupHom (∑ j ∈ Icc 1 d, witnessCoeff d j ^ 1) = _
    rw [map_sum]
    change (∑ j ∈ Icc 1 d, (witnessCoeff d j ^ 1).re) = _
    calc
      _ = ∑ _j ∈ Icc 1 d, (1/2:ℝ) := by
        exact sum_congr rfl fun j hj => by simpa only [pow_one] using (witnessCoeff_data hj).1
      _ = _ := by simp [Nat.card_Icc,nsmul_eq_mul,div_eq_mul_inv]
  · rw [witnessPowerSum_one_im]
    exact finite_root_slope_lower hd
  · unfold witnessMax
    apply Finset.sup'_le
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv
    · change 0 ≤ (2*(d:ℝ)+1)/4
      positivity
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
    have hjR : (1:ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
    exact (witnessCoeff_norm_upper hj).trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*(d:ℝ)+1)
      (by norm_num) (by linarith))
  · nlinarith [sq_nonneg ((d:ℝ)-2)]

end FHKL.MarkovV091
