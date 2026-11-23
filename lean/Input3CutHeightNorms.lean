import Input3ZeroWeightNormTransport

open KWTargetPerturbation KWMW268 KWFmu370 KWFprime255 KWFprime257 KWFprimeLimit261
set_option autoImplicit false
noncomputable section
namespace Input3NormTransport

/-- The original height-scaled increment test restricted to the closed height-three cut. -/
def CutHeightBound (k : ℕ) (C : ℝ) (F : Point → St) : Prop :=
    (∀ p ∈ Q0box k, p 3 ≤ 3 → ‖F p‖ ≤ C) ∧
    ∀ p ∈ Q0box k, p 3 ≤ 3 → ∀ q ∈ Q0box k, q 3 ≤ 3 → dist p q ≤ p 3/2 →
      ‖F p-F q‖ ≤ C*(dist p q/p 3)^(1/3:ℝ)

theorem lid_compare {y : ℝ} (hy : 0<y) (h3 : y≤3) : y ≤ 3*rS y := by
  by_cases h : y≤2
  · rw [rS_lo h]; linarith
  · have h' : y/3 ≤ 4-y := by linarith
    have a := Real.smoothTransition.nonneg (y-2)
    have b := Real.smoothTransition.le_one (y-2)
    unfold rS
    nlinarith only [mul_nonneg (sub_nonneg.mpr b) hy.le,mul_le_mul_of_nonneg_left h' a]

theorem to_cut {k : ℕ} {C : ℝ} {F : Point → St} (hC : 0≤C) (h : C0Bound k (1/3) C F) :
    CutHeightBound k (12*C) F := by
  refine ⟨fun p hp _ => (h.1 p hp).trans (by linarith),?_⟩
  intro p hp hp3 q hq _ hd
  let y := p 3
  let d := dist p q
  let t := d/y
  have hy : 0<y := hp.2.1
  have hr : 0<rS y := rS_pos hp.2.1 hp.2.2
  have hr3 := lid_compare hy hp3
  have ht : 0 ≤ t := div_nonneg dist_nonneg hy.le
  have ht1 : t ≤ 1 := (div_le_one hy).mpr (by change d ≤ y/2 at hd; linarith)
  have hα : t ≤ t^(1/3:ℝ) := by
    simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_ge' ht ht1 (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (1/3:ℝ) ≤ 1))
  by_cases hsmall : d≤rS y/2
  · have hdt : d/rS y ≤ 3*t := by
      dsimp only [t]
      rw [show 3*(d/y)=3*d/y by ring]
      exact (div_le_div_iff₀ hr hy).mpr (by nlinarith only [mul_le_mul_of_nonneg_left hr3 (show 0≤d from dist_nonneg)])
    have h3 : (3:ℝ)^(1/3:ℝ) ≤ 3 := by
      simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤3) (by norm_num : (1/3:ℝ)≤1))
    have he := Real.rpow_le_rpow (div_nonneg dist_nonneg hr.le) hdt (by norm_num : (0:ℝ)≤1/3)
    rw [Real.mul_rpow (by norm_num) ht] at he
    apply (h.2 p hp q hq hsmall).trans
    change C*(d/rS y)^(1/3:ℝ) ≤ 12*C*t^(1/3:ℝ)
    have hpow : 0 ≤ t^(1/3:ℝ) := Real.rpow_nonneg ht _
    nlinarith only [mul_le_mul_of_nonneg_left he hC,
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hpow) hC,mul_nonneg hC hpow]
  · have hlarge : 1 ≤ 6*t := by
      dsimp [t]; rw [show 6*(d/y)=6*d/y by ring]
      apply (le_div_iff₀ hy).mpr
      linarith only [lt_of_not_ge hsmall,hr3]
    have hv := (norm_sub_le ..).trans (add_le_add (h.1 p hp) (h.1 q hq))
    apply hv.trans
    change C+C ≤ 12*C*t^(1/3:ℝ)
    nlinarith only [mul_le_mul_of_nonneg_left hlarge hC,mul_le_mul_of_nonneg_left hα hC]

theorem derivative_cut {L C : ℝ} (hL : 0≤L) (hC : 0≤C)
    (hLip : ∀ y ∈ Set.Icc (0:ℝ) 4, ∀ z ∈ Set.Icc (0:ℝ) 4, |psi y-psi z| ≤ L*|y-z|)
    {k : ℕ} {F : Point → St} (h : C0Bound k (1/3) C F) :
    CutHeightBound k ((36+27*L)*C) (fun p => (psi (p 3))⁻¹ • F p) := by
  have pinv (p : Point) (hp : p∈Q0box k) (h3 : p 3≤3) : 0 < psi (p 3) ∧ (psi (p 3))⁻¹ ≤ 3 := by
    obtain ⟨hh,_⟩ := psi_pos_le hp.2.1 hp.2.2
    refine ⟨hh,?_⟩
    rw [←one_div]; apply (div_le_iff₀ hh).mpr
    rw [←rS_div_eq_psi hp.2.1,←mul_assoc,←div_eq_mul_inv]
    exact (le_div_iff₀ hp.2.1).mpr (by linarith [lid_compare hp.2.1 h3])
  refine ⟨?_,?_⟩
  · intro p hp h3
    dsimp only; rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (pinv p hp h3).1.le)]
    exact (mul_le_mul (pinv p hp h3).2 (h.1 p hp) (norm_nonneg _) (by norm_num)).trans (by nlinarith [mul_nonneg hC hL])
  · intro p hp hp3 q hq hq3 hd
    let U := psi (p 3)
    let V := psi (q 3)
    have hU := pinv p hp hp3
    have hV := pinv q hq hq3
    have hcoord : |p 3-q 3| ≤ dist p q := by simpa only [Real.dist_eq] using dist_le_pi_dist p q 3
    have hvar := (hLip _ ⟨hp.2.1.le,hp.2.2.le⟩ _ ⟨hq.2.1.le,hq.2.2.le⟩).trans (mul_le_mul_of_nonneg_left hcoord hL)
    have hinv : |U⁻¹-V⁻¹| ≤ 9*L*dist p q := by
      rw [show U⁻¹-V⁻¹=U⁻¹*V⁻¹*(V-U) by field_simp [show U≠0 from hU.1.ne',show V≠0 from hV.1.ne'],
        abs_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr hU.1.le),abs_of_nonneg (inv_nonneg.mpr hV.1.le),abs_sub_comm]
      have h9 := mul_le_mul hU.2 hV.2 (inv_nonneg.mpr hV.1.le) (by norm_num : (0:ℝ)≤3)
      exact (mul_le_mul h9 hvar (abs_nonneg _) (by norm_num)).trans_eq (by ring)
    let t := dist p q/p 3
    have ht : 0≤t := div_nonneg dist_nonneg hp.2.1.le
    have ht1 : t≤1 := (div_le_one hp.2.1).mpr (by linarith [hp.2.1])
    have hα := Real.rpow_le_rpow_of_exponent_ge' ht ht1 (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1/3:ℝ)≤1)
    rw [Real.rpow_one] at hα
    have hd' : dist p q ≤ 3*t^(1/3:ℝ) := by
      calc
        _ = (p 3)*t := by dsimp [t]; field_simp [hp.2.1.ne']
        _ ≤ 3*t := mul_le_mul_of_nonneg_right hp3 ht
        _ ≤ _ := by linarith
    have hi := (to_cut hC h).2 p hp hp3 q hq hq3 hd
    have eq : U⁻¹ • F p - V⁻¹ • F q = U⁻¹ • (F p-F q)+(U⁻¹-V⁻¹) • F q := by rw [smul_sub,sub_smul]; abel
    change ‖U⁻¹ • F p - V⁻¹ • F q‖ ≤ _
    rw [eq]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hU.1.le)]
    refine (add_le_add (mul_le_mul hU.2 hi (norm_nonneg _) (by norm_num))
      (mul_le_mul hinv (h.1 q hq) (norm_nonneg _) (by positivity))).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd' (show 0≤9*L by positivity)) hC]

end Input3NormTransport
