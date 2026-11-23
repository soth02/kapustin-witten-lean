import Input2MeridianAb443

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946

namespace Input2MeridianInverse459

open Input2MovingGamma270 Input2MeridianAb443

theorem principal_sq (j : Fin 3) (z : CValue) :
    principalCLM j (principalCLM j z) = -z := by
  have h := Input2ActualRadialClifford268.principal_anticomm j j z
  rw [if_pos rfl] at h
  apply PiLp.ext
  intro a
  have ha := congrArg (fun v : CValue => v a) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha
  change KWPairPrincipal314.principal j (KWPairPrincipal314.principal j z) a = -(z a)
  linear_combination ha / 2

theorem T_sq (z : CValue) : T (T z) = -z := by
  have h := Input2ActualRadialClifford268.principal_anticomm 2 0 (principalCLM 2 z)
  simp only [show (2 : Fin 3) ≠ 0 by decide, if_false] at h
  have hs : principalCLM 2 (principalCLM 0 (principalCLM 2 z)) =
      -principalCLM 0 (principalCLM 2 (principalCLM 2 z)) :=
    eq_neg_of_add_eq_zero_left h
  change principalCLM 0 (principalCLM 2 (principalCLM 0 (principalCLM 2 z))) = -z
  rw [hs]
  simp only [map_neg, principal_sq, neg_neg]

theorem radius_pos (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.sqrt (1 - b ^ 2) := by
  apply Real.sqrt_pos.2
  nlinarith [hb.1, hb.2]


theorem meridian_inverse_package (A A' Ainv Ainv' : ℝ → CValue →L[ℝ] CValue)
    (hAeq : ∀ b : ℝ, A b = (-(Real.sqrt (1 - b ^ 2))) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hAdeq : ∀ b : ℝ, A' b = (b / Real.sqrt (1 - b ^ 2)) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hAinveq : ∀ b : ℝ, Ainv b = (Real.sqrt (1 - b ^ 2))⁻¹ •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hAinv'eq : ∀ b : ℝ, Ainv' b = (b / Real.sqrt (1 - b ^ 2) ^ 3) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2))) :
    ContinuousOn A (Set.Ioo (0 : ℝ) 1) ∧
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue, Ainv b (A b z) = z) ∧
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue, A b (Ainv b z) = z) ∧
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt Ainv (Ainv' b) b) ∧
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ z : CValue, Ainv' b z = -Ainv b (A' b (Ainv b z))) := by
  let T := Input2MeridianAb443.T
  have hT (z : CValue) : T (T z) = -z := T_sq z
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have he : A = fun t => (-Real.sqrt (1 - t ^ 2)) • T := funext hAeq
    rw [he]
    exact (((Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.pow 2))).neg).smul
      continuous_const).continuousOn
  · intro b hb z
    have hr := ne_of_gt (radius_pos b hb)
    rw [hAeq, hAinveq]
    change ((Real.sqrt (1-b^2))⁻¹ • T) (((-Real.sqrt (1-b^2)) • T) z) = z
    simp only [ContinuousLinearMap.smul_apply, map_smul, hT, smul_neg, smul_smul]
    simp [hr]
  · intro b hb z
    have hr := ne_of_gt (radius_pos b hb)
    rw [hAeq, hAinveq]
    change ((-Real.sqrt (1-b^2)) • T) (((Real.sqrt (1-b^2))⁻¹ • T) z) = z
    simp only [ContinuousLinearMap.smul_apply, map_smul, hT, smul_neg, smul_smul]
    simp [hr]
  · intro b hb
    have hp : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
    have hr := ne_of_gt (radius_pos b hb)
    have hs := (((hasDerivAt_id b).pow 2).const_sub 1).sqrt (ne_of_gt hp)
    have hd : HasDerivAt (fun t : ℝ => (Real.sqrt (1 - t ^ 2))⁻¹)
        (b / Real.sqrt (1 - b ^ 2) ^ 3) b := by
      convert hs.inv hr using 1 <;> simp only [id_eq]
      field_simp [hr]
      <;> linear_combination -(2 * b * Real.sqrt (1 - b ^ 2)) * (Real.sq_sqrt hp.le)
    have he : Ainv = fun t => (Real.sqrt (1 - t ^ 2))⁻¹ • T := funext hAinveq
    rw [he, hAinv'eq]
    exact hd.smul_const T
  · intro b hb z
    have hr := ne_of_gt (radius_pos b hb)
    rw [hAinv'eq, hAinveq, hAdeq]
    change ((b / Real.sqrt (1-b^2)^3) • T) z =
      -(((Real.sqrt (1-b^2))⁻¹ • T) (((b / Real.sqrt (1-b^2)) • T)
        (((Real.sqrt (1-b^2))⁻¹ • T) z)))
    simp only [ContinuousLinearMap.smul_apply, map_smul, hT, map_neg, smul_neg,
      neg_neg, smul_smul]
    congr 1
    field_simp [hr]
    <;> ring
    <;> simp

end Input2MeridianInverse459
