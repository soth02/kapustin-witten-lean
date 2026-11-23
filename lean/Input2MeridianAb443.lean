import Input2MovingGamma270

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946
open scoped InnerProductSpace

namespace Input2MeridianAb443

noncomputable def T : CValue →L[ℝ] CValue :=
  (Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)

theorem principal_norm (j : Fin 3) (v : CValue) :
    ‖KWPairPrincipal314.principal j v‖ = ‖v‖ := by
  have h := Input2ActualRadialClifford268.radialGamma_norm_sq
    (fun k => if k = j then 1 else 0) v
  simp [Input2ActualRadialClifford268.radialGamma] at h
  nlinarith [norm_nonneg (KWPairPrincipal314.principal j v), norm_nonneg v]

theorem T_norm : ‖T‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  change ‖KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 v)‖ ≤ 1 * ‖v‖
  rw [principal_norm, principal_norm, one_mul]

theorem T_skew (x y : CValue) : ⟪T x, y⟫_ℂ = -⟪x, T y⟫_ℂ := by
  have h := Input2ActualRadialClifford268.principal_anticomm 2 0 y
  simp only [show (2 : Fin 3) ≠ 0 by decide, if_false] at h
  have hh := eq_neg_of_add_eq_zero_left h
  change ⟪KWPairPrincipal314.principal 0 (KWPairPrincipal314.principal 2 x), y⟫_ℂ = _
  rw [KWPairPrincipal314.principal_skew, KWPairPrincipal314.principal_skew, neg_neg, hh,
    inner_neg_right]
  rfl

theorem smul_T_skew (r : ℝ) (x y : CValue) :
    ⟪(r • T) x, y⟫_ℂ = -⟪x, (r • T) y⟫_ℂ := by
  simp only [ContinuousLinearMap.smul_apply, inner_smul_left_eq_smul, inner_smul_right_eq_smul]
  rw [T_skew]
  simp

theorem meridian_ab (A A' : ℝ → CValue →L[ℝ] CValue)
    (hAeq : ∀ b : ℝ, A b = (-(Real.sqrt (1 - b ^ 2))) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2)))
    (hAdeq : ∀ b : ℝ, A' b = (b / Real.sqrt (1 - b ^ 2)) •
      ((Input2MovingGamma270.principalCLM 0).comp (Input2MovingGamma270.principalCLM 2))) :
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, ‖A b‖ ≤ 1 * Real.sqrt (1 - b ^ 2)) ∧
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : CValue, ⟪A b x, y⟫_ℂ = -⟪x, A b y⟫_ℂ) ∧
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (A' b) b) ∧
    (∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ x y : CValue, ⟪A' b x, y⟫_ℂ = -⟪x, A' b y⟫_ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb
    rw [hAeq]
    change ‖(-Real.sqrt (1 - b ^ 2)) • T‖ ≤ _
    rw [_root_.norm_smul (-Real.sqrt (1 - b ^ 2)) T, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [T_norm, Real.sqrt_nonneg (1 - b ^ 2)]
  · intro b hb x y
    rw [hAeq]
    exact smul_T_skew _ x y
  · intro b hb
    have hp : 0 < 1 - b ^ 2 := by nlinarith [hb.1, hb.2]
    have hs := (((hasDerivAt_id b).pow 2).const_sub 1).sqrt (ne_of_gt hp)
    have hd : HasDerivAt (fun t : ℝ => -Real.sqrt (1 - t ^ 2))
        (b / Real.sqrt (1 - b ^ 2)) b := by
      convert hs.neg using 1 <;> simp only [id_eq] <;> ring
    have he : A = fun t => (-Real.sqrt (1 - t ^ 2)) • T := funext hAeq
    rw [he, hAdeq]
    exact hd.smul_const T
  · intro b hb x y
    rw [hAdeq]
    exact smul_T_skew _ x y

end Input2MeridianAb443
