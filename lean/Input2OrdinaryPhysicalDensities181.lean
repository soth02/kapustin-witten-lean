import Input2OrdinaryAdjointCurrent172
import Mathlib.MeasureTheory.Function.L1Space.Integrable
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped Topology ContDiff ENNReal InnerProductSpace ComplexInnerProductSpace
namespace Input2OrdinaryPhysicalDensities181

theorem measurable_B (d : KWTargetApproximation.Data) :
    Measurable (fun x : X3 =>
      KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]) := by
  have h : (fun x : X3 => KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]) =
      fun x : X3 =>
        Real.sqrt ((x 0 ^ 2 - x 1 ^ 2 - d.a ^ 2) ^ 2 + (2 * x 0 * x 1) ^ 2) := by
    funext x
    exact Input2OrdinaryPhaseRegularity142.B_spatial d x
  rw [h]
  exact (Continuous.sqrt (((((continuous_apply (0 : Fin 3)).pow 2).sub
    ((continuous_apply (1 : Fin 3)).pow 2)).sub continuous_const).pow 2 |>.add
    (((continuous_const.mul (continuous_apply (0 : Fin 3))).mul
      (continuous_apply (1 : Fin 3))).pow 2))).measurable

theorem measurable_c (d : KWTargetApproximation.Data) :
    Measurable (fun x : X3 =>
      KWTargetApproximation.Pr d ![0, x 0, x 1, 0] /
        KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]) := by
  have h : (fun x : X3 =>
      KWTargetApproximation.Pr d ![0, x 0, x 1, 0] /
        KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]) =
      fun x : X3 =>
        (x 0 ^ 2 - x 1 ^ 2 - d.a ^ 2) /
          KWTargetApproximation.boundaryModulus d ![0, x 0, x 1] := by
    funext x
    rw [Input2OrdinaryPhaseRegularity142.Pr_spatial d x]
  rw [h]
  exact ((((continuous_apply (0 : Fin 3)).pow 2).sub
    ((continuous_apply (1 : Fin 3)).pow 2)).sub continuous_const).measurable.div
    (measurable_B d)

theorem measurable_s (d : KWTargetApproximation.Data) :
    Measurable (fun x : X3 =>
      KWTargetApproximation.Pi d ![0, x 0, x 1, 0] /
        KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]) := by
  have h : (fun x : X3 =>
      KWTargetApproximation.Pi d ![0, x 0, x 1, 0] /
        KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]) =
      fun x : X3 =>
        (2 * x 0 * x 1) /
          KWTargetApproximation.boundaryModulus d ![0, x 0, x 1] := by
    funext x
    rw [Input2OrdinaryPhaseRegularity142.Pi_spatial d x]
  rw [h]
  exact ((continuous_const.mul (continuous_apply (0 : Fin 3))).mul
    (continuous_apply (1 : Fin 3))).measurable.div (measurable_B d)

theorem aestronglyMeasurable_Rc
    {a b : X3 → ℝ} {u0 : X3 → CValue}
    (ha : Measurable a) (hb : Measurable b)
    (hu0 : AEStronglyMeasurable u0 muX) :
    AEStronglyMeasurable
      (fun x : X3 => Input2OrdinaryPhaseAlgebra139.Rc (a x) (b x) (u0 x)) muX := by
  have h00 : AEStronglyMeasurable
      (fun x : X3 => Input2OrdinaryPhaseAlgebra139.Rc 0 0 (u0 x)) muX :=
    (Input2OrdinaryActionConjugation143.RcL 0 0).continuous.comp_aestronglyMeasurable hu0
  have h10 : AEStronglyMeasurable
      (fun x : X3 => Input2OrdinaryPhaseAlgebra139.Rc 1 0 (u0 x)) muX :=
    (Input2OrdinaryActionConjugation143.RcL 1 0).continuous.comp_aestronglyMeasurable hu0
  have h01 : AEStronglyMeasurable
      (fun x : X3 => Input2OrdinaryPhaseAlgebra139.Rc 0 1 (u0 x)) muX :=
    (Input2OrdinaryActionConjugation143.RcL 0 1).continuous.comp_aestronglyMeasurable hu0
  have heq : (fun x : X3 => Input2OrdinaryPhaseAlgebra139.Rc (a x) (b x) (u0 x)) =
      fun x : X3 =>
        Input2OrdinaryPhaseAlgebra139.Rc 0 0 (u0 x) +
          a x • (Input2OrdinaryPhaseAlgebra139.Rc 1 0 (u0 x) -
            Input2OrdinaryPhaseAlgebra139.Rc 0 0 (u0 x)) +
          b x • (Input2OrdinaryPhaseAlgebra139.Rc 0 1 (u0 x) -
            Input2OrdinaryPhaseAlgebra139.Rc 0 0 (u0 x)) := by
    funext x
    exact Input2OrdinaryActionConjugation143.Rc_affine (a x) (b x) (u0 x)
  rw [heq]
  exact (h00.add (ha.aestronglyMeasurable.smul (h10.sub h00))).add
    (hb.aestronglyMeasurable.smul (h01.sub h00))

theorem betaC_norm (z : CValue) :
    ‖Input2OrdinaryModelCurrent141.betaC z‖ = ‖z‖ := by
  have h : ⟪Input2OrdinaryModelCurrent141.betaC z,
      Input2OrdinaryModelCurrent141.betaC z⟫_ℂ = ⟪z, z⟫_ℂ := by
    rw [Input2OrdinaryModelCurrent141.beta_herm,
      Input2OrdinaryModelCurrent141.beta_sq]
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ) (Input2OrdinaryModelCurrent141.betaC z),
    norm_eq_sqrt_re_inner (𝕜 := ℂ) z, h]

theorem abs_re_inner_betaC_le (z : CValue) :
    |(⟪Input2OrdinaryModelCurrent141.betaC z, z⟫_ℂ).re| ≤ ‖z‖ ^ 2 := by
  calc
    |(⟪Input2OrdinaryModelCurrent141.betaC z, z⟫_ℂ).re|
      ≤ ‖⟪Input2OrdinaryModelCurrent141.betaC z, z⟫_ℂ‖ :=
        Complex.abs_re_le_norm _
    _ ≤ ‖Input2OrdinaryModelCurrent141.betaC z‖ * ‖z‖ :=
        norm_inner_le_norm _ _
    _ = ‖z‖ ^ 2 := by rw [betaC_norm, sq]

theorem continuous_re_inner_betaC :
    Continuous (fun z : CValue =>
      (⟪Input2OrdinaryModelCurrent141.betaC z, z⟫_ℂ).re) := by
  have hbeta : Continuous Input2OrdinaryModelCurrent141.betaC :=
    Input2OrdinaryCurrentWeak147.continuous_of_herm
      Input2OrdinaryModelCurrent141.beta_herm
  exact Complex.continuous_re.comp
    (Continuous.inner (𝕜 := ℂ) hbeta continuous_id)

theorem ordinary_physical_densities
  (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
  (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
  (K : Set X3) (hK : IsCompact K)
  (hB : ∀ x ∈ K,
    0 < KWTargetApproximation.boundaryModulus d ![0, x 0, x 1])
  (hu : ∀ᵐ x ∂muX, x ∉ K →
    ((u : Carrier muX) : X3 → CValue) x = 0) :
  let B : X3 → ℝ := fun x =>
    KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]
  let c : X3 → ℝ := fun x =>
    KWTargetApproximation.Pr d ![0, x 0, x 1, 0] / B x
  let s : X3 → ℝ := fun x =>
    KWTargetApproximation.Pi d ![0, x 0, x 1, 0] / B x
  let Ri : X3 → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (-(s x))
  let u0 : X3 → CValue := ((u : Carrier muX) : X3 → CValue)
  let g0 : X3 → CValue :=
    ((LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX) : X3 → CValue)
  let w : X3 → CValue := fun x => Ri x (u0 x)
  let m : X3 → ℝ := fun x => ‖u0 x‖ ^ 2
  let q : X3 → ℝ := fun x =>
    (⟪Input2OrdinaryModelCurrent141.betaC (w x), w x⟫_ℂ).re
  let b : X3 → ℝ := fun x => 2 * ‖g0 x‖ * ‖u0 x‖
  MemLp w 2 muX ∧
    (∀ᵐ x ∂muX, ‖w x‖ = ‖u0 x‖) ∧
    (∀ᵐ x ∂muX, x ∉ K → w x = 0) ∧
    Integrable m muX ∧ Integrable q muX ∧ Integrable b muX ∧
    (∀ x : X3, 0 ≤ m x ∧ 0 ≤ b x) ∧
    (∀ᵐ x ∂muX, |q x| ≤ m x) := by
  intro B c s Ri u0 g0 w m q b
  have _ := hK
  have hu0 : MemLp u0 2 muX := Lp.memLp (u : Carrier muX)
  have hg0 : MemLp g0 2 muX :=
    Lp.memLp (LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX)
  have hw_aesm : AEStronglyMeasurable w muX :=
    aestronglyMeasurable_Rc (measurable_c d) (measurable_s d).neg hu0.1
  have hw_zero : ∀ᵐ x ∂muX, x ∉ K → w x = 0 := by
    filter_upwards [hu] with x hx hxK
    dsimp only [w, Ri, u0]
    rw [hx hxK, Input2OrdinaryActionConjugation143.Rc_zero]
  have hw_norm : ∀ᵐ x ∂muX, ‖w x‖ = ‖u0 x‖ := by
    filter_upwards [hu] with x hx
    by_cases hxK : x ∈ K
    · have hcs : c x ^ 2 + (-(s x)) ^ 2 = 1 := by
        rw [neg_sq]
        exact ((Input2OrdinaryPhaseRegularity142.ordinary_phase_regularity d).1
          x (hB x hxK)).2.2.1
      exact Input2OrdinaryPhaseAlgebra139.norm_R (c x) (-(s x)) hcs (u0 x)
    · dsimp only [w, Ri, u0]
      rw [hx hxK, Input2OrdinaryActionConjugation143.Rc_zero]
  have hw_mem : MemLp w 2 muX :=
    hu0.of_le hw_aesm (hw_norm.mono fun x hx => hx.le)
  have hm_int : Integrable m muX := by
    have hmul : Integrable (fun x : X3 => ‖u0 x‖ * ‖u0 x‖) muX :=
      hu0.norm.integrable_mul hu0.norm
    exact hmul.congr (Filter.Eventually.of_forall fun x => by dsimp only [m]; ring)
  have hb_int : Integrable b muX := by
    have hmul : Integrable (fun x : X3 => ‖g0 x‖ * ‖u0 x‖) muX :=
      hg0.norm.integrable_mul hu0.norm
    exact (hmul.const_mul 2).congr
      (Filter.Eventually.of_forall fun x => by dsimp only [b]; ring)
  have hqm : ∀ᵐ x ∂muX, |q x| ≤ m x := by
    filter_upwards [hw_norm] with x hx
    exact (abs_re_inner_betaC_le (w x)).trans_eq (by dsimp only [m]; rw [hx])
  have hq_aesm : AEStronglyMeasurable q muX :=
    continuous_re_inner_betaC.comp_aestronglyMeasurable hw_aesm
  have hq_int : Integrable q muX :=
    hm_int.mono' hq_aesm (hqm.mono fun x hx => by rwa [Real.norm_eq_abs])
  have hmb_nonneg : ∀ x : X3, 0 ≤ m x ∧ 0 ≤ b x := fun x =>
    ⟨sq_nonneg ‖u0 x‖,
      mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg (g0 x))) (norm_nonneg (u0 x))⟩
  exact ⟨hw_mem, hw_norm, hw_zero, hm_int, hq_int, hb_int, hmb_nonneg, hqm⟩

end Input2OrdinaryPhysicalDensities181
