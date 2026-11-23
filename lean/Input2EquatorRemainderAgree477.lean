import Input2EquatorRemainderPt481
import Input2EquatorCollarPackage470
import Mathlib.Analysis.Normed.Module.FiniteDimension
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946
namespace Input2EquatorRemainderAgree477
noncomputable def pack (f : CValue → CValue)
    (ha : ∀ z w, f (z + w) = f z + f w)
    (hs : ∀ (c : ℂ) z, f (c • z) = c • f z) : CValue →L[ℝ] CValue :=
  (LinearMap.toContinuousLinearMap
    { toFun := f, map_add' := ha, map_smul' := hs : CValue →ₗ[ℂ] CValue }).restrictScalars ℝ

noncomputable def pot (n : Fin 3 → ℝ) (g h p q : ℝ) : CValue →L[ℝ] CValue :=
  pack (Input2ChargeOnePotentialClifford269.complexPot n g h p q)
    (Input2AngularFullActionLinearity336.complexPot_add n g h p q)
    (Input2AngularFullActionLinearity336.complexPot_smul n g h p q)

@[simp] theorem pack_apply (f : CValue → CValue)
    (ha : ∀ z w, f (z + w) = f z + f w)
    (hs : ∀ (c : ℂ) z, f (c • z) = c • f z) (z : CValue) :
    pack f ha hs z = f z := rfl

@[simp] theorem pot_apply (n : Fin 3 → ℝ) (g h p q : ℝ) (z : CValue) :
    pot n g h p q z = Input2ChargeOnePotentialClifford269.complexPot n g h p q z := rfl

noncomputable def regular (χ M : CValue →L[ℝ] CValue) (b : ℝ) : CValue →L[ℝ] CValue :=
  let r := Real.sqrt (1 - b ^ 2)
  let T := Input2MeridianAb443.T
  let P := Input2MovingGamma270.principalCLM
  let Va := pot ![1,0,0] 0 0 0 0
  let Vg := pot ![0,0,0] 1 0 0 0
  let Vp := pot ![0,0,0] 0 1 1 0
  r⁻¹ • T.comp M +
    r⁻¹ • T.comp ((P 0).comp ((P 1).comp χ)) +
    (b * r⁻¹ ^ 2) • T.comp ((P 2).comp ((P 1).comp χ)) +
    r • T.comp ((P 0).comp Va) +
    b • T.comp ((P 0).comp Vg) +
    b • T.comp ((P 2).comp Va) +
    (b ^ 2 * r⁻¹) • T.comp ((P 2).comp Vg) +
    r⁻¹ • T +
    (-b / (1 + r)) • T.comp ((P 0).comp Vp) +
    r⁻¹ • T.comp ((P 2).comp Vg) +
    T.comp ((P 2).comp Vp)

theorem regular_continuous {δ : ℝ} (hδ : δ < 1)
    (χ M : CValue →L[ℝ] CValue) :
    ContinuousOn (regular χ M) (Set.Icc (0 : ℝ) δ) := by
  have hr : ContinuousOn (fun b : ℝ => Real.sqrt (1 - b ^ 2)) (Set.Icc 0 δ) :=
    (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt
  have hi := hr.inv₀ (fun b hb => (Input2EquatorRemainder468.sqrt_pos_on hδ hb).ne')
  have hd : ∀ b ∈ Set.Icc (0 : ℝ) δ, 1 + Real.sqrt (1 - b ^ 2) ≠ 0 := by
    intro b _
    positivity
  have hq := continuousOn_id.neg.div (continuousOn_const.add hr) hd
  unfold regular
  exact ((((((((((hi.smul continuousOn_const).add
    (hi.smul continuousOn_const)).add
    ((continuousOn_id.mul (hi.pow 2)).smul continuousOn_const)).add
    (hr.smul continuousOn_const)).add
    (continuousOn_id.smul continuousOn_const)).add
    (continuousOn_id.smul continuousOn_const)).add
    (((continuousOn_id.pow 2).mul hi).smul continuousOn_const)).add
    (hi.smul continuousOn_const)).add
    (hq.smul continuousOn_const)).add
    (hi.smul continuousOn_const)).add continuousOn_const

theorem bounded_of_regular {δ : ℝ} (hδ : δ < 1)
    (χ M : CValue →L[ℝ] CValue) (R : ℝ → CValue →L[ℝ] CValue)
    (he : ∀ b ∈ Set.Ioc (0 : ℝ) δ, R b = regular χ M b) :
    ContinuousOn R (Set.Ioc (0 : ℝ) δ) ∧
      ∃ K : ℝ, ∀ b ∈ Set.Ioc (0 : ℝ) δ, ‖R b‖ ≤ K := by
  have hc := regular_continuous hδ χ M
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨(hc.mono Set.Ioc_subset_Icc_self).congr he, K, ?_⟩
  intro b hb
  rw [he b hb]
  exact hK b (Set.Ioc_subset_Icc_self hb)

theorem agreement (gc : CValue → CValue)
    (hgadd : ∀ z w : CValue, gc (z + w) = gc z + gc w)
    (hgsmul : ∀ (c : ℂ) (z : CValue), gc (c • z) = c • gc z)
    (κ μ : ℂ)
    (B : ℝ → CValue →L[ℝ] CValue)
    (hBform : ∀ (b : ℝ) (φ : CValue), B b φ =
        -((((Real.sqrt (1 - b ^ 2))⁻¹ : ℝ) : ℂ) •
            (((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)) +
              ((b : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)))) -
          Input2ActualRadialClifford268.radialGamma
            (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
            (Input2ChargeOnePotentialClifford269.complexPot
              (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
              (b⁻¹ + b) (b⁻¹) (Real.sqrt (1 - b ^ 2)) 0 φ) - φ)
    (α0 : CValue →L[ℝ] CValue)
    (hα0 : ∀ z : CValue, α0 z =
      Input2ActualRadialClifford268.radialGamma (![0, 0, 1] : Fin 3 → ℝ)
        (Input2ChargeOnePotentialClifford269.complexPot (![0, 0, 0] : Fin 3 → ℝ) 1 1 1 0 z))
    (R : ℝ → CValue →L[ℝ] CValue)
    (hRform : ∀ (b : ℝ) (z : CValue), R b z =
      (Real.sqrt (1 - b ^ 2))⁻¹ • Input2MeridianAb443.T (μ • z - B b z) - (1 / b) • α0 z)
    (b : ℝ) (hb : b ∈ Set.Ioo (0 : ℝ) 1) :
    R b = regular (pack gc hgadd hgsmul - κ • ContinuousLinearMap.id ℝ CValue)
      (μ • ContinuousLinearMap.id ℝ CValue) b := by
  apply ContinuousLinearMap.ext
  intro z
  have h := Input2EquatorRemainderPt481.equator_remainder_pointwise
    gc hgadd hgsmul κ μ B hBform α0 hα0 R hRform b hb z
  simpa only [regular, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, pack_apply, pot_apply] using h

theorem equator_remainder_bounded (gc : CValue → CValue)
    (hgadd : ∀ z w : CValue, gc (z + w) = gc z + gc w)
    (hgsmul : ∀ (c : ℂ) (z : CValue), gc (c • z) = c • gc z)
    (κ μ : ℂ)
    (B : ℝ → CValue →L[ℝ] CValue)
    (hBform : ∀ (b : ℝ) (φ : CValue), B b φ =
        -((((Real.sqrt (1 - b ^ 2))⁻¹ : ℝ) : ℂ) •
            (((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)) +
              ((b : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - κ • φ)))) -
          Input2ActualRadialClifford268.radialGamma
            (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
            (Input2ChargeOnePotentialClifford269.complexPot
              (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
              (b⁻¹ + b) (b⁻¹) (Real.sqrt (1 - b ^ 2)) 0 φ) - φ)
    (α0 : CValue →L[ℝ] CValue)
    (hα0 : ∀ z : CValue, α0 z =
      Input2ActualRadialClifford268.radialGamma (![0, 0, 1] : Fin 3 → ℝ)
        (Input2ChargeOnePotentialClifford269.complexPot (![0, 0, 0] : Fin 3 → ℝ) 1 1 1 0 z))
    (R : ℝ → CValue →L[ℝ] CValue)
    (hRform : ∀ (b : ℝ) (z : CValue), R b z =
      (Real.sqrt (1 - b ^ 2))⁻¹ • Input2MeridianAb443.T (μ • z - B b z) - (1 / b) • α0 z)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1) :
    ContinuousOn R (Set.Ioc (0 : ℝ) δ) ∧
      ∃ K : ℝ, ∀ b ∈ Set.Ioc (0 : ℝ) δ, ‖R b‖ ≤ K := by
  apply bounded_of_regular hδ1
    (pack gc hgadd hgsmul - κ • ContinuousLinearMap.id ℝ CValue)
    (μ • ContinuousLinearMap.id ℝ CValue) R
  intro b hb
  exact agreement gc hgadd hgsmul κ μ B hBform α0 hα0 R hRform b
    ⟨hb.1, lt_of_le_of_lt hb.2 hδ1⟩

end Input2EquatorRemainderAgree477
