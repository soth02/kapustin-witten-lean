import Input2TestSideMinus516
import Input2AngularFullActionLinearity336
import Input2CoeffPackage522

set_option autoImplicit false

open KWSzaHtail258 Input2PolarTensorCore946 KWStaticKWAlgebra MeasureTheory
open scoped ContDiff BigOperators

namespace Input2CoeffExist569

/-! COEFF-EXIST (planner unit input2/575/COEFF-EXIST-LEAN).
Concrete construction of a real continuous-linear coefficient family `Bf m b` whose value
at every `φ` is literally the right side of SEP-PROFILE-MINUS's `hBform` at
`κ := ((m : ℤ) : ℂ) * I`.  Linearity comes only from the accepted suppliers:
`Input2CoeffPackage522.gc_linear`, `Input2MovingGamma270.principalCLM` / `principalLinear`,
`Input2AngularFullActionLinearity336.complexPot_add` / `complexPot_smul`. -/

/-- Additivity of the actual principal symbol (accepted972 `principalCLM`, real CLM). -/
theorem principal_add' (j : Fin 3) (z w : CValue) :
    KWPairPrincipal314.principal j (z + w) =
      KWPairPrincipal314.principal j z + KWPairPrincipal314.principal j w :=
  (Input2MovingGamma270.principalCLM j).map_add z w

/-- Complex homogeneity of the actual principal symbol (accepted972 `principalLinear`). -/
theorem principal_smul' (j : Fin 3) (c : ℂ) (z : CValue) :
    KWPairPrincipal314.principal j (c • z) = c • KWPairPrincipal314.principal j z :=
  (Input2MovingGamma270.principalLinear j).map_smul c z

theorem radialGamma_add' (n : Fin 3 → ℝ) (z w : CValue) :
    Input2ActualRadialClifford268.radialGamma n (z + w) =
      Input2ActualRadialClifford268.radialGamma n z +
        Input2ActualRadialClifford268.radialGamma n w := by
  unfold Input2ActualRadialClifford268.radialGamma
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [principal_add', smul_add]

theorem radialGamma_smul' (n : Fin 3 → ℝ) (c : ℂ) (z : CValue) :
    Input2ActualRadialClifford268.radialGamma n (c • z) =
      c • Input2ActualRadialClifford268.radialGamma n z := by
  unfold Input2ActualRadialClifford268.radialGamma
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [principal_smul', smul_comm]

/-- The literal right side of SEP-PROFILE-MINUS's `hBform` (turns/566/CONTRACT.json:45)
at `κ := ((m : ℤ) : ℂ) * Complex.I`, copied verbatim from the frozen skeleton. -/
noncomputable def coeffFormula (gc : CValue → CValue) (m : ℤ) (b : ℝ) (φ : CValue) :
    CValue :=
  -((((Real.sqrt (1 - b ^ 2))⁻¹ : ℝ) : ℂ) •
      (((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) • KWPairPrincipal314.principal 0
          (KWPairPrincipal314.principal 1 (gc φ - (((m : ℤ) : ℂ) * Complex.I) • φ)) +
        ((b : ℝ) : ℂ) • KWPairPrincipal314.principal 2
          (KWPairPrincipal314.principal 1 (gc φ - (((m : ℤ) : ℂ) * Complex.I) • φ)))) -
    Input2ActualRadialClifford268.radialGamma
      (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
      (Input2ChargeOnePotentialClifford269.complexPot
        (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
        (b⁻¹ + b) (b⁻¹) (Real.sqrt (1 - b ^ 2)) 0 φ) - φ

theorem coeffFormula_add (gc : CValue → CValue)
    (hgadd : ∀ z w : CValue, gc (z + w) = gc z + gc w) (m : ℤ) (b : ℝ) (φ ψ : CValue) :
    coeffFormula gc m b (φ + ψ) = coeffFormula gc m b φ + coeffFormula gc m b ψ := by
  have hu : gc (φ + ψ) - (((m : ℤ) : ℂ) * Complex.I) • (φ + ψ) =
      (gc φ - (((m : ℤ) : ℂ) * Complex.I) • φ) +
        (gc ψ - (((m : ℤ) : ℂ) * Complex.I) • ψ) := by
    rw [hgadd, smul_add]; abel
  unfold coeffFormula
  rw [hu]
  simp only [principal_add', Input2AngularFullActionLinearity336.complexPot_add,
    radialGamma_add', smul_add]
  abel

theorem coeffFormula_smul (gc : CValue → CValue)
    (hgsmul : ∀ (c : ℂ) (z : CValue), gc (c • z) = c • gc z) (m : ℤ) (b : ℝ) (c : ℂ)
    (φ : CValue) :
    coeffFormula gc m b (c • φ) = c • coeffFormula gc m b φ := by
  have hu : gc (c • φ) - (((m : ℤ) : ℂ) * Complex.I) • (c • φ) =
      c • (gc φ - (((m : ℤ) : ℂ) * Complex.I) • φ) := by
    rw [hgsmul, smul_sub, smul_comm c (((m : ℤ) : ℂ) * Complex.I) φ]
  unfold coeffFormula
  rw [hu]
  simp only [principal_smul', Input2AngularFullActionLinearity336.complexPot_smul,
    radialGamma_smul']
  module

/-- The formula as a real-linear map (real scalars act through `Complex.coe_smul`). -/
noncomputable def coeffLinear (gc : CValue → CValue)
    (hgadd : ∀ z w : CValue, gc (z + w) = gc z + gc w)
    (hgsmul : ∀ (c : ℂ) (z : CValue), gc (c • z) = c • gc z) (m : ℤ) (b : ℝ) :
    CValue →ₗ[ℝ] CValue where
  toFun := coeffFormula gc m b
  map_add' := coeffFormula_add gc hgadd m b
  map_smul' := fun r φ => by
    simpa only [RingHom.id_apply, Complex.coe_smul] using
      coeffFormula_smul gc hgsmul m b (r : ℂ) φ

/-- Its continuous realization (`CValue` is finite-dimensional over `ℝ`). -/
noncomputable def coeffCLM (gc : CValue → CValue)
    (hgadd : ∀ z w : CValue, gc (z + w) = gc z + gc w)
    (hgsmul : ∀ (c : ℂ) (z : CValue), gc (c • z) = c • gc z) (m : ℤ) (b : ℝ) :
    CValue →L[ℝ] CValue :=
  LinearMap.toContinuousLinearMap (coeffLinear gc hgadd hgsmul m b)

theorem coeffCLM_apply (gc : CValue → CValue)
    (hgadd : ∀ z w : CValue, gc (z + w) = gc z + gc w)
    (hgsmul : ∀ (c : ℂ) (z : CValue), gc (c • z) = c • gc z) (m : ℤ) (b : ℝ)
    (φ : CValue) :
    coeffCLM gc hgadd hgsmul m b φ = coeffFormula gc m b φ := by
  rw [coeffCLM, LinearMap.coe_toContinuousLinearMap']
  rfl

theorem coeff_exist
    (D' : Vec → Vec) (hD' : ∀ v : Vec, D' v = ![0, -2 * v 2, 2 * v 1])
    (Ag : (Fin 8 → Vec) → (Fin 8 → Vec))
    (hAg : ∀ w : Fin 8 → Vec, Ag w = ![D' (w 0), D' (w 1) - w 2, D' (w 2) + w 1,
      D' (w 3), D' (w 4), D' (w 5) - w 6, D' (w 6) + w 5, D' (w 7)])
    (gc : CValue → CValue)
    (hgc : ∀ z : CValue, gc z = KWPairPrincipal314.complexify
      (Ag (KWPairPrincipal314.reSlots z)) (Ag (KWPairPrincipal314.imSlots z))) :
    ∃ Bf : ℤ → ℝ → CValue →L[ℝ] CValue, ∀ (m : ℤ) (b : ℝ) (φ : CValue), Bf m b φ =
        -((((Real.sqrt (1 - b ^ 2))⁻¹ : ℝ) : ℂ) •
            (((Real.sqrt (1 - b ^ 2) : ℝ) : ℂ) • KWPairPrincipal314.principal 0
                (KWPairPrincipal314.principal 1 (gc φ - (((m : ℤ) : ℂ) * Complex.I) • φ)) +
              ((b : ℝ) : ℂ) • KWPairPrincipal314.principal 2
                (KWPairPrincipal314.principal 1 (gc φ - (((m : ℤ) : ℂ) * Complex.I) • φ)))) -
          Input2ActualRadialClifford268.radialGamma
            (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
            (Input2ChargeOnePotentialClifford269.complexPot
              (![Real.sqrt (1 - b ^ 2), 0, b] : Fin 3 → ℝ)
              (b⁻¹ + b) (b⁻¹) (Real.sqrt (1 - b ^ 2)) 0 φ) - φ := by
  obtain ⟨hgadd, hgsmul⟩ := Input2CoeffPackage522.gc_linear D' hD' Ag hAg gc hgc
  exact ⟨coeffCLM gc hgadd hgsmul, fun m b φ => coeffCLM_apply gc hgadd hgsmul m b φ⟩

end Input2CoeffExist569
