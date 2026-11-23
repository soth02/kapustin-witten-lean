import Coefficients343

set_option autoImplicit false
noncomputable section
namespace KWPrincipalCoefficients343
open KWA3StaticSlices KWA3SliceCore KWPrincipalEnergy339 MeasureTheory Matrix
open scoped ContDiff

/-- Literal all-Lie-coordinate child; only the original actual SliceCore is assumed. -/
theorem coefficient_energy (v : SliceCorrection) (hv : SliceCore v) (k : Fin 3) :
    ContDiff ℝ 2 (actualCoefficients v k) ∧
    HasCompactSupport (actualCoefficients v k) ∧
    (∫ y, KWL0EstRep.Dop (fun j => KWPrincipalSymbol.symbol j.succ)
      (actualCoefficients v k) y ⬝ᵥ
        KWL0EstRep.Dop (fun j => KWPrincipalSymbol.symbol j.succ)
          (actualCoefficients v k) y) =
      ∑ j, ∫ y, KWL0EstRep.pd (actualCoefficients v k) j y ⬝ᵥ
        KWL0EstRep.pd (actualCoefficients v k) j y :=
  ⟨actualCoefficients_smooth v hv k, actualCoefficients_compact v hv k,
    actual_euclidean_energy v hv k⟩

end KWPrincipalCoefficients343
