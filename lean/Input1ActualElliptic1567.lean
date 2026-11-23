import Input1ActualSmooth1565
import Input1PrincipalEllipticityConsumer1564
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open RegularDistribution1545 TransposeTest1562 Input1PrincipalEllipticity1564
namespace Input1ActualElliptic1567

theorem slot3 (lambda : ℝ) : Input1ActualSmooth1565.actualCoeff lambda 3 =
    principalFamily (fun _ _ => 0) 3 := by
  rfl

theorem slot4 (lambda : ℝ) : Input1ActualSmooth1565.actualCoeff lambda 4 =
    principalFamily (fun _ _ => 0) 4 := by
  rfl

theorem slot5 (lambda : ℝ) : Input1ActualSmooth1565.actualCoeff lambda 5 =
    principalFamily (fun _ _ => 0) 5 := by
  rfl

theorem actualCoeff_elliptic (lambda : ℝ) :
    Elliptic (Input1ActualSmooth1565.actualCoeff lambda) :=
  Input1PrincipalEllipticityConsumer1564.of_principal_slots _
    (slot3 lambda) (slot4 lambda) (slot5 lambda)

theorem actualCoeff_smooth_elliptic (lambda : ℝ) :
    SmoothCoefficients (Input1ActualSmooth1565.actualCoeff lambda) ∧
    Elliptic (Input1ActualSmooth1565.actualCoeff lambda) :=
  ⟨Input1ActualSmooth1565.actualCoeff_smooth lambda, actualCoeff_elliptic lambda⟩

theorem actual_symbol (lambda : ℝ) (x ξ : E) :
    Symbol (Input1ActualSmooth1565.actualCoeff lambda) x ξ =
      (scalar x ξ : ℂ) • (1 : Matrix I I ℂ) := by
  have h : Symbol (Input1ActualSmooth1565.actualCoeff lambda) x ξ =
      Symbol (principalFamily (fun _ _ => 0)) x ξ := by
    simp only [Symbol, slot3, slot4, slot5]
  exact h.trans (symbol_identity _ x ξ)
end Input1ActualElliptic1567
