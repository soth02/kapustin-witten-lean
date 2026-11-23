import PrincipalIBP345

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
namespace KWPrincipalIBP345Consumer
open MeasureTheory KWSzaHtail258 KWSeamm280 KWHx612 KWPairPrincipal314

theorem integrated_principal (v w : testSpace) (j : Fin 3) :
    (∫ x, ⟪principal j (KWPrincipalIBP345.delta j v.val x),w.val x⟫_ℂ ∂muX) =
      ∫ x, ⟪v.val x,principal j (KWPrincipalIBP345.delta j w.val x)⟫_ℂ ∂muX :=
  KWPrincipalIBP345.principal_pairing v w j

end KWPrincipalIBP345Consumer
