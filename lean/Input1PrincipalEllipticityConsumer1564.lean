import Input1PrincipalEllipticity1564
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open RegularDistribution1545 TransposeTest1562 Input1PrincipalEllipticity1564
namespace Input1PrincipalEllipticityConsumer1564
theorem arbitrary_lower (lower : Fin 3 → E → Matrix I I ℂ) :
    Elliptic (principalFamily lower) := principal_elliptic lower

-- A future actualCoeff importer only has to identify its principal slots.
theorem of_principal_slots (a : Coefficients)
    (h3 : a 3 = principalFamily (fun _ _ => 0) 3)
    (h4 : a 4 = principalFamily (fun _ _ => 0) 4)
    (h5 : a 5 = principalFamily (fun _ _ => 0) 5) : Elliptic a := by
  intro x hx ξ hξ
  obtain ⟨r, hr, hl⟩ := principal_elliptic (fun _ _ => 0) x hx ξ hξ
  have he : Symbol a x ξ = Symbol (principalFamily (fun _ _ => 0)) x ξ := by
    simp only [Symbol, h3, h4, h5]
  exact ⟨r, he.symm ▸ hr, he.symm ▸ hl⟩
end Input1PrincipalEllipticityConsumer1564
