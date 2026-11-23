import Input1StepBModelForms
import Input1Case2Quotient
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepBOperator
namespace Input1QuotientPotential

/-- Signed double Higgs action of the original model, before any frame change. -/
def potential (q : Space) (v : V) : V :=
  -(∑ k : Fin 3, diagonalAd (modelHiggs q k) (diagonalAd (modelHiggs q k) v))

/-- The complex scalar in a₁−i a₂ is the model's first Lie coordinate. -/
theorem phi_sq (q : Space) : ‖Input1Case2Quotient.phi q‖^2 = (modelHiggs q 0 0)^2 + (modelHiggs q 0 1)^2 := by
  rw [← Complex.normSq_eq_norm_sq, Input1Case2Quotient.phi_model, Complex.normSq_apply]
  have hr : modelHiggs q 1 0 = -(modelHiggs q 0 1) := by
    rw [(higgs_components q).2.1]
    rfl
  simp [hr]
  ring

/-- All eight rows have the same two planar eigenvalues and one axial eigenvalue.
The axial one is the scalar potential of Case 2. Either planar component gives
the same zeroth-order term as in the Case 3 covariant equation. -/
theorem diagonal (q : Space) (v : V) (r : Fin 8) :
    potential q v (r,0) = (4*modelHiggs q 2 2 ^ 2 + 4*‖Input1Case2Quotient.phi q‖^2) * v (r,0) ∧
    potential q v (r,1) = (4*modelHiggs q 2 2 ^ 2 + 4*‖Input1Case2Quotient.phi q‖^2) * v (r,1) ∧
    potential q v (r,2) = 8*‖Input1Case2Quotient.phi q‖^2 * v (r,2) := by
  obtain ⟨h0,h1,h2⟩ := higgs_components q
  let a := modelHiggs q 0 0
  let b := modelHiggs q 0 1
  let c := modelHiggs q 2 2
  have pot (j : Fin 3) : potential q v (r,j) =
    -(diagonalAd (plane a b) (diagonalAd (plane a b) v) (r,j) +
      diagonalAd (plane (-b) a) (diagonalAd (plane (-b) a) v) (r,j) +
      diagonalAd (axis c) (diagonalAd (axis c) v) (r,j)) := by
    unfold potential
    rw [Fin.sum_univ_three]
    change -(diagonalAd (modelHiggs q 0) (diagonalAd (modelHiggs q 0) v) (r,j) +
      diagonalAd (modelHiggs q 1) (diagonalAd (modelHiggs q 1) v) (r,j) +
      diagonalAd (modelHiggs q 2) (diagonalAd (modelHiggs q 2) v) (r,j)) = _
    change modelHiggs q 0 = plane a b at h0
    change modelHiggs q 1 = plane (-b) a at h1
    change modelHiggs q 2 = axis c at h2
    rw [h0,h1,h2]
  simp only [pot, phi_sq, plane_ad0, plane_ad1, plane_ad2, axis_ad0, axis_ad1, axis_ad2, a,b,c]
  exact ⟨by ring, by ring, by ring⟩

end Input1QuotientPotential
#print axioms Input1QuotientPotential.diagonal
