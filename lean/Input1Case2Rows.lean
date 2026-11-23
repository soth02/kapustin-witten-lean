import Input1Case2Quotient
import Input1StepBIntertwiner
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepBSectors
open Input1Case2Quotient Input1StepAProjection Input1StepBOperator
namespace Input1Case2Rows

def b0 (v : V) := (sector2 v).1
def beta0 (v : V) := (sector2 v).2.1
def O (v : V) := (sector2 v).2.2
def test (v : V) : ℂ :=
  ((v (7,0) : ℂ) - v (2,1) + Complex.I * ((v (7,1) : ℂ) + v (2,0))) / 4

private def coord (r : Fin 8) : V →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj (r,2))
def scalar (r s : Fin 8) : V →L[ℝ] ℂ := (2:ℂ)⁻¹ • (coord r + Complex.I • coord s)
theorem scalar_apply (r s : Fin 8) (v : V) :
    scalar r s v = ((v (r,2) : ℂ) + Complex.I * (v (s,2) : ℂ))/2 := by
  simp [scalar, coord, div_eq_mul_inv, mul_comm]
  ring
theorem b0_eq (v : V) : scalar 0 1 v = b0 v := scalar_apply _ _ _
theorem beta0_eq (v : V) : scalar 6 3 v = beta0 v := scalar_apply _ _ _

private theorem phi_cart (q : Space) : phi q = (modelHiggs q 0 0 : ℂ) + Complex.I * (modelHiggs q 0 1 : ℂ) := by
  rw [phi_model]
  have h0 : modelHiggs q 1 0 = -(modelHiggs q 0 1) := by rw [(higgs_components q).2.1]; rfl
  rw [h0]; push_cast; ring

private theorem nab (psi : Space → V) (q : Space) (j : Fin 3) :
    nablaCartesian psi q j = fderiv ℝ psi q (sigma j) + diagonalAd (axis (modelConnection q j 2)) (psi q) := by
  rw [← connection_axis]
  rfl

/-- The neutral β output of the actual Cartesian Xi2. -/
theorem b2_row (psi : Space → V) (q : Space) :
    let w := fun j => fderiv ℝ psi q (sigma j)
    beta0 (Xi2 psi q) = beta0 (w 2) + Complex.I * b0 (w 0) + b0 (w 1) -
      4 * (starRingEnd ℂ (phi q)) * O (psi q) := by
  dsimp only
  have ht : modelConnection q 2 2 = 0 := by rw [modelConnection_y_zero]; rfl
  apply Complex.ext <;>
    simp only [beta0,b0,O,sector2,plus,middle,b,beta,o, Xi2_model, nab, potential, PiLp.add_apply,
      gamma1_r6, gamma1_r3, gamma2_r6, gamma2_r3, rho1_r6, rho1_r3, rho2_r6, rho2_r3, rho3_r6, rho3_r3,
      axis_ad0,axis_ad1,axis_ad2,plane_ad0,plane_ad1,plane_ad2,ht,phi_cart] <;>
    norm_num [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;> ring

/-- The eliminated output rows carry the horizontal equation for the retained Case-2 amplitudes. -/
theorem b4_row (psi : Space → V) (q : Space) (hP : P27 (psi q) = 0)
    (hdP : P27 (fderiv ℝ psi q (sigma 2)) = 0) :
    let w := fun j => fderiv ℝ psi q (sigma j)
    test (Xi2 psi q) = O (w 0) + Complex.I * O (w 1) -
      2 * Complex.I * ((modelConnection q 0 2 : ℂ) + Complex.I * (modelConnection q 1 2 : ℂ)) * O (psi q) -
      2 * Complex.I * phi q * b0 (psi q) := by
  dsimp only
  obtain ⟨h2,h7⟩ := (P27_eq_zero_iff _).mp hP
  obtain ⟨d2,d7⟩ := (P27_eq_zero_iff _).mp hdP
  have ht : modelConnection q 2 2 = 0 := by rw [modelConnection_y_zero]; rfl
  apply Complex.ext <;>
    simp only [test,b0,O,sector2,plus,middle,b,o, Xi2_model, nab, potential, PiLp.add_apply,
      gamma1_r2, gamma1_r7, gamma2_r2, gamma2_r7, rho1_r2, rho1_r7, rho2_r2, rho2_r7, rho3_r2, rho3_r7,
      axis_ad0,axis_ad1,axis_ad2,plane_ad0,plane_ad1,plane_ad2,ht,phi_cart,h2,h7,d2,d7] <;>
    norm_num [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,
      Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im] <;> ring

end Input1Case2Rows
#print axioms Input1Case2Rows.b2_row
#print axioms Input1Case2Rows.b4_row
