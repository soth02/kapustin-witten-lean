import Input1Case23Numerators
import Input1Case2Gauge
set_option autoImplicit false
noncomputable section
open Filter KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepBSectors
open Input1Case2Calculus Input1Case2Gauge Input1Case2Quotient Input1StepAProjection Input1StepBOperator
open scoped ContDiff Topology
namespace Input1Case3Rows

def bm (v : V) := (sector3 v).1
def betam (v : V) := (sector3 v).2.1
def O (v : V) := (sector3 v).2.2
def qfun (psi : Space → V) (x : Space) : ℂ := (M x * O (psi x)) / (2*z2 x)
def test (v : V) : ℂ := ((v (7,2) : ℂ) + Complex.I * (v (2,2) : ℂ))/2

private def coord (r : Fin 8) (j : Fin 3) : V →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (EuclideanSpace.proj (r,j))
def weight (r s : Fin 8) : V →L[ℝ] ℂ :=
  (4:ℂ)⁻¹ • ((coord r 0 + Complex.I • coord s 0) -
    Complex.I • (coord r 1 + Complex.I • coord s 1))
theorem weight_apply (r s : Fin 8) (v : V) : weight r s v =
    (((v (r,0) : ℂ) + Complex.I * (v (s,0):ℂ))/2 -
      Complex.I * (((v (r,1):ℂ) + Complex.I * (v (s,1):ℂ))/2))/2 := by
  change (4:ℂ)⁻¹ * (((v (r,0) : ℂ) + Complex.I * (v (s,0):ℂ)) -
    Complex.I * ((v (r,1):ℂ) + Complex.I * (v (s,1):ℂ))) = _
  ring
theorem bm_eq (v : V) : weight 0 1 v = bm v := weight_apply _ _ _
theorem betam_eq (v : V) : weight 6 3 v = betam v := weight_apply _ _ _
theorem O_eq (v : V) : Input1Case23Vertical.middleAmplitude v = O v :=
  Input1Case23Vertical.middleAmplitude_eq v

def A (j : Fin 3) (q : Space) : ℂ := (modelConnection q j 2 : ℂ)
def alpha (q : Space) : ℂ := (modelHiggs q 2 2 : ℂ)
def coeff (j : Fin 3) (q : Space) : ℂ := 2*Complex.I*A j q
def cov (j : Fin 3) (f : Space → ℂ) (q : Space) := D j f q + coeff j q * f q
def covPlus (f : Space → ℂ) (q : Space) := cov 0 f q + Complex.I * cov 1 f q

theorem A_t (q : Space) : A 2 q = 0 := by rw [A,modelConnection_y_zero]; rfl

private theorem phi_cart (q : Space) : phi q = (modelHiggs q 0 0 : ℂ) + Complex.I * (modelHiggs q 0 1 : ℂ) := by
  rw [phi_model]
  have h0 : modelHiggs q 1 0 = -(modelHiggs q 0 1) := by rw [(higgs_components q).2.1]; rfl
  rw [h0]; push_cast; ring

private theorem nab (psi : Space → V) (q : Space) (j : Fin 3) :
    nablaCartesian psi q j = fderiv ℝ psi q (sigma j) + diagonalAd (axis (modelConnection q j 2)) (psi q) := by
  rw [← connection_axis]; rfl

theorem b2_row (psi : Space → V) (q : Space) :
    let w := fun j => fderiv ℝ psi q (sigma j)
    betam (Xi2 psi q) = betam (w 2) - 2*alpha q * betam (psi q) +
      Complex.I * (bm (w 0) + coeff 0 q * bm (psi q)) +
      (bm (w 1) + coeff 1 q * bm (psi q)) + 2 * (starRingEnd ℂ (phi q)) * O (psi q) := by
  dsimp only
  have ht : modelConnection q 2 2 = 0 := by rw [modelConnection_y_zero]; rfl
  apply Complex.ext <;>
    simp only [betam,bm,O,sector3,minus,middle,b,beta,o,Xi2_model,nab,potential,PiLp.add_apply,
      gamma1_r6,gamma1_r3,gamma2_r6,gamma2_r3,rho1_r6,rho1_r3,rho2_r6,rho2_r3,rho3_r6,rho3_r3,
      axis_ad0,axis_ad1,axis_ad2,plane_ad0,plane_ad1,plane_ad2,ht,phi_cart,coeff,A,alpha] <;>
    norm_num [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im] <;> ring

theorem b4_row (psi : Space → V) (q : Space) (hP : P27 (psi q) = 0)
    (hdP : P27 (fderiv ℝ psi q (sigma 2)) = 0) :
    let w := fun j => fderiv ℝ psi q (sigma j)
    test (Xi2 psi q) = O (w 0) + Complex.I * O (w 1) + 4*Complex.I*phi q * bm (psi q) := by
  dsimp only
  obtain ⟨h2,h7⟩ := (P27_eq_zero_iff _).mp hP
  obtain ⟨d2,d7⟩ := (P27_eq_zero_iff _).mp hdP
  have ht : modelConnection q 2 2 = 0 := by rw [modelConnection_y_zero]; rfl
  apply Complex.ext <;>
    simp only [test,bm,O,sector3,minus,middle,b,o, Xi2_model,nab,potential,PiLp.add_apply,
      gamma1_r2,gamma1_r7,gamma2_r2,gamma2_r7,rho1_r2,rho1_r7,rho2_r2,rho2_r7,rho3_r2,rho3_r7,
      axis_ad0,axis_ad1,axis_ad2,plane_ad0,plane_ad1,plane_ad2,ht,phi_cart,h2,h7,d2,d7] <;>
    norm_num [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im] <;> ring

end Input1Case3Rows
