import Input1StepBSectors
import Input1Case1Current
import Input1StepBIntertwiner
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 Input1StepBSectors Input1Case1Current
open Input1StepBOperator
namespace Input1Case1Local

private def row (r : Fin 8) (j : Fin 3) : V →L[ℝ] ℝ := EuclideanSpace.proj (r,j)

def uRe : V →L[ℝ] ℝ := (1/4 : ℝ) • (row 0 0 - row 1 1)
def uIm : V →L[ℝ] ℝ := (1/4 : ℝ) • (row 1 0 + row 0 1)
def vRe : V →L[ℝ] ℝ := (1/4 : ℝ) • (row 6 0 - row 3 1)
def vIm : V →L[ℝ] ℝ := (1/4 : ℝ) • (row 3 0 + row 6 1)

theorem amplitudes (z : V) :
    (sector1 z).1.re = uRe z ∧ (sector1 z).1.im = uIm z ∧
    (sector1 z).2.re = vRe z ∧ (sector1 z).2.im = vIm z := by
  simp [sector1,b,beta,plus,uRe,uIm,vRe,vIm,row,Complex.add_re,Complex.add_im,
    Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

def J (z : V) := current (sector1 z).1 (sector1 z).2

theorem J_coords (z : V) : ∀ j : Fin 3, J z j =
    ![2*(uRe z*vIm z-uIm z*vRe z), 2*(uRe z*vRe z+uIm z*vIm z),
      (vRe z*vRe z + vIm z*vIm z) - (uRe z*uRe z + uIm z*uIm z)] j := by
  obtain ⟨ha,hb,hc,hd⟩ := amplitudes z
  intro j
  fin_cases j <;> simp [J,current,Complex.normSq_apply,ha,hb,hc,hd]

def dJ (z v : V) (j : Fin 3) : ℝ :=
  ![2*(uRe v*vIm z + uRe z*vIm v - (uIm v*vRe z + uIm z*vRe v)),
    2*(uRe v*vRe z + uRe z*vRe v + (uIm v*vIm z + uIm z*vIm v)),
    2*(vRe z*vRe v + vIm z*vIm v - (uRe z*uRe v + uIm z*uIm v))] j

theorem derivative_J (psi : Space → V) (q a : Space) (hd : DifferentiableAt ℝ psi q) (j : Fin 3) :
    fderiv ℝ (fun x => J (psi x) j) q a = dJ (psi q) (fderiv ℝ psi q a) j := by
  have H (L : V →L[ℝ] ℝ) : HasFDerivAt (fun x => L (psi x)) (L.comp (fderiv ℝ psi q)) q :=
    L.hasFDerivAt.comp q hd.hasFDerivAt
  have h0 := (((H uRe).mul (H vIm)).sub ((H uIm).mul (H vRe))).const_mul (2:ℝ)
  have h1 := (((H uRe).mul (H vRe)).add ((H uIm).mul (H vIm))).const_mul (2:ℝ)
  have h2 := (((H vRe).mul (H vRe)).add ((H vIm).mul (H vIm))).sub
    (((H uRe).mul (H uRe)).add ((H uIm).mul (H uIm)))
  simp_rw [J_coords]
  fin_cases j <;> simp [dJ]
  · rw [show fderiv ℝ _ q = _ from h0.fderiv]; simp [dJ]; ring
  · rw [show fderiv ℝ _ q = _ from h1.fderiv]; simp [dJ]; ring
  · rw [show fderiv ℝ _ q = _ from h2.fderiv]; simp [dJ]; ring

/-- Sector-one outputs of the literal Cartesian Xi2 at an arbitrary first jet. -/
theorem operator_rows (psi : Space → V) (q : Space) :
    let z := psi q
    let w := fun j => fderiv ℝ psi q (sigma j)
    let A := modelConnection q 0 2
    let B := modelConnection q 1 2
    let α := modelHiggs q 2 2
    uRe (Xi2 psi q) = uRe (w 2) - vIm (w 0) - vRe (w 1) +
      2*A*vRe z - 2*B*vIm z - 2*α*uRe z ∧
    uIm (Xi2 psi q) = uIm (w 2) + vRe (w 0) - vIm (w 1) +
      2*A*vIm z + 2*B*vRe z - 2*α*uIm z ∧
    vRe (Xi2 psi q) = vRe (w 2) - uIm (w 0) + uRe (w 1) +
      2*A*uRe z + 2*B*uIm z + 2*α*vRe z ∧
    vIm (Xi2 psi q) = vIm (w 2) + uRe (w 0) + uIm (w 1) +
      2*A*uIm z - 2*B*uRe z + 2*α*vIm z := by
  dsimp only
  have er (v : V) : uRe v = (1/4 : ℝ) * (v (0,0) - v (1,1)) := rfl
  have ei (v : V) : uIm v = (1/4 : ℝ) * (v (1,0) + v (0,1)) := rfl
  have fr (v : V) : vRe v = (1/4 : ℝ) * (v (6,0) - v (3,1)) := rfl
  have fi (v : V) : vIm v = (1/4 : ℝ) * (v (3,0) + v (6,1)) := rfl
  have n (j : Fin 3) : nablaCartesian psi q j = fderiv ℝ psi q (sigma j) +
      diagonalAd (axis (modelConnection q j 2)) (psi q) := by rw [← connection_axis]; rfl
  have ht : modelConnection q 2 2 = 0 := by rw [modelConnection_y_zero]; rfl
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp only [er,ei,fr,fi,Xi2_model,n,potential,PiLp.add_apply,
      gamma1_r0,gamma1_r1,gamma1_r3,gamma1_r6,gamma2_r0,gamma2_r1,gamma2_r3,gamma2_r6,
      rho1_r0,rho1_r1,rho1_r3,rho1_r6,rho2_r0,rho2_r1,rho2_r3,rho2_r6,
      rho3_r0,rho3_r1,rho3_r3,rho3_r6, axis_ad0,axis_ad1,plane_ad0,plane_ad1,ht] <;> ring

/-- The divergence identity holds even before the cone equation is imposed. -/
theorem div_current (psi : Space → V) (q : Space) (hd : DifferentiableAt ℝ psi q) :
    (∑ j : Fin 3, fderiv ℝ (fun x => J (psi x) j) q (sigma j)) +
      4 * modelHiggs q 2 2 * mass (sector1 (psi q)).1 (sector1 (psi q)).2 =
    2 * (vRe (psi q)*vRe (Xi2 psi q) + vIm (psi q)*vIm (Xi2 psi q) -
        (uRe (psi q)*uRe (Xi2 psi q) + uIm (psi q)*uIm (Xi2 psi q))) := by
  obtain ⟨e0,e1,e2,e3⟩ := operator_rows psi q
  obtain ⟨a,b,c,d⟩ := amplitudes (psi q)
  simp only [derivative_J psi q _ hd, Fin.sum_univ_three, dJ, e0, e1, e2, e3, mass,
    Complex.normSq_apply, a,b,c,d, Matrix.cons_val]
  ring

theorem div_current_of_Xi2 (psi : Space → V) (q : Space) (hd : DifferentiableAt ℝ psi q)
    (hXi : Xi2 psi q = 0) :
    (∑ j : Fin 3, fderiv ℝ (fun x =>
      current (sector1 (psi x)).1 (sector1 (psi x)).2 j) q (sigma j)) =
      -4 * (modelHiggs q 2 2) * mass (sector1 (psi q)).1 (sector1 (psi q)).2 := by
  have h := div_current psi q hd
  rw [hXi] at h
  simp only [map_zero, mul_zero, add_zero, sub_zero] at h
  change (∑ j : Fin 3, fderiv ℝ (fun x => J (psi x) j) q (sigma j)) = _
  linarith

end Input1Case1Local

