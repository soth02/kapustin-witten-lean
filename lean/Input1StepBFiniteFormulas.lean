import Input1StepBOperator
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1StepBOperator

/- The entries below unfold the continuous linear maps at concrete rows and Lie coordinates.
Every entry is verified by definitional equality; the coefficient convention is fixed at source. -/
theorem proj0_r0j0 (v : V) : project 0 v (0,0) = (2 : ℝ)⁻¹ * (v (0,0) + ((1 : ℝ) * (-1 : ℝ)) * v (1,1)) := rfl
theorem proj0_r0j1 (v : V) : project 0 v (0,1) = (2 : ℝ)⁻¹ * (v (0,1) - ((1 : ℝ) * (-1 : ℝ)) * v (1,0)) := rfl
theorem proj0_r0j2 (v : V) : project 0 v (0,2) = 0 := rfl
theorem proj0_r1j0 (v : V) : project 0 v (1,0) = (2 : ℝ)⁻¹ * (v (1,0) + ((1 : ℝ) * (1 : ℝ)) * v (0,1)) := rfl
theorem proj0_r1j1 (v : V) : project 0 v (1,1) = (2 : ℝ)⁻¹ * (v (1,1) - ((1 : ℝ) * (1 : ℝ)) * v (0,0)) := rfl
theorem proj0_r1j2 (v : V) : project 0 v (1,2) = 0 := rfl
theorem proj0_r2j0 (v : V) : project 0 v (2,0) = 0 := rfl
theorem proj0_r2j1 (v : V) : project 0 v (2,1) = 0 := rfl
theorem proj0_r2j2 (v : V) : project 0 v (2,2) = 0 := rfl
theorem proj0_r3j0 (v : V) : project 0 v (3,0) = (2 : ℝ)⁻¹ * (v (3,0) + ((1 : ℝ) * (1 : ℝ)) * v (6,1)) := rfl
theorem proj0_r3j1 (v : V) : project 0 v (3,1) = (2 : ℝ)⁻¹ * (v (3,1) - ((1 : ℝ) * (1 : ℝ)) * v (6,0)) := rfl
theorem proj0_r3j2 (v : V) : project 0 v (3,2) = 0 := rfl
theorem proj0_r4j0 (v : V) : project 0 v (4,0) = 0 := rfl
theorem proj0_r4j1 (v : V) : project 0 v (4,1) = 0 := rfl
theorem proj0_r4j2 (v : V) : project 0 v (4,2) = 0 := rfl
theorem proj0_r5j0 (v : V) : project 0 v (5,0) = 0 := rfl
theorem proj0_r5j1 (v : V) : project 0 v (5,1) = 0 := rfl
theorem proj0_r5j2 (v : V) : project 0 v (5,2) = 0 := rfl
theorem proj0_r6j0 (v : V) : project 0 v (6,0) = (2 : ℝ)⁻¹ * (v (6,0) + ((1 : ℝ) * (-1 : ℝ)) * v (3,1)) := rfl
theorem proj0_r6j1 (v : V) : project 0 v (6,1) = (2 : ℝ)⁻¹ * (v (6,1) - ((1 : ℝ) * (-1 : ℝ)) * v (3,0)) := rfl
theorem proj0_r6j2 (v : V) : project 0 v (6,2) = 0 := rfl
theorem proj0_r7j0 (v : V) : project 0 v (7,0) = 0 := rfl
theorem proj0_r7j1 (v : V) : project 0 v (7,1) = 0 := rfl
theorem proj0_r7j2 (v : V) : project 0 v (7,2) = 0 := rfl

theorem proj1_r0j0 (v : V) : project 1 v (0,0) = 0 := rfl
theorem proj1_r0j1 (v : V) : project 1 v (0,1) = 0 := rfl
theorem proj1_r0j2 (v : V) : project 1 v (0,2) = v (0,2) := rfl
theorem proj1_r1j0 (v : V) : project 1 v (1,0) = 0 := rfl
theorem proj1_r1j1 (v : V) : project 1 v (1,1) = 0 := rfl
theorem proj1_r1j2 (v : V) : project 1 v (1,2) = v (1,2) := rfl
theorem proj1_r2j0 (v : V) : project 1 v (2,0) = (2 : ℝ)⁻¹ * (v (2,0) + ((1 : ℝ) * (1 : ℝ)) * v (7,1)) := rfl
theorem proj1_r2j1 (v : V) : project 1 v (2,1) = (2 : ℝ)⁻¹ * (v (2,1) - ((1 : ℝ) * (1 : ℝ)) * v (7,0)) := rfl
theorem proj1_r2j2 (v : V) : project 1 v (2,2) = 0 := rfl
theorem proj1_r3j0 (v : V) : project 1 v (3,0) = 0 := rfl
theorem proj1_r3j1 (v : V) : project 1 v (3,1) = 0 := rfl
theorem proj1_r3j2 (v : V) : project 1 v (3,2) = v (3,2) := rfl
theorem proj1_r4j0 (v : V) : project 1 v (4,0) = (2 : ℝ)⁻¹ * (v (4,0) + ((1 : ℝ) * (1 : ℝ)) * v (5,1)) := rfl
theorem proj1_r4j1 (v : V) : project 1 v (4,1) = (2 : ℝ)⁻¹ * (v (4,1) - ((1 : ℝ) * (1 : ℝ)) * v (5,0)) := rfl
theorem proj1_r4j2 (v : V) : project 1 v (4,2) = 0 := rfl
theorem proj1_r5j0 (v : V) : project 1 v (5,0) = (2 : ℝ)⁻¹ * (v (5,0) + ((1 : ℝ) * (-1 : ℝ)) * v (4,1)) := rfl
theorem proj1_r5j1 (v : V) : project 1 v (5,1) = (2 : ℝ)⁻¹ * (v (5,1) - ((1 : ℝ) * (-1 : ℝ)) * v (4,0)) := rfl
theorem proj1_r5j2 (v : V) : project 1 v (5,2) = 0 := rfl
theorem proj1_r6j0 (v : V) : project 1 v (6,0) = 0 := rfl
theorem proj1_r6j1 (v : V) : project 1 v (6,1) = 0 := rfl
theorem proj1_r6j2 (v : V) : project 1 v (6,2) = v (6,2) := rfl
theorem proj1_r7j0 (v : V) : project 1 v (7,0) = (2 : ℝ)⁻¹ * (v (7,0) + ((1 : ℝ) * (-1 : ℝ)) * v (2,1)) := rfl
theorem proj1_r7j1 (v : V) : project 1 v (7,1) = (2 : ℝ)⁻¹ * (v (7,1) - ((1 : ℝ) * (-1 : ℝ)) * v (2,0)) := rfl
theorem proj1_r7j2 (v : V) : project 1 v (7,2) = 0 := rfl

theorem proj2_r0j0 (v : V) : project 2 v (0,0) = (2 : ℝ)⁻¹ * (v (0,0) + ((-1 : ℝ) * (-1 : ℝ)) * v (1,1)) := rfl
theorem proj2_r0j1 (v : V) : project 2 v (0,1) = (2 : ℝ)⁻¹ * (v (0,1) - ((-1 : ℝ) * (-1 : ℝ)) * v (1,0)) := rfl
theorem proj2_r0j2 (v : V) : project 2 v (0,2) = 0 := rfl
theorem proj2_r1j0 (v : V) : project 2 v (1,0) = (2 : ℝ)⁻¹ * (v (1,0) + ((-1 : ℝ) * (1 : ℝ)) * v (0,1)) := rfl
theorem proj2_r1j1 (v : V) : project 2 v (1,1) = (2 : ℝ)⁻¹ * (v (1,1) - ((-1 : ℝ) * (1 : ℝ)) * v (0,0)) := rfl
theorem proj2_r1j2 (v : V) : project 2 v (1,2) = 0 := rfl
theorem proj2_r2j0 (v : V) : project 2 v (2,0) = 0 := rfl
theorem proj2_r2j1 (v : V) : project 2 v (2,1) = 0 := rfl
theorem proj2_r2j2 (v : V) : project 2 v (2,2) = v (2,2) := rfl
theorem proj2_r3j0 (v : V) : project 2 v (3,0) = (2 : ℝ)⁻¹ * (v (3,0) + ((-1 : ℝ) * (1 : ℝ)) * v (6,1)) := rfl
theorem proj2_r3j1 (v : V) : project 2 v (3,1) = (2 : ℝ)⁻¹ * (v (3,1) - ((-1 : ℝ) * (1 : ℝ)) * v (6,0)) := rfl
theorem proj2_r3j2 (v : V) : project 2 v (3,2) = 0 := rfl
theorem proj2_r4j0 (v : V) : project 2 v (4,0) = 0 := rfl
theorem proj2_r4j1 (v : V) : project 2 v (4,1) = 0 := rfl
theorem proj2_r4j2 (v : V) : project 2 v (4,2) = v (4,2) := rfl
theorem proj2_r5j0 (v : V) : project 2 v (5,0) = 0 := rfl
theorem proj2_r5j1 (v : V) : project 2 v (5,1) = 0 := rfl
theorem proj2_r5j2 (v : V) : project 2 v (5,2) = v (5,2) := rfl
theorem proj2_r6j0 (v : V) : project 2 v (6,0) = (2 : ℝ)⁻¹ * (v (6,0) + ((-1 : ℝ) * (-1 : ℝ)) * v (3,1)) := rfl
theorem proj2_r6j1 (v : V) : project 2 v (6,1) = (2 : ℝ)⁻¹ * (v (6,1) - ((-1 : ℝ) * (-1 : ℝ)) * v (3,0)) := rfl
theorem proj2_r6j2 (v : V) : project 2 v (6,2) = 0 := rfl
theorem proj2_r7j0 (v : V) : project 2 v (7,0) = 0 := rfl
theorem proj2_r7j1 (v : V) : project 2 v (7,1) = 0 := rfl
theorem proj2_r7j2 (v : V) : project 2 v (7,2) = v (7,2) := rfl

theorem proj3_r0j0 (v : V) : project 3 v (0,0) = 0 := rfl
theorem proj3_r0j1 (v : V) : project 3 v (0,1) = 0 := rfl
theorem proj3_r0j2 (v : V) : project 3 v (0,2) = 0 := rfl
theorem proj3_r1j0 (v : V) : project 3 v (1,0) = 0 := rfl
theorem proj3_r1j1 (v : V) : project 3 v (1,1) = 0 := rfl
theorem proj3_r1j2 (v : V) : project 3 v (1,2) = 0 := rfl
theorem proj3_r2j0 (v : V) : project 3 v (2,0) = (2 : ℝ)⁻¹ * (v (2,0) + ((-1 : ℝ) * (1 : ℝ)) * v (7,1)) := rfl
theorem proj3_r2j1 (v : V) : project 3 v (2,1) = (2 : ℝ)⁻¹ * (v (2,1) - ((-1 : ℝ) * (1 : ℝ)) * v (7,0)) := rfl
theorem proj3_r2j2 (v : V) : project 3 v (2,2) = 0 := rfl
theorem proj3_r3j0 (v : V) : project 3 v (3,0) = 0 := rfl
theorem proj3_r3j1 (v : V) : project 3 v (3,1) = 0 := rfl
theorem proj3_r3j2 (v : V) : project 3 v (3,2) = 0 := rfl
theorem proj3_r4j0 (v : V) : project 3 v (4,0) = (2 : ℝ)⁻¹ * (v (4,0) + ((-1 : ℝ) * (1 : ℝ)) * v (5,1)) := rfl
theorem proj3_r4j1 (v : V) : project 3 v (4,1) = (2 : ℝ)⁻¹ * (v (4,1) - ((-1 : ℝ) * (1 : ℝ)) * v (5,0)) := rfl
theorem proj3_r4j2 (v : V) : project 3 v (4,2) = 0 := rfl
theorem proj3_r5j0 (v : V) : project 3 v (5,0) = (2 : ℝ)⁻¹ * (v (5,0) + ((-1 : ℝ) * (-1 : ℝ)) * v (4,1)) := rfl
theorem proj3_r5j1 (v : V) : project 3 v (5,1) = (2 : ℝ)⁻¹ * (v (5,1) - ((-1 : ℝ) * (-1 : ℝ)) * v (4,0)) := rfl
theorem proj3_r5j2 (v : V) : project 3 v (5,2) = 0 := rfl
theorem proj3_r6j0 (v : V) : project 3 v (6,0) = 0 := rfl
theorem proj3_r6j1 (v : V) : project 3 v (6,1) = 0 := rfl
theorem proj3_r6j2 (v : V) : project 3 v (6,2) = 0 := rfl
theorem proj3_r7j0 (v : V) : project 3 v (7,0) = (2 : ℝ)⁻¹ * (v (7,0) + ((-1 : ℝ) * (-1 : ℝ)) * v (2,1)) := rfl
theorem proj3_r7j1 (v : V) : project 3 v (7,1) = (2 : ℝ)⁻¹ * (v (7,1) - ((-1 : ℝ) * (-1 : ℝ)) * v (2,0)) := rfl
theorem proj3_r7j2 (v : V) : project 3 v (7,2) = 0 := rfl

theorem gamma1_r0 (v : V) (j : Fin 3) : gamma1 v (0,j) = (-1 : ℝ) * v (3,j) := rfl
theorem gamma1_r1 (v : V) (j : Fin 3) : gamma1 v (1,j) = (1 : ℝ) * v (6,j) := rfl
theorem gamma1_r2 (v : V) (j : Fin 3) : gamma1 v (2,j) = (-1 : ℝ) * v (5,j) := rfl
theorem gamma1_r3 (v : V) (j : Fin 3) : gamma1 v (3,j) = (1 : ℝ) * v (0,j) := rfl
theorem gamma1_r4 (v : V) (j : Fin 3) : gamma1 v (4,j) = (-1 : ℝ) * v (7,j) := rfl
theorem gamma1_r5 (v : V) (j : Fin 3) : gamma1 v (5,j) = (1 : ℝ) * v (2,j) := rfl
theorem gamma1_r6 (v : V) (j : Fin 3) : gamma1 v (6,j) = (-1 : ℝ) * v (1,j) := rfl
theorem gamma1_r7 (v : V) (j : Fin 3) : gamma1 v (7,j) = (1 : ℝ) * v (4,j) := rfl

theorem gamma2_r0 (v : V) (j : Fin 3) : gamma2 v (0,j) = (-1 : ℝ) * v (6,j) := rfl
theorem gamma2_r1 (v : V) (j : Fin 3) : gamma2 v (1,j) = (-1 : ℝ) * v (3,j) := rfl
theorem gamma2_r2 (v : V) (j : Fin 3) : gamma2 v (2,j) = (1 : ℝ) * v (4,j) := rfl
theorem gamma2_r3 (v : V) (j : Fin 3) : gamma2 v (3,j) = (1 : ℝ) * v (1,j) := rfl
theorem gamma2_r4 (v : V) (j : Fin 3) : gamma2 v (4,j) = (-1 : ℝ) * v (2,j) := rfl
theorem gamma2_r5 (v : V) (j : Fin 3) : gamma2 v (5,j) = (-1 : ℝ) * v (7,j) := rfl
theorem gamma2_r6 (v : V) (j : Fin 3) : gamma2 v (6,j) = (1 : ℝ) * v (0,j) := rfl
theorem gamma2_r7 (v : V) (j : Fin 3) : gamma2 v (7,j) = (1 : ℝ) * v (5,j) := rfl

theorem rho1_r0 (v : V) (j : Fin 3) : rho1 v (0,j) = (1 : ℝ) * v (7,j) := rfl
theorem rho1_r1 (v : V) (j : Fin 3) : rho1 v (1,j) = (1 : ℝ) * v (2,j) := rfl
theorem rho1_r2 (v : V) (j : Fin 3) : rho1 v (2,j) = (-1 : ℝ) * v (1,j) := rfl
theorem rho1_r3 (v : V) (j : Fin 3) : rho1 v (3,j) = (1 : ℝ) * v (4,j) := rfl
theorem rho1_r4 (v : V) (j : Fin 3) : rho1 v (4,j) = (-1 : ℝ) * v (3,j) := rfl
theorem rho1_r5 (v : V) (j : Fin 3) : rho1 v (5,j) = (-1 : ℝ) * v (6,j) := rfl
theorem rho1_r6 (v : V) (j : Fin 3) : rho1 v (6,j) = (1 : ℝ) * v (5,j) := rfl
theorem rho1_r7 (v : V) (j : Fin 3) : rho1 v (7,j) = (-1 : ℝ) * v (0,j) := rfl

theorem rho2_r0 (v : V) (j : Fin 3) : rho2 v (0,j) = (-1 : ℝ) * v (2,j) := rfl
theorem rho2_r1 (v : V) (j : Fin 3) : rho2 v (1,j) = (1 : ℝ) * v (7,j) := rfl
theorem rho2_r2 (v : V) (j : Fin 3) : rho2 v (2,j) = (1 : ℝ) * v (0,j) := rfl
theorem rho2_r3 (v : V) (j : Fin 3) : rho2 v (3,j) = (1 : ℝ) * v (5,j) := rfl
theorem rho2_r4 (v : V) (j : Fin 3) : rho2 v (4,j) = (1 : ℝ) * v (6,j) := rfl
theorem rho2_r5 (v : V) (j : Fin 3) : rho2 v (5,j) = (-1 : ℝ) * v (3,j) := rfl
theorem rho2_r6 (v : V) (j : Fin 3) : rho2 v (6,j) = (-1 : ℝ) * v (4,j) := rfl
theorem rho2_r7 (v : V) (j : Fin 3) : rho2 v (7,j) = (-1 : ℝ) * v (1,j) := rfl

theorem rho3_r0 (v : V) (j : Fin 3) : rho3 v (0,j) = (1 : ℝ) * v (1,j) := rfl
theorem rho3_r1 (v : V) (j : Fin 3) : rho3 v (1,j) = (-1 : ℝ) * v (0,j) := rfl
theorem rho3_r2 (v : V) (j : Fin 3) : rho3 v (2,j) = (1 : ℝ) * v (7,j) := rfl
theorem rho3_r3 (v : V) (j : Fin 3) : rho3 v (3,j) = (1 : ℝ) * v (6,j) := rfl
theorem rho3_r4 (v : V) (j : Fin 3) : rho3 v (4,j) = (-1 : ℝ) * v (5,j) := rfl
theorem rho3_r5 (v : V) (j : Fin 3) : rho3 v (5,j) = (1 : ℝ) * v (4,j) := rfl
theorem rho3_r6 (v : V) (j : Fin 3) : rho3 v (6,j) = (-1 : ℝ) * v (3,j) := rfl
theorem rho3_r7 (v : V) (j : Fin 3) : rho3 v (7,j) = (-1 : ℝ) * v (2,j) := rfl

end Input1StepBOperator
