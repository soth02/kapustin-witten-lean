import Input1StepBModelForms
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1StepBOperator

/-- The two planar Higgs terms are taken together, with the model's signed quarter turn. -/
noncomputable def potential (a b c : ℝ) (v : V) : V :=
  rho1 (diagonalAd (plane a b) v) + rho2 (diagonalAd (plane (-b) a) v) +
    rho3 (diagonalAd (axis c) v)

private theorem axis_s0 (c : ℝ) (v : V) :
    diagonalAd (axis c) (project 0 v) = project 0 (diagonalAd (axis c) v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [axis_ad0, axis_ad1, axis_ad2, proj0_r0j0, proj0_r0j1, proj0_r0j2, 
      proj0_r1j0, proj0_r1j1, proj0_r1j2, proj0_r2j0, proj0_r2j1, proj0_r2j2, 
      proj0_r3j0, proj0_r3j1, proj0_r3j2, proj0_r4j0, proj0_r4j1, proj0_r4j2, 
      proj0_r5j0, proj0_r5j1, proj0_r5j2, proj0_r6j0, proj0_r6j1, proj0_r6j2, 
      proj0_r7j0, proj0_r7j1, proj0_r7j2] <;> ring

private theorem axis_s1 (c : ℝ) (v : V) :
    diagonalAd (axis c) (project 1 v) = project 1 (diagonalAd (axis c) v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [axis_ad0, axis_ad1, axis_ad2, proj1_r0j0, proj1_r0j1, proj1_r0j2, 
      proj1_r1j0, proj1_r1j1, proj1_r1j2, proj1_r2j0, proj1_r2j1, proj1_r2j2, 
      proj1_r3j0, proj1_r3j1, proj1_r3j2, proj1_r4j0, proj1_r4j1, proj1_r4j2, 
      proj1_r5j0, proj1_r5j1, proj1_r5j2, proj1_r6j0, proj1_r6j1, proj1_r6j2, 
      proj1_r7j0, proj1_r7j1, proj1_r7j2] <;> ring

private theorem axis_s2 (c : ℝ) (v : V) :
    diagonalAd (axis c) (project 2 v) = project 2 (diagonalAd (axis c) v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [axis_ad0, axis_ad1, axis_ad2, proj2_r0j0, proj2_r0j1, proj2_r0j2, 
      proj2_r1j0, proj2_r1j1, proj2_r1j2, proj2_r2j0, proj2_r2j1, proj2_r2j2, 
      proj2_r3j0, proj2_r3j1, proj2_r3j2, proj2_r4j0, proj2_r4j1, proj2_r4j2, 
      proj2_r5j0, proj2_r5j1, proj2_r5j2, proj2_r6j0, proj2_r6j1, proj2_r6j2, 
      proj2_r7j0, proj2_r7j1, proj2_r7j2] <;> ring

private theorem axis_s3 (c : ℝ) (v : V) :
    diagonalAd (axis c) (project 3 v) = project 3 (diagonalAd (axis c) v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [axis_ad0, axis_ad1, axis_ad2, proj3_r0j0, proj3_r0j1, proj3_r0j2, 
      proj3_r1j0, proj3_r1j1, proj3_r1j2, proj3_r2j0, proj3_r2j1, proj3_r2j2, 
      proj3_r3j0, proj3_r3j1, proj3_r3j2, proj3_r4j0, proj3_r4j1, proj3_r4j2, 
      proj3_r5j0, proj3_r5j1, proj3_r5j2, proj3_r6j0, proj3_r6j1, proj3_r6j2, 
      proj3_r7j0, proj3_r7j1, proj3_r7j2] <;> ring

theorem axis_project (s : Fin 4) (c : ℝ) (v : V) :
    diagonalAd (axis c) (project s v) = project s (diagonalAd (axis c) v) := by
  fin_cases s
  · exact axis_s0 c v
  · exact axis_s1 c v
  · exact axis_s2 c v
  · exact axis_s3 c v

private theorem potential_s0 (a b c : ℝ) (v : V) :
    potential a b c (project 0 v) = project 0 (potential a b c v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [potential, PiLp.add_apply, plane_ad0, plane_ad1, plane_ad2, axis_ad0, 
      axis_ad1, axis_ad2, proj0_r0j0, proj0_r0j1, proj0_r0j2, proj0_r1j0, 
      proj0_r1j1, proj0_r1j2, proj0_r2j0, proj0_r2j1, proj0_r2j2, proj0_r3j0, 
      proj0_r3j1, proj0_r3j2, proj0_r4j0, proj0_r4j1, proj0_r4j2, proj0_r5j0, 
      proj0_r5j1, proj0_r5j2, proj0_r6j0, proj0_r6j1, proj0_r6j2, proj0_r7j0, 
      proj0_r7j1, proj0_r7j2, rho1_r0, rho1_r1, rho1_r2, rho1_r3, 
      rho1_r4, rho1_r5, rho1_r6, rho1_r7, rho2_r0, rho2_r1, 
      rho2_r2, rho2_r3, rho2_r4, rho2_r5, rho2_r6, rho2_r7, 
      rho3_r0, rho3_r1, rho3_r2, rho3_r3, rho3_r4, rho3_r5, 
      rho3_r6, rho3_r7] <;> ring

private theorem potential_s1 (a b c : ℝ) (v : V) :
    potential a b c (project 1 v) = project 1 (potential a b c v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [potential, PiLp.add_apply, plane_ad0, plane_ad1, plane_ad2, axis_ad0, 
      axis_ad1, axis_ad2, proj1_r0j0, proj1_r0j1, proj1_r0j2, proj1_r1j0, 
      proj1_r1j1, proj1_r1j2, proj1_r2j0, proj1_r2j1, proj1_r2j2, proj1_r3j0, 
      proj1_r3j1, proj1_r3j2, proj1_r4j0, proj1_r4j1, proj1_r4j2, proj1_r5j0, 
      proj1_r5j1, proj1_r5j2, proj1_r6j0, proj1_r6j1, proj1_r6j2, proj1_r7j0, 
      proj1_r7j1, proj1_r7j2, rho1_r0, rho1_r1, rho1_r2, rho1_r3, 
      rho1_r4, rho1_r5, rho1_r6, rho1_r7, rho2_r0, rho2_r1, 
      rho2_r2, rho2_r3, rho2_r4, rho2_r5, rho2_r6, rho2_r7, 
      rho3_r0, rho3_r1, rho3_r2, rho3_r3, rho3_r4, rho3_r5, 
      rho3_r6, rho3_r7] <;> ring

private theorem potential_s2 (a b c : ℝ) (v : V) :
    potential a b c (project 2 v) = project 2 (potential a b c v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [potential, PiLp.add_apply, plane_ad0, plane_ad1, plane_ad2, axis_ad0, 
      axis_ad1, axis_ad2, proj2_r0j0, proj2_r0j1, proj2_r0j2, proj2_r1j0, 
      proj2_r1j1, proj2_r1j2, proj2_r2j0, proj2_r2j1, proj2_r2j2, proj2_r3j0, 
      proj2_r3j1, proj2_r3j2, proj2_r4j0, proj2_r4j1, proj2_r4j2, proj2_r5j0, 
      proj2_r5j1, proj2_r5j2, proj2_r6j0, proj2_r6j1, proj2_r6j2, proj2_r7j0, 
      proj2_r7j1, proj2_r7j2, rho1_r0, rho1_r1, rho1_r2, rho1_r3, 
      rho1_r4, rho1_r5, rho1_r6, rho1_r7, rho2_r0, rho2_r1, 
      rho2_r2, rho2_r3, rho2_r4, rho2_r5, rho2_r6, rho2_r7, 
      rho3_r0, rho3_r1, rho3_r2, rho3_r3, rho3_r4, rho3_r5, 
      rho3_r6, rho3_r7] <;> ring

private theorem potential_s3 (a b c : ℝ) (v : V) :
    potential a b c (project 3 v) = project 3 (potential a b c v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [potential, PiLp.add_apply, plane_ad0, plane_ad1, plane_ad2, axis_ad0, 
      axis_ad1, axis_ad2, proj3_r0j0, proj3_r0j1, proj3_r0j2, proj3_r1j0, 
      proj3_r1j1, proj3_r1j2, proj3_r2j0, proj3_r2j1, proj3_r2j2, proj3_r3j0, 
      proj3_r3j1, proj3_r3j2, proj3_r4j0, proj3_r4j1, proj3_r4j2, proj3_r5j0, 
      proj3_r5j1, proj3_r5j2, proj3_r6j0, proj3_r6j1, proj3_r6j2, proj3_r7j0, 
      proj3_r7j1, proj3_r7j2, rho1_r0, rho1_r1, rho1_r2, rho1_r3, 
      rho1_r4, rho1_r5, rho1_r6, rho1_r7, rho2_r0, rho2_r1, 
      rho2_r2, rho2_r3, rho2_r4, rho2_r5, rho2_r6, rho2_r7, 
      rho3_r0, rho3_r1, rho3_r2, rho3_r3, rho3_r4, rho3_r5, 
      rho3_r6, rho3_r7] <;> ring

theorem potential_project (s : Fin 4) (a b c : ℝ) (v : V) :
    potential a b c (project s v) = project s (potential a b c v) := by
  fin_cases s
  · exact potential_s0 a b c v
  · exact potential_s1 a b c v
  · exact potential_s2 a b c v
  · exact potential_s3 a b c v

end Input1StepBOperator
