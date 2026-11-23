import Input1StepBFiniteElim
set_option autoImplicit false
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
namespace Input1StepBOperator

private theorem gamma1_s0 (v : V) : gamma1 (project 0 v) = project 0 (gamma1 v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [proj0_r0j0, proj0_r0j1, proj0_r0j2, proj0_r1j0, proj0_r1j1, proj0_r1j2, proj0_r2j0, proj0_r2j1, proj0_r2j2, proj0_r3j0, proj0_r3j1, proj0_r3j2, proj0_r4j0, proj0_r4j1, proj0_r4j2, proj0_r5j0, proj0_r5j1, proj0_r5j2, proj0_r6j0, proj0_r6j1, proj0_r6j2, proj0_r7j0, proj0_r7j1, proj0_r7j2, gamma1_r0, gamma1_r1, gamma1_r2, gamma1_r3, gamma1_r4, gamma1_r5, gamma1_r6, gamma1_r7] <;> ring

private theorem gamma1_s1 (v : V) : gamma1 (project 1 v) = project 1 (gamma1 v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [proj1_r0j0, proj1_r0j1, proj1_r0j2, proj1_r1j0, proj1_r1j1, proj1_r1j2, proj1_r2j0, proj1_r2j1, proj1_r2j2, proj1_r3j0, proj1_r3j1, proj1_r3j2, proj1_r4j0, proj1_r4j1, proj1_r4j2, proj1_r5j0, proj1_r5j1, proj1_r5j2, proj1_r6j0, proj1_r6j1, proj1_r6j2, proj1_r7j0, proj1_r7j1, proj1_r7j2, gamma1_r0, gamma1_r1, gamma1_r2, gamma1_r3, gamma1_r4, gamma1_r5, gamma1_r6, gamma1_r7] <;> ring

private theorem gamma1_s2 (v : V) : gamma1 (project 2 v) = project 2 (gamma1 v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [proj2_r0j0, proj2_r0j1, proj2_r0j2, proj2_r1j0, proj2_r1j1, proj2_r1j2, proj2_r2j0, proj2_r2j1, proj2_r2j2, proj2_r3j0, proj2_r3j1, proj2_r3j2, proj2_r4j0, proj2_r4j1, proj2_r4j2, proj2_r5j0, proj2_r5j1, proj2_r5j2, proj2_r6j0, proj2_r6j1, proj2_r6j2, proj2_r7j0, proj2_r7j1, proj2_r7j2, gamma1_r0, gamma1_r1, gamma1_r2, gamma1_r3, gamma1_r4, gamma1_r5, gamma1_r6, gamma1_r7] <;> ring

private theorem gamma1_s3 (v : V) : gamma1 (project 3 v) = project 3 (gamma1 v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [proj3_r0j0, proj3_r0j1, proj3_r0j2, proj3_r1j0, proj3_r1j1, proj3_r1j2, proj3_r2j0, proj3_r2j1, proj3_r2j2, proj3_r3j0, proj3_r3j1, proj3_r3j2, proj3_r4j0, proj3_r4j1, proj3_r4j2, proj3_r5j0, proj3_r5j1, proj3_r5j2, proj3_r6j0, proj3_r6j1, proj3_r6j2, proj3_r7j0, proj3_r7j1, proj3_r7j2, gamma1_r0, gamma1_r1, gamma1_r2, gamma1_r3, gamma1_r4, gamma1_r5, gamma1_r6, gamma1_r7] <;> ring

theorem gamma1_project (s : Fin 4) (v : V) : gamma1 (project s v) = project s (gamma1 v) := by
  fin_cases s
  · exact gamma1_s0 v
  · exact gamma1_s1 v
  · exact gamma1_s2 v
  · exact gamma1_s3 v

private theorem gamma2_s0 (v : V) : gamma2 (project 0 v) = project 0 (gamma2 v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [proj0_r0j0, proj0_r0j1, proj0_r0j2, proj0_r1j0, proj0_r1j1, proj0_r1j2, proj0_r2j0, proj0_r2j1, proj0_r2j2, proj0_r3j0, proj0_r3j1, proj0_r3j2, proj0_r4j0, proj0_r4j1, proj0_r4j2, proj0_r5j0, proj0_r5j1, proj0_r5j2, proj0_r6j0, proj0_r6j1, proj0_r6j2, proj0_r7j0, proj0_r7j1, proj0_r7j2, gamma2_r0, gamma2_r1, gamma2_r2, gamma2_r3, gamma2_r4, gamma2_r5, gamma2_r6, gamma2_r7] <;> ring

private theorem gamma2_s1 (v : V) : gamma2 (project 1 v) = project 1 (gamma2 v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [proj1_r0j0, proj1_r0j1, proj1_r0j2, proj1_r1j0, proj1_r1j1, proj1_r1j2, proj1_r2j0, proj1_r2j1, proj1_r2j2, proj1_r3j0, proj1_r3j1, proj1_r3j2, proj1_r4j0, proj1_r4j1, proj1_r4j2, proj1_r5j0, proj1_r5j1, proj1_r5j2, proj1_r6j0, proj1_r6j1, proj1_r6j2, proj1_r7j0, proj1_r7j1, proj1_r7j2, gamma2_r0, gamma2_r1, gamma2_r2, gamma2_r3, gamma2_r4, gamma2_r5, gamma2_r6, gamma2_r7] <;> ring

private theorem gamma2_s2 (v : V) : gamma2 (project 2 v) = project 2 (gamma2 v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [proj2_r0j0, proj2_r0j1, proj2_r0j2, proj2_r1j0, proj2_r1j1, proj2_r1j2, proj2_r2j0, proj2_r2j1, proj2_r2j2, proj2_r3j0, proj2_r3j1, proj2_r3j2, proj2_r4j0, proj2_r4j1, proj2_r4j2, proj2_r5j0, proj2_r5j1, proj2_r5j2, proj2_r6j0, proj2_r6j1, proj2_r6j2, proj2_r7j0, proj2_r7j1, proj2_r7j2, gamma2_r0, gamma2_r1, gamma2_r2, gamma2_r3, gamma2_r4, gamma2_r5, gamma2_r6, gamma2_r7] <;> ring

private theorem gamma2_s3 (v : V) : gamma2 (project 3 v) = project 3 (gamma2 v) := by
  apply ext_rows <;> apply all_lie <;>
    simp only [proj3_r0j0, proj3_r0j1, proj3_r0j2, proj3_r1j0, proj3_r1j1, proj3_r1j2, proj3_r2j0, proj3_r2j1, proj3_r2j2, proj3_r3j0, proj3_r3j1, proj3_r3j2, proj3_r4j0, proj3_r4j1, proj3_r4j2, proj3_r5j0, proj3_r5j1, proj3_r5j2, proj3_r6j0, proj3_r6j1, proj3_r6j2, proj3_r7j0, proj3_r7j1, proj3_r7j2, gamma2_r0, gamma2_r1, gamma2_r2, gamma2_r3, gamma2_r4, gamma2_r5, gamma2_r6, gamma2_r7] <;> ring

theorem gamma2_project (s : Fin 4) (v : V) : gamma2 (project s v) = project s (gamma2 v) := by
  fin_cases s
  · exact gamma2_s0 v
  · exact gamma2_s1 v
  · exact gamma2_s2 v
  · exact gamma2_s3 v

end Input1StepBOperator
