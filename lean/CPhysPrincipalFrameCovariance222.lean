import CPhysFramePeriodicity057
import CPhysRodriguesExponential057
import CPhysFrameTranspose132
import CPhysOutputFrameCommutators134
set_option autoImplicit false
open KWCPhys363 KWCPhysFrame007 CPhysOutputFrameCommutators134
open scoped Matrix
namespace CPhysPrincipalFrameCovariance222

/-- Original slot Rodrigues polynomial; parameters are cosine and sine. -/
noncomputable def slotPoly (c t : ℝ) : Mat8 :=
  (1 : Mat8) + t • j + (1 - c) • (j * j)

theorem slot_Nx_row0 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nx) 0 k =
      ((c • Nx + t • Nw) * slotPoly c t) 0 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nx_row1 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nx) 1 k =
      ((c • Nx + t • Nw) * slotPoly c t) 1 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nx_row2 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nx) 2 k =
      ((c • Nx + t • Nw) * slotPoly c t) 2 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nx_row3 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nx) 3 k =
      ((c • Nx + t • Nw) * slotPoly c t) 3 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nx_row4 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nx) 4 k =
      ((c • Nx + t • Nw) * slotPoly c t) 4 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nx_row5 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nx) 5 k =
      ((c • Nx + t • Nw) * slotPoly c t) 5 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nx_row6 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nx) 6 k =
      ((c • Nx + t • Nw) * slotPoly c t) 6 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nx_row7 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nx) 7 k =
      ((c • Nx + t • Nw) * slotPoly c t) 7 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nx_intertwine (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) :
    slotPoly c t * Nx = (c • Nx + t • Nw) * slotPoly c t := by
  ext i k
  fin_cases i
  · exact slot_Nx_row0 c t hc k
  · exact slot_Nx_row1 c t hc k
  · exact slot_Nx_row2 c t hc k
  · exact slot_Nx_row3 c t hc k
  · exact slot_Nx_row4 c t hc k
  · exact slot_Nx_row5 c t hc k
  · exact slot_Nx_row6 c t hc k
  · exact slot_Nx_row7 c t hc k

theorem slot_Nw_row0 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nw) 0 k =
      (((-t) • Nx + c • Nw) * slotPoly c t) 0 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nw_row1 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nw) 1 k =
      (((-t) • Nx + c • Nw) * slotPoly c t) 1 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nw_row2 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nw) 2 k =
      (((-t) • Nx + c • Nw) * slotPoly c t) 2 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nw_row3 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nw) 3 k =
      (((-t) • Nx + c • Nw) * slotPoly c t) 3 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nw_row4 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nw) 4 k =
      (((-t) • Nx + c • Nw) * slotPoly c t) 4 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nw_row5 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nw) 5 k =
      (((-t) • Nx + c • Nw) * slotPoly c t) 5 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nw_row6 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nw) 6 k =
      (((-t) • Nx + c • Nw) * slotPoly c t) 6 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nw_row7 (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) (k : Fin 8) :
    (slotPoly c t * Nw) 7 k =
      (((-t) • Nx + c • Nw) * slotPoly c t) 7 k := by
  fin_cases k <;>
    simp [slotPoly, Matrix.mul_apply, Fin.sum_univ_eight, Matrix.one_apply,
      Nx, Nw, signedMatrix,
      j_entry0_0, j_entry0_1, j_entry0_2, j_entry0_3, j_entry0_4, j_entry0_5, j_entry0_6, j_entry0_7,
      j_entry1_0, j_entry1_1, j_entry1_2, j_entry1_3, j_entry1_4, j_entry1_5, j_entry1_6, j_entry1_7,
      j_entry2_0, j_entry2_1, j_entry2_2, j_entry2_3, j_entry2_4, j_entry2_5, j_entry2_6, j_entry2_7,
      j_entry3_0, j_entry3_1, j_entry3_2, j_entry3_3, j_entry3_4, j_entry3_5, j_entry3_6, j_entry3_7,
      j_entry4_0, j_entry4_1, j_entry4_2, j_entry4_3, j_entry4_4, j_entry4_5, j_entry4_6, j_entry4_7,
      j_entry5_0, j_entry5_1, j_entry5_2, j_entry5_3, j_entry5_4, j_entry5_5, j_entry5_6, j_entry5_7,
      j_entry6_0, j_entry6_1, j_entry6_2, j_entry6_3, j_entry6_4, j_entry6_5, j_entry6_6, j_entry6_7,
      j_entry7_0, j_entry7_1, j_entry7_2, j_entry7_3, j_entry7_4, j_entry7_5, j_entry7_6, j_entry7_7] <;>
    nlinarith [hc]

theorem slot_Nw_intertwine (c t : ℝ) (hc : c ^ 2 + t ^ 2 = 1) :
    slotPoly c t * Nw = ((-t) • Nx + c • Nw) * slotPoly c t := by
  ext i k
  fin_cases i
  · exact slot_Nw_row0 c t hc k
  · exact slot_Nw_row1 c t hc k
  · exact slot_Nw_row2 c t hc k
  · exact slot_Nw_row3 c t hc k
  · exact slot_Nw_row4 c t hc k
  · exact slot_Nw_row5 c t hc k
  · exact slot_Nw_row6 c t hc k
  · exact slot_Nw_row7 c t hc k

theorem kr_add_left222 (B E : Mat8) (D : Mat3) :
    kr (B + E) D = kr B D + kr E D := by
  ext i k
  exact add_mul _ _ _

theorem kr_smul_left222 (a : ℝ) (B : Mat8) (D : Mat3) :
    kr (a • B) D = a • kr B D := by
  ext i k
  exact mul_assoc _ _ _

theorem slot_factor_literal (φ : ℝ) :
    NormedSpace.exp ℝ (φ • (G - L)) =
      kr (slotPoly (Real.cos φ) (Real.sin φ)) 1 := by
  rw [CPhysRodriguesExponential057.slot_factor_exp, G, add_sub_cancel_right,
    pow_two, kr_mul, Matrix.one_mul]
  simp only [slotPoly, kr_add_left222, kr_smul_left222, kr_one_one]

/-- The accepted fibre polynomial, retained in the original Mat24 carrier. -/
noncomputable def fibrePoly (φ : ℝ) : Mat24 :=
  1 + Real.sin φ • L + (1 - Real.cos φ) • L ^ 2

theorem U_polynomial (φ : ℝ) :
    U φ = kr (slotPoly (Real.cos φ) (Real.sin φ)) 1 * fibrePoly φ := by
  rw [CPhysFramePeriodicity057.U_factor, slot_factor_literal,
    CPhysRodriguesExponential057.fibre_factor_exp]
  rfl

theorem fibre_X_commute (φ : ℝ) : fibrePoly φ * X = X * fibrePoly φ := by
  have h2 : L ^ 2 * X = X * L ^ 2 := by
    rw [pow_two, mul_assoc, ← X_L_commute, ← mul_assoc,
      ← X_L_commute, mul_assoc]
  simp only [fibrePoly, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, ← X_L_commute, h2]

theorem fibre_Y_commute (φ : ℝ) : fibrePoly φ * Y = Y * fibrePoly φ := by
  have h2 : L ^ 2 * Y = Y * L ^ 2 := by
    rw [pow_two, mul_assoc, ← Y_L_commute, ← mul_assoc,
      ← Y_L_commute, mul_assoc]
  simp only [fibrePoly, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, ← Y_L_commute, h2]

theorem fibre_L_commute (φ : ℝ) : fibrePoly φ * L = L * fibrePoly φ := by
  simp only [fibrePoly, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, pow_two, mul_assoc]

theorem slot_X_intertwine (φ : ℝ) :
    kr (slotPoly (Real.cos φ) (Real.sin φ)) 1 * X =
      (Real.cos φ • X + Real.sin φ • Y) *
        kr (slotPoly (Real.cos φ) (Real.sin φ)) 1 := by
  rw [X, kr_mul, Matrix.one_mul,
    slot_Nx_intertwine _ _ (by nlinarith [Real.sin_sq_add_cos_sq φ])]
  simp only [X, Y, add_mul, smul_mul_assoc, kr_add_left222, kr_smul_left222,
    kr_mul, Matrix.one_mul]

theorem slot_Y_intertwine (φ : ℝ) :
    kr (slotPoly (Real.cos φ) (Real.sin φ)) 1 * Y =
      ((-Real.sin φ) • X + Real.cos φ • Y) *
        kr (slotPoly (Real.cos φ) (Real.sin φ)) 1 := by
  rw [Y, kr_mul, Matrix.one_mul,
    slot_Nw_intertwine _ _ (by nlinarith [Real.sin_sq_add_cos_sq φ])]
  simp only [X, Y, add_mul, smul_mul_assoc, kr_add_left222, kr_smul_left222,
    kr_mul, Matrix.one_mul]

theorem U_X_intertwine (φ : ℝ) :
    U φ * X = (Real.cos φ • X + Real.sin φ • Y) * U φ := by
  rw [U_polynomial, mul_assoc, fibre_X_commute, ← mul_assoc,
    slot_X_intertwine, mul_assoc]

theorem U_Y_intertwine (φ : ℝ) :
    U φ * Y = ((-Real.sin φ) • X + Real.cos φ • Y) * U φ := by
  rw [U_polynomial, mul_assoc, fibre_Y_commute, ← mul_assoc,
    slot_Y_intertwine, mul_assoc]

theorem U_L_commute (φ : ℝ) : U φ * L = L * U φ := by
  have hs : kr (slotPoly (Real.cos φ) (Real.sin φ)) 1 * L =
      L * kr (slotPoly (Real.cos φ) (Real.sin φ)) 1 := by
    rw [L, kr_mul, kr_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  rw [U_polynomial, mul_assoc, fibre_L_commute, ← mul_assoc, hs, mul_assoc]

theorem U_mul_Uinv (φ : ℝ) : U φ * Uinv φ = (1 : Mat24) := by
  rw [CPhysFrameTranspose132.Uinv_eq_transpose]
  exact (CPhysFrameTranspose132.U_orthogonal φ).2

theorem U_X_covariance (φ : ℝ) :
    U φ * X * Uinv φ = Real.cos φ • X + Real.sin φ • Y := by
  rw [U_X_intertwine, mul_assoc, U_mul_Uinv, mul_one]

theorem U_Y_covariance (φ : ℝ) :
    U φ * Y * Uinv φ = (-Real.sin φ) • X + Real.cos φ • Y := by
  rw [U_Y_intertwine, mul_assoc, U_mul_Uinv, mul_one]

theorem Uinv_L_commute (φ : ℝ) : Uinv φ * L = L * Uinv φ := by
  rw [CPhysFrameTranspose132.Uinv_eq_transpose, CPhysFrameTranspose132.U_transpose]
  exact U_L_commute (-φ)

/-- Exact frozen target. Height guards are retained even though the algebra is total. -/
theorem literal_principal_frame_covariance
    (h φ : ℝ) (hh0 : 0 < h) (hh1 : h < 1) :
    U φ * M h * Uinv φ =
      h • (1 : Mat24) + s h • (Real.cos φ • X + Real.sin φ • Y) ∧
    U φ * A h * Uinv φ =
      p h • (1 : Mat24) - (h * s h) •
        (Real.cos φ • X + Real.sin φ • Y) ∧
    U φ * C h * Uinv φ =
      (s h)⁻¹ • ((-Real.sin φ) • X + Real.cos φ • Y) ∧
    Uinv φ * L = L * Uinv φ := by
  refine ⟨?_, ?_, ?_, Uinv_L_commute φ⟩
  · simp only [M, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, U_mul_Uinv, U_X_covariance]
  · simp only [A, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      mul_one, U_mul_Uinv, U_X_covariance]
  · simp only [C, mul_smul_comm, smul_mul_assoc, U_Y_covariance]

end CPhysPrincipalFrameCovariance222
