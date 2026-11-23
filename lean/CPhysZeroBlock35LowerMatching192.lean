import ZC35E00
import ZC35E01
import ZC35E02
import ZC35E03
import ZC35E10
import ZC35E11
import ZC35E12
import ZC35E13
import ZC35E20
import ZC35E21
import ZC35E22
import ZC35E23
import ZC35E30
import ZC35E31
import ZC35E32
import ZC35E33
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroBlock35LowerMatching192
theorem literal_zero_block35_value_entries
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (i j : Fin 4) :
    let kappa3 : Fin 4 → Fin (24 + 24) := ![32, 33, 34, 35];
    let kappa5 : Fin 4 → Fin (24 + 24) := ![38, 39, 40, 41];
    B557.pev (B557.pget BZB.P_zbg3 (4 + i.val) (4 + j.val)) t =
      (1600 : ℝ) * CPhysZeroEncodedBlock3Matching180.physical t
        (kappa3 i) (kappa3 j) ∧
    B557.pev (B557.pget BZB.P_zbg5 (4 + i.val) (4 + j.val)) t =
      (1600 : ℝ) * CPhysZeroEncodedBlock3Matching180.physical t
        (kappa5 i) (kappa5 j) := by
  intro kappa3 kappa5
  fin_cases i <;> fin_cases j
  · exact ⟨CPhysZeroEncodedBlock3Matching180.actual_lower_3_4_4 t ht0 ht1, entry_5_00 t ht0 ht1⟩
  · exact ⟨CPhysZeroEncodedBlock3Matching180.actual_lower_3_4_5 t ht0 ht1, entry_5_01 t ht0 ht1⟩
  · exact ⟨entry_3_02 t ht0 ht1, entry_5_02 t ht0 ht1⟩
  · exact ⟨entry_3_03 t ht0 ht1, entry_5_03 t ht0 ht1⟩
  · exact ⟨entry_3_10 t ht0 ht1, entry_5_10 t ht0 ht1⟩
  · exact ⟨entry_3_11 t ht0 ht1, entry_5_11 t ht0 ht1⟩
  · exact ⟨entry_3_12 t ht0 ht1, entry_5_12 t ht0 ht1⟩
  · exact ⟨entry_3_13 t ht0 ht1, entry_5_13 t ht0 ht1⟩
  · exact ⟨entry_3_20 t ht0 ht1, entry_5_20 t ht0 ht1⟩
  · exact ⟨entry_3_21 t ht0 ht1, entry_5_21 t ht0 ht1⟩
  · exact ⟨entry_3_22 t ht0 ht1, entry_5_22 t ht0 ht1⟩
  · exact ⟨entry_3_23 t ht0 ht1, entry_5_23 t ht0 ht1⟩
  · exact ⟨entry_3_30 t ht0 ht1, entry_5_30 t ht0 ht1⟩
  · exact ⟨entry_3_31 t ht0 ht1, entry_5_31 t ht0 ht1⟩
  · exact ⟨entry_3_32 t ht0 ht1, entry_5_32 t ht0 ht1⟩
  · exact ⟨entry_3_33 t ht0 ht1, entry_5_33 t ht0 ht1⟩
end CPhysZeroBlock35LowerMatching192
