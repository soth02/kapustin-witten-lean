import ZGEEntries192P0
import ZGEEntries192P1
import ZGEEntries192P2
import ZGEEntries192P3
import ZGEEntries192P4
import ZGEEntries192P5
import ZGEEntries192P6
import ZGEEntries192P7
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroBlock35GramEvaluation192
theorem literal_zero_block35_gram_evaluation (t : ℝ) :
    let g00 : ℝ := B557.pev ([3582, 0, -12738, 0, 22516, 0, 15906, 0, -58532, 0, 15906, 0, 22516, 0, -12738, 0, 3582] : List ℤ) t;
    let g01 : ℝ := B557.pev ([0, 0, 0, -153600, 0, 153600, 0, 307200, 0, -307200, 0, -153600, 0, 153600] : List ℤ) t;
    let g03 : ℝ := B557.pev ([-7200, 0, -86400, 0, 201600, 0, 86400, 0, -388800, 0, 86400, 0, 201600, 0, -86400, 0, -7200] : List ℤ) t;
    let g11 : ℝ := B557.pev ([7164, 0, 103980, 0, -61816, 0, 307860, 0, 907640, 0, 307860, 0, -61816, 0, 103980, 0, 7164] : List ℤ) t;
    let g13 : ℝ := B557.pev ([0, 0, 0, -307200, 0, 307200, 0, 614400, 0, -614400, 0, -307200, 0, 307200] : List ℤ) t;
    let g22 : ℝ := B557.pev ([3582, 0, -5610, 0, 84292, 0, 211530, 0, 223420, 0, 211530, 0, 84292, 0, -5610, 0, 3582] : List ℤ) t;
    let g33 : ℝ := B557.pev ([14364, 0, 60348, 0, 1374440, 0, 1568004, 0, 453752, 0, 1568004, 0, 1374440, 0, 60348, 0, 14364] : List ℤ) t;
    let H : Matrix (Fin 4) (Fin 4) ℝ :=
      ![![g00, g01, 0, g03], ![g01, g11, 0, g13],
        ![0, 0, g22, 0], ![g03, g13, 0, g33]];
    (∀ i j : Fin 4,
      (100 : ℝ) * CPhysZeroEncodedBlock3Products180.gram t
        (Fin.castAdd 4 i) (Fin.castAdd 4 j) = H i j) ∧
    (∀ i j : Fin 4,
      (100 : ℝ) * CPhysZeroEncodedBlock3Products180.gram t
        (Fin.natAdd 4 i) (Fin.natAdd 4 j) = H i j) := by
  intro g00 g01 g03 g11 g13 g22 g33 H
  refine ⟨fun i j => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j
    · exact e00 t
    · exact e01 t
    · exact e02 t
    · exact e03 t
    · exact e10 t
    · exact e11 t
    · exact e12 t
    · exact e13 t
    · exact e20 t
    · exact e21 t
    · exact e22 t
    · exact e23 t
    · exact e30 t
    · exact e31 t
    · exact e32 t
    · exact e33 t
  · fin_cases i <;> fin_cases j
    · exact e44 t
    · exact e45 t
    · exact e46 t
    · exact e47 t
    · exact e54 t
    · exact e55 t
    · exact e56 t
    · exact e57 t
    · exact e64 t
    · exact e65 t
    · exact e66 t
    · exact e67 t
    · exact e74 t
    · exact e75 t
    · exact e76 t
    · exact e77 t
end CPhysZeroBlock35GramEvaluation192
