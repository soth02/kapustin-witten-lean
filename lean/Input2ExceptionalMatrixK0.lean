import Input2ExceptionalMinors

set_option autoImplicit false
open scoped Matrix
open Input2IntervalPolynomial
namespace Input2ExceptionalMatrixK0

noncomputable def entry00 : List ℤ :=
  [281250, 0, 3717750, 0, 24126998, 0, 94362750, 0, 239992758, 0, 413919500, 0, 495197988, 0, 413919500, 0, 239992758, 0, 94362750, 0, 24126998, 0, 3717750, 0, 281250]

noncomputable def entry01 : List ℤ :=
  [0, 0, -500000, 0, -2000000, 0, -1500000, 0, 4000000, 0, 7000000, 0, 0, 0, -7000000, 0, -4000000, 0, 1500000, 0, 2000000, 0, 500000]

noncomputable def entry02 : List ℤ :=
  [0, 250000, 0, 2695000, 0, 11763000, 0, 28428000, 0, 37906000, 0, 18796000, 0, -18796000, 0, -37906000, 0, -28428000, 0, -11763000, 0, -2695000, 0, -250000]

noncomputable def entry03 : List ℤ :=
  [0, -250000, 0, -750000, 0, 250000, 0, 2750000, 0, 1500000, 0, -3500000, 0, -3500000, 0, 1500000, 0, 2750000, 0, 250000, 0, -750000, 0, -250000]

noncomputable def entry11 : List ℤ :=
  [140625, 0, 910375, 0, 3214096, 0, 8621019, 0, 24728007, 0, 54747390, 0, 71276976, 0, 54747390, 0, 24728007, 0, 8621019, 0, 3214096, 0, 910375, 0, 140625]

noncomputable def entry12 : List ℤ :=
  [0, -250000, 0, -2750000, 0, -9750000, 0, -13250000, 0, 1500000, 0, 24500000, 0, 24500000, 0, 1500000, 0, -13250000, 0, -9750000, 0, -2750000, 0, -250000]

noncomputable def entry13 : List ℤ :=
  [0, 0, 0, 245500, 0, 1540500, 0, 4804000, 0, 7624000, 0, 4115000, 0, -4115000, 0, -7624000, 0, -4804000, 0, -1540500, 0, -245500]

noncomputable def entry22 : List ℤ :=
  [531250, 0, 3827750, 0, 13671238, 0, 25415966, 0, 46625894, 0, 102074172, 0, 127707460, 0, 102074172, 0, 46625894, 0, 25415966, 0, 13671238, 0, 3827750, 0, 531250]

noncomputable def entry23 : List ℤ :=
  [-250000, 0, -2000000, 0, -5000000, 0, -2000000, 0, 10750000, 0, 16000000, 0, 0, 0, -16000000, 0, -10750000, 0, 2000000, 0, 5000000, 0, 2000000, 0, 250000]

noncomputable def entry33 : List ℤ :=
  [140625, 0, 919375, 0, 2976100, 0, -1315645, 0, -10377289, 0, 4789486, 0, 5734696, 0, 4789486, 0, -10377289, 0, -1315645, 0, 2976100, 0, 919375, 0, 140625]

noncomputable def table : Fin 4 → Fin 4 → List ℤ :=
  ![![entry00, entry01, entry02, entry03],
    ![entry01, entry11, entry12, entry13],
    ![entry02, entry12, entry22, entry23],
    ![entry03, entry13, entry23, entry33]]

noncomputable def matrix (t : ℝ) : Fin 4 → Fin 4 → ℝ := fun i j => value t (table i j)

theorem symmetric (t : ℝ) (i j : Fin 4) : matrix t i j = matrix t j i := by
  fin_cases i <;> fin_cases j <;> rfl

end Input2ExceptionalMatrixK0
