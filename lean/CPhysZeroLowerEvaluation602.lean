import CPhysZeroLowerCoefficients602
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroLowerCoefficients602
noncomputable def N (i : Fin 24) (j : Fin 4) : List ℤ := B557.padd (B557.psc (Z0 i j) cp0) (B557.padd (B557.psc (Z1 i j) cp1) (B557.padd (B557.psc (Z2 i j) cp2) (B557.padd (B557.psc (Z3 i j) cp3) (B557.padd (B557.psc (Z4 i j) cp4) (B557.padd (B557.psc (Z5 i j) cp5) (B557.padd (B557.psc (Z6 i j) cp6) (B557.padd (B557.psc (Z7 i j) cp7) (B557.padd (B557.psc (Z8 i j) cp8) ([])))))))))
noncomputable def Np (i : Fin 24) (j : Fin 4) : List ℤ := B557.padd (B557.psc (Z0 i j) cpp0) (B557.padd (B557.psc (Z1 i j) cpp1) (B557.padd (B557.psc (Z2 i j) cpp2) (B557.padd (B557.psc (Z3 i j) cpp3) (B557.padd (B557.psc (Z4 i j) cpp4) (B557.padd (B557.psc (Z5 i j) cpp5) (B557.padd (B557.psc (Z6 i j) cpp6) (B557.padd (B557.psc (Z7 i j) cpp7) (B557.padd (B557.psc (Z8 i j) cpp8) ([])))))))))
noncomputable def Nev (t : ℝ) : Matrix (Fin 24) (Fin 4) ℝ := fun i j => B557.pev (N i j) t
noncomputable def Npev (t : ℝ) : Matrix (Fin 24) (Fin 4) ℝ := fun i j => B557.pev (Np i j) t
noncomputable def Nlit : Fin 24 → Fin 4 → List ℤ := ![![[0, -6, 0, -14, 0, 14, 0, 6, 0], [0, 0, -24, 0, -80, 0, -24, 0, 0], [-12, 0, 48, 0, -72, 0, 48, 0, -12], [0, 24, 0, -72, 0, 72, 0, -24, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 12, 0, -36, 0, 36, 0, -12, 0], [-6, 0, 24, 0, -36, 0, 24, 0, -6], [6, 0, 48, 0, 20, 0, 48, 0, 6], [0, -18, 0, -42, 0, 42, 0, 18, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 6, 0, 14, 0, -14, 0, -6, 0], [0, -24, 0, 72, 0, -72, 0, 24, 0], [-12, 0, 48, 0, -72, 0, 48, 0, -12]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[6, 0, -24, 0, 36, 0, -24, 0, 6], [0, 12, 0, -36, 0, 36, 0, -12, 0], [0, -18, 0, -42, 0, 42, 0, 18, 0], [-6, 0, -72, 0, -100, 0, -72, 0, -6]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[-6, 0, 24, 0, -36, 0, 24, 0, -6], [0, -12, 0, 36, 0, -36, 0, 12, 0], [0, 18, 0, 42, 0, -42, 0, -18, 0], [6, 0, 72, 0, 100, 0, 72, 0, 6]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 12, 0, -36, 0, 36, 0, -12, 0], [-6, 0, 24, 0, -36, 0, 24, 0, -6], [6, 0, 48, 0, 20, 0, 48, 0, 6], [0, -18, 0, -42, 0, 42, 0, 18, 0]]]
noncomputable def Nplit : Fin 24 → Fin 4 → List ℤ := ![![[-6, 0, -42, 0, 70, 0, 42, 0], [0, -48, 0, -320, 0, -144, 0, 0], [0, 96, 0, -288, 0, 288, 0, -96], [24, 0, -216, 0, 360, 0, -168, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[12, 0, -108, 0, 180, 0, -84, 0], [0, 48, 0, -144, 0, 144, 0, -48], [0, 96, 0, 80, 0, 288, 0, 48], [-18, 0, -126, 0, 210, 0, 126, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [6, 0, 42, 0, -70, 0, -42, 0], [-24, 0, 216, 0, -360, 0, 168, 0], [0, 96, 0, -288, 0, 288, 0, -96]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, -48, 0, 144, 0, -144, 0, 48], [12, 0, -108, 0, 180, 0, -84, 0], [-18, 0, -126, 0, 210, 0, 126, 0], [0, -144, 0, -400, 0, -432, 0, -48]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 48, 0, -144, 0, 144, 0, -48], [-12, 0, 108, 0, -180, 0, 84, 0], [18, 0, 126, 0, -210, 0, -126, 0], [0, 144, 0, 400, 0, 432, 0, 48]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[12, 0, -108, 0, 180, 0, -84, 0], [0, 48, 0, -144, 0, 144, 0, -48], [0, 96, 0, 80, 0, 288, 0, 48], [-18, 0, -126, 0, 210, 0, 126, 0]]]
theorem N_row0 : (fun j => N 0 j) = Nlit 0 := by decide +kernel
theorem Np_row0 : (fun j => Np 0 j) = Nplit 0 := by decide +kernel
theorem N_row1 : (fun j => N 1 j) = Nlit 1 := by decide +kernel
theorem Np_row1 : (fun j => Np 1 j) = Nplit 1 := by decide +kernel
theorem N_row2 : (fun j => N 2 j) = Nlit 2 := by decide +kernel
theorem Np_row2 : (fun j => Np 2 j) = Nplit 2 := by decide +kernel
theorem N_row3 : (fun j => N 3 j) = Nlit 3 := by decide +kernel
theorem Np_row3 : (fun j => Np 3 j) = Nplit 3 := by decide +kernel
theorem N_row4 : (fun j => N 4 j) = Nlit 4 := by decide +kernel
theorem Np_row4 : (fun j => Np 4 j) = Nplit 4 := by decide +kernel
theorem N_row5 : (fun j => N 5 j) = Nlit 5 := by decide +kernel
theorem Np_row5 : (fun j => Np 5 j) = Nplit 5 := by decide +kernel
theorem N_row6 : (fun j => N 6 j) = Nlit 6 := by decide +kernel
theorem Np_row6 : (fun j => Np 6 j) = Nplit 6 := by decide +kernel
theorem N_row7 : (fun j => N 7 j) = Nlit 7 := by decide +kernel
theorem Np_row7 : (fun j => Np 7 j) = Nplit 7 := by decide +kernel
theorem N_row8 : (fun j => N 8 j) = Nlit 8 := by decide +kernel
theorem Np_row8 : (fun j => Np 8 j) = Nplit 8 := by decide +kernel
theorem N_row9 : (fun j => N 9 j) = Nlit 9 := by decide +kernel
theorem Np_row9 : (fun j => Np 9 j) = Nplit 9 := by decide +kernel
theorem N_row10 : (fun j => N 10 j) = Nlit 10 := by decide +kernel
theorem Np_row10 : (fun j => Np 10 j) = Nplit 10 := by decide +kernel
theorem N_row11 : (fun j => N 11 j) = Nlit 11 := by decide +kernel
theorem Np_row11 : (fun j => Np 11 j) = Nplit 11 := by decide +kernel
theorem N_row12 : (fun j => N 12 j) = Nlit 12 := by decide +kernel
theorem Np_row12 : (fun j => Np 12 j) = Nplit 12 := by decide +kernel
theorem N_row13 : (fun j => N 13 j) = Nlit 13 := by decide +kernel
theorem Np_row13 : (fun j => Np 13 j) = Nplit 13 := by decide +kernel
theorem N_row14 : (fun j => N 14 j) = Nlit 14 := by decide +kernel
theorem Np_row14 : (fun j => Np 14 j) = Nplit 14 := by decide +kernel
theorem N_row15 : (fun j => N 15 j) = Nlit 15 := by decide +kernel
theorem Np_row15 : (fun j => Np 15 j) = Nplit 15 := by decide +kernel
theorem N_row16 : (fun j => N 16 j) = Nlit 16 := by decide +kernel
theorem Np_row16 : (fun j => Np 16 j) = Nplit 16 := by decide +kernel
theorem N_row17 : (fun j => N 17 j) = Nlit 17 := by decide +kernel
theorem Np_row17 : (fun j => Np 17 j) = Nplit 17 := by decide +kernel
theorem N_row18 : (fun j => N 18 j) = Nlit 18 := by decide +kernel
theorem Np_row18 : (fun j => Np 18 j) = Nplit 18 := by decide +kernel
theorem N_row19 : (fun j => N 19 j) = Nlit 19 := by decide +kernel
theorem Np_row19 : (fun j => Np 19 j) = Nplit 19 := by decide +kernel
theorem N_row20 : (fun j => N 20 j) = Nlit 20 := by decide +kernel
theorem Np_row20 : (fun j => Np 20 j) = Nplit 20 := by decide +kernel
theorem N_row21 : (fun j => N 21 j) = Nlit 21 := by decide +kernel
theorem Np_row21 : (fun j => Np 21 j) = Nplit 21 := by decide +kernel
theorem N_row22 : (fun j => N 22 j) = Nlit 22 := by decide +kernel
theorem Np_row22 : (fun j => Np 22 j) = Nplit 22 := by decide +kernel
theorem N_row23 : (fun j => N 23 j) = Nlit 23 := by decide +kernel
theorem Np_row23 : (fun j => Np 23 j) = Nplit 23 := by decide +kernel
theorem N_literal : N = Nlit := by
  funext i
  fin_cases i
  · exact N_row0
  · exact N_row1
  · exact N_row2
  · exact N_row3
  · exact N_row4
  · exact N_row5
  · exact N_row6
  · exact N_row7
  · exact N_row8
  · exact N_row9
  · exact N_row10
  · exact N_row11
  · exact N_row12
  · exact N_row13
  · exact N_row14
  · exact N_row15
  · exact N_row16
  · exact N_row17
  · exact N_row18
  · exact N_row19
  · exact N_row20
  · exact N_row21
  · exact N_row22
  · exact N_row23
theorem Np_literal : Np = Nplit := by
  funext i
  fin_cases i
  · exact Np_row0
  · exact Np_row1
  · exact Np_row2
  · exact Np_row3
  · exact Np_row4
  · exact Np_row5
  · exact Np_row6
  · exact Np_row7
  · exact Np_row8
  · exact Np_row9
  · exact Np_row10
  · exact Np_row11
  · exact Np_row12
  · exact Np_row13
  · exact Np_row14
  · exact Np_row15
  · exact Np_row16
  · exact Np_row17
  · exact Np_row18
  · exact Np_row19
  · exact Np_row20
  · exact Np_row21
  · exact Np_row22
  · exact Np_row23
theorem numerator_split (t : ℝ) : (2 : ℝ) • CPhysZeroCurrentDerivativeClearing168.numerator t =
  (B557.pev cp0 t) • C0 +
  (B557.pev cp1 t) • C1 +
  (B557.pev cp2 t) • C2 +
  (B557.pev cp3 t) • C3 +
  (B557.pev cp4 t) • C4 +
  (B557.pev cp5 t) • C5 +
  (B557.pev cp6 t) • C6 +
  (B557.pev cp7 t) • C7 +
  (B557.pev cp8 t) • C8 := by
  unfold CPhysZeroCurrentDerivativeClearing168.numerator
  simp only [CPhysZeroCurrentDerivativeClearing168.Pf, CPhysZeroCurrentDerivativeClearing168.Ppf, CPhysZeroCurrentDerivativeClearing168.Ff, CPhysZeroCurrentDerivativeClearing168.Fpf, CPhysZeroCurrentDerivativeClearing168.Jf, CPhysZeroCurrentDerivativeClearing168.Jpf, CPhysZeroCurrentDerivativeClearing168.Tf, CPhysZeroCurrentDerivativeClearing168.Tpf, CPhysZeroCurrentDerivativeClearing168.rho, CPhysZeroCurrentDerivativeClearing168.beta, CPhysZeroCurrentDerivativeClearing168.kap, CPhysZeroCurrentDerivativeClearing168.kapp]
  simp only [C0, C1, C2, C3, C4, C5, C6, C7, C8, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, one_mul, mul_one, Matrix.mul_assoc]
  match_scalars <;> simp only [cp0, cp1, cp2, cp3, cp4, cp5, cp6, cp7, cp8, B557.pev_cons, B557.pev_nil] <;> push_cast <;> ring
theorem numerator_columns (t : ℝ) : (2 : ℝ) • (CPhysZeroCurrentDerivativeClearing168.numerator t * O4) = Nev t := by
  rw [← Matrix.smul_mul, numerator_split]
  simp only [Matrix.add_mul, Matrix.smul_mul, C0_columns, C1_columns, C2_columns, C3_columns, C4_columns, C5_columns, C6_columns, C7_columns, C8_columns]
  ext i j
  simp only [Nev, N, B557.pev_padd, B557.pev_psc, B557.pev_nil, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  ring
theorem numeratorp_split (t : ℝ) : (2 : ℝ) • CPhysZeroCurrentDerivativeClearing168.numeratorp t =
  (B557.pev cpp0 t) • C0 +
  (B557.pev cpp1 t) • C1 +
  (B557.pev cpp2 t) • C2 +
  (B557.pev cpp3 t) • C3 +
  (B557.pev cpp4 t) • C4 +
  (B557.pev cpp5 t) • C5 +
  (B557.pev cpp6 t) • C6 +
  (B557.pev cpp7 t) • C7 +
  (B557.pev cpp8 t) • C8 := by
  unfold CPhysZeroCurrentDerivativeClearing168.numeratorp
  simp only [CPhysZeroCurrentDerivativeClearing168.Pf, CPhysZeroCurrentDerivativeClearing168.Ppf, CPhysZeroCurrentDerivativeClearing168.Ff, CPhysZeroCurrentDerivativeClearing168.Fpf, CPhysZeroCurrentDerivativeClearing168.Jf, CPhysZeroCurrentDerivativeClearing168.Jpf, CPhysZeroCurrentDerivativeClearing168.Tf, CPhysZeroCurrentDerivativeClearing168.Tpf, CPhysZeroCurrentDerivativeClearing168.rho, CPhysZeroCurrentDerivativeClearing168.beta, CPhysZeroCurrentDerivativeClearing168.kap, CPhysZeroCurrentDerivativeClearing168.kapp]
  simp only [C0, C1, C2, C3, C4, C5, C6, C7, C8, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, one_mul, mul_one, Matrix.mul_assoc]
  match_scalars <;> simp only [cpp0, cpp1, cpp2, cpp3, cpp4, cpp5, cpp6, cpp7, cpp8, B557.pev_cons, B557.pev_nil] <;> push_cast <;> ring
theorem numeratorp_columns (t : ℝ) : (2 : ℝ) • (CPhysZeroCurrentDerivativeClearing168.numeratorp t * O4) = Npev t := by
  rw [← Matrix.smul_mul, numeratorp_split]
  simp only [Matrix.add_mul, Matrix.smul_mul, C0_columns, C1_columns, C2_columns, C3_columns, C4_columns, C5_columns, C6_columns, C7_columns, C8_columns]
  ext i j
  simp only [Npev, Np, B557.pev_padd, B557.pev_psc, B557.pev_nil, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  ring
end CPhysZeroLowerCoefficients602
