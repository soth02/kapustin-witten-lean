import CPhysUnit557DenseRows02QSide275
import CPhysLow074Mode2Rows02_03Clearing240
import CPhysUnit557RawResidualExpansion240
import CPhysUnit557ConcreteCorrection239Values
import CPhysMeridianQuarticNormalForm237
import CPhysUnit557ModeBlockCompression275
import Cert557
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal

namespace IR307
open CPhysLow074Mode2Rows02_03Clearing240.R02
open CPhysUnit557ModeBlockCompression275
theorem jr0 (c : Fin 8) : KWCPhys363.j 0 c = 0 := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.j, KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1, KWCPhys363.signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num
theorem jr1 (c : Fin 8) : KWCPhys363.j 1 c = 0 := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.j, KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1, KWCPhys363.signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num
theorem jr2 (c : Fin 8) : KWCPhys363.j 2 c = (if c = 7 then 1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.j, KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1, KWCPhys363.signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num
theorem jr3 (c : Fin 8) : KWCPhys363.j 3 c = (if c = 6 then -1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.j, KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1, KWCPhys363.signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num
theorem jr4 (c : Fin 8) : KWCPhys363.j 4 c = 0 := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.j, KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1, KWCPhys363.signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num
theorem jr5 (c : Fin 8) : KWCPhys363.j 5 c = 0 := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.j, KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1, KWCPhys363.signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num
theorem jr6 (c : Fin 8) : KWCPhys363.j 6 c = (if c = 3 then 1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.j, KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1, KWCPhys363.signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num
theorem jr7 (c : Fin 8) : KWCPhys363.j 7 c = (if c = 2 then -1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.j, KWCPhys363.Nx, KWCPhys363.Nw, KWCPhys363.Kmat0, KWCPhys363.Kmat1, KWCPhys363.signedMatrix, Matrix.mul_apply, Fin.sum_univ_eight] <;> norm_num
theorem gr0 (c : Fin 24) : KWCPhys363.G 0 c = 0 := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr1 (c : Fin 24) : KWCPhys363.G 1 c = (if c = 2 then -1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr2 (c : Fin 24) : KWCPhys363.G 2 c = (if c = 1 then 1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr3 (c : Fin 24) : KWCPhys363.G 3 c = 0 := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr4 (c : Fin 24) : KWCPhys363.G 4 c = (if c = 5 then -1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr5 (c : Fin 24) : KWCPhys363.G 5 c = (if c = 4 then 1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr6 (c : Fin 24) : KWCPhys363.G 6 c = (if c = 21 then 1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr7 (c : Fin 24) : KWCPhys363.G 7 c = (if c = 8 then -1 else 0) + (if c = 22 then 1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr8 (c : Fin 24) : KWCPhys363.G 8 c = (if c = 7 then 1 else 0) + (if c = 23 then 1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr9 (c : Fin 24) : KWCPhys363.G 9 c = (if c = 18 then -1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr10 (c : Fin 24) : KWCPhys363.G 10 c = (if c = 11 then -1 else 0) + (if c = 19 then -1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr11 (c : Fin 24) : KWCPhys363.G 11 c = (if c = 10 then 1 else 0) + (if c = 20 then -1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr12 (c : Fin 24) : KWCPhys363.G 12 c = 0 := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr13 (c : Fin 24) : KWCPhys363.G 13 c = (if c = 14 then -1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr14 (c : Fin 24) : KWCPhys363.G 14 c = (if c = 13 then 1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr15 (c : Fin 24) : KWCPhys363.G 15 c = 0 := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr16 (c : Fin 24) : KWCPhys363.G 16 c = (if c = 17 then -1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr17 (c : Fin 24) : KWCPhys363.G 17 c = (if c = 16 then 1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr18 (c : Fin 24) : KWCPhys363.G 18 c = (if c = 9 then 1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr19 (c : Fin 24) : KWCPhys363.G 19 c = (if c = 10 then 1 else 0) + (if c = 20 then -1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr20 (c : Fin 24) : KWCPhys363.G 20 c = (if c = 11 then 1 else 0) + (if c = 19 then 1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr21 (c : Fin 24) : KWCPhys363.G 21 c = (if c = 6 then -1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr22 (c : Fin 24) : KWCPhys363.G 22 c = (if c = 7 then -1 else 0) + (if c = 23 then -1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem gr23 (c : Fin 24) : KWCPhys363.G 23 c = (if c = 8 then -1 else 0) + (if c = 22 then 1 else 0) := by
  fin_cases c <;> simp (config := { decide := true }) [KWCPhys363.G, KWCPhys363.L, KWCPhys363.kr, KWCPhys363.slot, KWCPhys363.fibre, KWCPhys363.adT, jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7, Matrix.one_apply, Fin.coe_ofNat_eq_mod] <;> norm_num [jr0, jr1, jr2, jr3, jr4, jr5, jr6, jr7]
theorem g2r0 (c : Fin 24) : (G * G) 0 c = 0 := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r1 (c : Fin 24) : (G * G) 1 c = (if c = 1 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r2 (c : Fin 24) : (G * G) 2 c = (if c = 2 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r3 (c : Fin 24) : (G * G) 3 c = 0 := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r4 (c : Fin 24) : (G * G) 4 c = (if c = 4 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r5 (c : Fin 24) : (G * G) 5 c = (if c = 5 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r6 (c : Fin 24) : (G * G) 6 c = (if c = 6 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r7 (c : Fin 24) : (G * G) 7 c = (if c = 7 then -2 else 0) + (if c = 23 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r8 (c : Fin 24) : (G * G) 8 c = (if c = 8 then -2 else 0) + (if c = 22 then 2 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r9 (c : Fin 24) : (G * G) 9 c = (if c = 9 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r10 (c : Fin 24) : (G * G) 10 c = (if c = 10 then -2 else 0) + (if c = 20 then 2 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r11 (c : Fin 24) : (G * G) 11 c = (if c = 11 then -2 else 0) + (if c = 19 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r12 (c : Fin 24) : (G * G) 12 c = 0 := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r13 (c : Fin 24) : (G * G) 13 c = (if c = 13 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r14 (c : Fin 24) : (G * G) 14 c = (if c = 14 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r15 (c : Fin 24) : (G * G) 15 c = 0 := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r16 (c : Fin 24) : (G * G) 16 c = (if c = 16 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r17 (c : Fin 24) : (G * G) 17 c = (if c = 17 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r18 (c : Fin 24) : (G * G) 18 c = (if c = 18 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r19 (c : Fin 24) : (G * G) 19 c = (if c = 11 then -2 else 0) + (if c = 19 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r20 (c : Fin 24) : (G * G) 20 c = (if c = 10 then 2 else 0) + (if c = 20 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r21 (c : Fin 24) : (G * G) 21 c = (if c = 21 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r22 (c : Fin 24) : (G * G) 22 c = (if c = 8 then 2 else 0) + (if c = 22 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g2r23 (c : Fin 24) : (G * G) 23 c = (if c = 7 then -2 else 0) + (if c = 23 then -2 else 0) := by
  rw [Matrix.mul_apply]
  simp [gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r0 (c : Fin 24) : ((G * G) * G) 0 c = 0 := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r1 (c : Fin 24) : ((G * G) * G) 1 c = (if c = 2 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r2 (c : Fin 24) : ((G * G) * G) 2 c = (if c = 1 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r3 (c : Fin 24) : ((G * G) * G) 3 c = 0 := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r4 (c : Fin 24) : ((G * G) * G) 4 c = (if c = 5 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r5 (c : Fin 24) : ((G * G) * G) 5 c = (if c = 4 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r6 (c : Fin 24) : ((G * G) * G) 6 c = (if c = 21 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r7 (c : Fin 24) : ((G * G) * G) 7 c = (if c = 8 then 4 else 0) + (if c = 22 then -4 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r8 (c : Fin 24) : ((G * G) * G) 8 c = (if c = 7 then -4 else 0) + (if c = 23 then -4 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r9 (c : Fin 24) : ((G * G) * G) 9 c = (if c = 18 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r10 (c : Fin 24) : ((G * G) * G) 10 c = (if c = 11 then 4 else 0) + (if c = 19 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r11 (c : Fin 24) : ((G * G) * G) 11 c = (if c = 10 then -4 else 0) + (if c = 20 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r12 (c : Fin 24) : ((G * G) * G) 12 c = 0 := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r13 (c : Fin 24) : ((G * G) * G) 13 c = (if c = 14 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r14 (c : Fin 24) : ((G * G) * G) 14 c = (if c = 13 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r15 (c : Fin 24) : ((G * G) * G) 15 c = 0 := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r16 (c : Fin 24) : ((G * G) * G) 16 c = (if c = 17 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r17 (c : Fin 24) : ((G * G) * G) 17 c = (if c = 16 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r18 (c : Fin 24) : ((G * G) * G) 18 c = (if c = 9 then -1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r19 (c : Fin 24) : ((G * G) * G) 19 c = (if c = 10 then -4 else 0) + (if c = 20 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r20 (c : Fin 24) : ((G * G) * G) 20 c = (if c = 11 then -4 else 0) + (if c = 19 then -4 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r21 (c : Fin 24) : ((G * G) * G) 21 c = (if c = 6 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r22 (c : Fin 24) : ((G * G) * G) 22 c = (if c = 7 then 4 else 0) + (if c = 23 then 4 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g3r23 (c : Fin 24) : ((G * G) * G) 23 c = (if c = 8 then 4 else 0) + (if c = 22 then -4 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, gr0, gr1, gr2, gr3, gr4, gr5, gr6, gr7, gr8, gr9, gr10, gr11, gr12, gr13, gr14, gr15, gr16, gr17, gr18, gr19, gr20, gr21, gr22, gr23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r0 (c : Fin 24) : ((G * G) * (G * G)) 0 c = 0 := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r1 (c : Fin 24) : ((G * G) * (G * G)) 1 c = (if c = 1 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r2 (c : Fin 24) : ((G * G) * (G * G)) 2 c = (if c = 2 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r3 (c : Fin 24) : ((G * G) * (G * G)) 3 c = 0 := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r4 (c : Fin 24) : ((G * G) * (G * G)) 4 c = (if c = 4 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r5 (c : Fin 24) : ((G * G) * (G * G)) 5 c = (if c = 5 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r6 (c : Fin 24) : ((G * G) * (G * G)) 6 c = (if c = 6 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r7 (c : Fin 24) : ((G * G) * (G * G)) 7 c = (if c = 7 then 8 else 0) + (if c = 23 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r8 (c : Fin 24) : ((G * G) * (G * G)) 8 c = (if c = 8 then 8 else 0) + (if c = 22 then -8 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r9 (c : Fin 24) : ((G * G) * (G * G)) 9 c = (if c = 9 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r10 (c : Fin 24) : ((G * G) * (G * G)) 10 c = (if c = 10 then 8 else 0) + (if c = 20 then -8 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r11 (c : Fin 24) : ((G * G) * (G * G)) 11 c = (if c = 11 then 8 else 0) + (if c = 19 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r12 (c : Fin 24) : ((G * G) * (G * G)) 12 c = 0 := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r13 (c : Fin 24) : ((G * G) * (G * G)) 13 c = (if c = 13 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r14 (c : Fin 24) : ((G * G) * (G * G)) 14 c = (if c = 14 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r15 (c : Fin 24) : ((G * G) * (G * G)) 15 c = 0 := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r16 (c : Fin 24) : ((G * G) * (G * G)) 16 c = (if c = 16 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r17 (c : Fin 24) : ((G * G) * (G * G)) 17 c = (if c = 17 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r18 (c : Fin 24) : ((G * G) * (G * G)) 18 c = (if c = 18 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r19 (c : Fin 24) : ((G * G) * (G * G)) 19 c = (if c = 11 then 8 else 0) + (if c = 19 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r20 (c : Fin 24) : ((G * G) * (G * G)) 20 c = (if c = 10 then -8 else 0) + (if c = 20 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r21 (c : Fin 24) : ((G * G) * (G * G)) 21 c = (if c = 21 then 1 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r22 (c : Fin 24) : ((G * G) * (G * G)) 22 c = (if c = 8 then -8 else 0) + (if c = 22 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
theorem g4r23 (c : Fin 24) : ((G * G) * (G * G)) 23 c = (if c = 7 then 8 else 0) + (if c = 23 then 8 else 0) := by
  rw [Matrix.mul_apply]
  simp [g2r0, g2r1, g2r2, g2r3, g2r4, g2r5, g2r6, g2r7, g2r8, g2r9, g2r10, g2r11, g2r12, g2r13, g2r14, g2r15, g2r16, g2r17, g2r18, g2r19, g2r20, g2r21, g2r22, g2r23, add_mul, ite_mul, Finset.sum_add_distrib] <;> split_ifs <;> simp_all <;> ring
end IR307
