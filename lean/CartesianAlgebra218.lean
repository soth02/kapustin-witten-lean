import CPhysData

set_option autoImplicit false
open scoped Matrix
namespace CPhysOriginalH2CartesianRows218
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol KWCPhys363

noncomputable def flat (a b : Fields) : R24 := fun k =>
  (if (Islot (slot k)).1 = 0 then a else b) (Islot (slot k)).2 (fibre k)

noncomputable def repeatVec (a : Vec) : R24 := fun k => a (fibre k)

noncomputable def cartRHS (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) : R24 :=
  flat (da 2) (db 2) +
    mvReal X (flat (da 0) (db 0) + mvReal (kr (1 : Mat8) (ad (repeatVec A1))) (flat a b)) +
    mvReal Y (flat (da 1) (db 1) + mvReal (kr (1 : Mat8) (ad (repeatVec A2))) (flat a b)) +
    mvReal (kr Kmat0 (ad (repeatVec P1)) + kr Kmat1 (ad (repeatVec P2)) +
      kr Kmat2 (ad (repeatVec P0))) (flat a b)

noncomputable def signedRows (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) : R24 := fun k =>
  Jsign (slot k) *
    KWA3StaticTimeSplit.normalize
      (orderedRows ![0,A1,A2,0] ![P0,P1,P2,0] a b
        ![0,da 0,da 1,da 2] ![0,db 0,db 1,db 2])
      (Jrow (slot k)) (fibre k)

theorem mv_matrix_add (B C : Mat24) (v : R24) :
    mvReal (B + C) v = mvReal B v + mvReal C v := by
  funext k
  simp only [mvReal, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Pi.add_apply]

theorem mv_X_0 (v : R24) : mvReal X v 0 = -v 9 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_0 (v : R24) : mvReal Y v 0 = -v 18 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_0 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 0 = A 1 * v 2 - A 2 * v 1 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_0 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 0 = A 1 * v 23 - A 2 * v 22 := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_0 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 0 = -(A 1 * v 8 - A 2 * v 7) := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_0 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 0 = A 1 * v 5 - A 2 * v 4 := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_1 (v : R24) : mvReal X v 1 = -v 10 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_1 (v : R24) : mvReal Y v 1 = -v 19 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_1 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 1 = A 2 * v 0 - A 0 * v 2 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_1 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 1 = A 2 * v 21 - A 0 * v 23 := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_1 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 1 = -(A 2 * v 6 - A 0 * v 8) := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_1 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 1 = A 2 * v 3 - A 0 * v 5 := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_2 (v : R24) : mvReal X v 2 = -v 11 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_2 (v : R24) : mvReal Y v 2 = -v 20 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_2 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 2 = A 0 * v 1 - A 1 * v 0 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_2 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 2 = A 0 * v 22 - A 1 * v 21 := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_2 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 2 = -(A 0 * v 7 - A 1 * v 6) := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_2 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 2 = A 0 * v 4 - A 1 * v 3 := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_3 (v : R24) : mvReal X v 3 = v 18 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_3 (v : R24) : mvReal Y v 3 = -v 9 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_3 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 3 = A 1 * v 5 - A 2 * v 4 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_3 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 3 = A 1 * v 8 - A 2 * v 7 := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_3 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 3 = A 1 * v 23 - A 2 * v 22 := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_3 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 3 = -(A 1 * v 2 - A 2 * v 1) := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_4 (v : R24) : mvReal X v 4 = v 19 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_4 (v : R24) : mvReal Y v 4 = -v 10 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_4 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 4 = A 2 * v 3 - A 0 * v 5 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_4 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 4 = A 2 * v 6 - A 0 * v 8 := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_4 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 4 = A 2 * v 21 - A 0 * v 23 := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_4 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 4 = -(A 2 * v 0 - A 0 * v 2) := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_5 (v : R24) : mvReal X v 5 = v 20 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_5 (v : R24) : mvReal Y v 5 = -v 11 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_5 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 5 = A 0 * v 4 - A 1 * v 3 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_5 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 5 = A 0 * v 7 - A 1 * v 6 := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_5 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 5 = A 0 * v 22 - A 1 * v 21 := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_5 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 5 = -(A 0 * v 1 - A 1 * v 0) := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_6 (v : R24) : mvReal X v 6 = -v 15 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_6 (v : R24) : mvReal Y v 6 = v 12 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_6 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 6 = A 1 * v 8 - A 2 * v 7 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_6 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 6 = -(A 1 * v 5 - A 2 * v 4) := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_6 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 6 = A 1 * v 2 - A 2 * v 1 := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_6 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 6 = A 1 * v 23 - A 2 * v 22 := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_7 (v : R24) : mvReal X v 7 = -v 16 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_7 (v : R24) : mvReal Y v 7 = v 13 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_7 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 7 = A 2 * v 6 - A 0 * v 8 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_7 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 7 = -(A 2 * v 3 - A 0 * v 5) := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_7 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 7 = A 2 * v 0 - A 0 * v 2 := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_7 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 7 = A 2 * v 21 - A 0 * v 23 := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_8 (v : R24) : mvReal X v 8 = -v 17 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_8 (v : R24) : mvReal Y v 8 = v 14 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_8 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 8 = A 0 * v 7 - A 1 * v 6 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_8 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 8 = -(A 0 * v 4 - A 1 * v 3) := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_8 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 8 = A 0 * v 1 - A 1 * v 0 := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_8 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 8 = A 0 * v 22 - A 1 * v 21 := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_9 (v : R24) : mvReal X v 9 = v 0 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_9 (v : R24) : mvReal Y v 9 = v 3 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_9 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 9 = A 1 * v 11 - A 2 * v 10 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_9 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 9 = A 1 * v 14 - A 2 * v 13 := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_9 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 9 = A 1 * v 17 - A 2 * v 16 := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_9 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 9 = A 1 * v 20 - A 2 * v 19 := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_10 (v : R24) : mvReal X v 10 = v 1 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_10 (v : R24) : mvReal Y v 10 = v 4 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_10 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 10 = A 2 * v 9 - A 0 * v 11 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_10 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 10 = A 2 * v 12 - A 0 * v 14 := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_10 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 10 = A 2 * v 15 - A 0 * v 17 := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_10 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 10 = A 2 * v 18 - A 0 * v 20 := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_11 (v : R24) : mvReal X v 11 = v 2 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_11 (v : R24) : mvReal Y v 11 = v 5 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_11 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 11 = A 0 * v 10 - A 1 * v 9 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_11 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 11 = A 0 * v 13 - A 1 * v 12 := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_11 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 11 = A 0 * v 16 - A 1 * v 15 := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_11 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 11 = A 0 * v 19 - A 1 * v 18 := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_12 (v : R24) : mvReal X v 12 = -v 21 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_12 (v : R24) : mvReal Y v 12 = -v 6 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_12 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 12 = A 1 * v 14 - A 2 * v 13 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_12 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 12 = -(A 1 * v 11 - A 2 * v 10) := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_12 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 12 = A 1 * v 20 - A 2 * v 19 := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_12 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 12 = -(A 1 * v 17 - A 2 * v 16) := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_13 (v : R24) : mvReal X v 13 = -v 22 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_13 (v : R24) : mvReal Y v 13 = -v 7 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_13 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 13 = A 2 * v 12 - A 0 * v 14 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_13 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 13 = -(A 2 * v 9 - A 0 * v 11) := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_13 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 13 = A 2 * v 18 - A 0 * v 20 := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_13 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 13 = -(A 2 * v 15 - A 0 * v 17) := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_14 (v : R24) : mvReal X v 14 = -v 23 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_14 (v : R24) : mvReal Y v 14 = -v 8 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_14 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 14 = A 0 * v 13 - A 1 * v 12 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_14 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 14 = -(A 0 * v 10 - A 1 * v 9) := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_14 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 14 = A 0 * v 19 - A 1 * v 18 := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_14 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 14 = -(A 0 * v 16 - A 1 * v 15) := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_15 (v : R24) : mvReal X v 15 = v 6 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_15 (v : R24) : mvReal Y v 15 = -v 21 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_15 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 15 = A 1 * v 17 - A 2 * v 16 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_15 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 15 = -(A 1 * v 20 - A 2 * v 19) := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_15 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 15 = -(A 1 * v 11 - A 2 * v 10) := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_15 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 15 = A 1 * v 14 - A 2 * v 13 := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_16 (v : R24) : mvReal X v 16 = v 7 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_16 (v : R24) : mvReal Y v 16 = -v 22 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_16 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 16 = A 2 * v 15 - A 0 * v 17 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_16 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 16 = -(A 2 * v 18 - A 0 * v 20) := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_16 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 16 = -(A 2 * v 9 - A 0 * v 11) := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_16 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 16 = A 2 * v 12 - A 0 * v 14 := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_17 (v : R24) : mvReal X v 17 = v 8 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_17 (v : R24) : mvReal Y v 17 = -v 23 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_17 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 17 = A 0 * v 16 - A 1 * v 15 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_17 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 17 = -(A 0 * v 19 - A 1 * v 18) := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_17 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 17 = -(A 0 * v 10 - A 1 * v 9) := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_17 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 17 = A 0 * v 13 - A 1 * v 12 := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_18 (v : R24) : mvReal X v 18 = -v 3 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_18 (v : R24) : mvReal Y v 18 = v 0 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_18 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 18 = A 1 * v 20 - A 2 * v 19 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_18 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 18 = A 1 * v 17 - A 2 * v 16 := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_18 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 18 = -(A 1 * v 14 - A 2 * v 13) := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_18 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 18 = -(A 1 * v 11 - A 2 * v 10) := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_19 (v : R24) : mvReal X v 19 = -v 4 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_19 (v : R24) : mvReal Y v 19 = v 1 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_19 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 19 = A 2 * v 18 - A 0 * v 20 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_19 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 19 = A 2 * v 15 - A 0 * v 17 := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_19 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 19 = -(A 2 * v 12 - A 0 * v 14) := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_19 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 19 = -(A 2 * v 9 - A 0 * v 11) := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_20 (v : R24) : mvReal X v 20 = -v 5 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_20 (v : R24) : mvReal Y v 20 = v 2 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_20 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 20 = A 0 * v 19 - A 1 * v 18 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_20 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 20 = A 0 * v 16 - A 1 * v 15 := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_20 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 20 = -(A 0 * v 13 - A 1 * v 12) := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_20 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 20 = -(A 0 * v 10 - A 1 * v 9) := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_21 (v : R24) : mvReal X v 21 = v 12 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_21 (v : R24) : mvReal Y v 21 = v 15 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_21 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 21 = A 1 * v 23 - A 2 * v 22 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_21 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 21 = -(A 1 * v 2 - A 2 * v 1) := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_21 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 21 = -(A 1 * v 5 - A 2 * v 4) := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_21 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 21 = -(A 1 * v 8 - A 2 * v 7) := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_22 (v : R24) : mvReal X v 22 = v 13 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_22 (v : R24) : mvReal Y v 22 = v 16 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_22 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 22 = A 2 * v 21 - A 0 * v 23 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_22 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 22 = -(A 2 * v 0 - A 0 * v 2) := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_22 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 22 = -(A 2 * v 3 - A 0 * v 5) := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_22 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 22 = -(A 2 * v 6 - A 0 * v 8) := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_X_23 (v : R24) : mvReal X v 23 = v 14 := by
  simp [mvReal, X, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_Y_23 (v : R24) : mvReal Y v 23 = v 17 := by
  simp [mvReal, Y, kr, Nx, Nw, signedMatrix, slot, fibre, Fin.coe_ofNat_eq_mod,
    Fin.sum_univ_succ, Matrix.one_apply]

theorem mv_I_23 (A : Vec) (v : R24) :
    mvReal (kr (1 : Mat8) (ad (repeatVec A))) v 23 = A 0 * v 22 - A 1 * v 21 := by
  simp [mvReal, kr,  signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat0_23 (A : Vec) (v : R24) :
    mvReal (kr Kmat0 (ad (repeatVec A))) v 23 = -(A 0 * v 1 - A 1 * v 0) := by
  simp [mvReal, kr, Kmat0, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat1_23 (A : Vec) (v : R24) :
    mvReal (kr Kmat1 (ad (repeatVec A))) v 23 = -(A 0 * v 4 - A 1 * v 3) := by
  simp [mvReal, kr, Kmat1, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem mv_Kmat2_23 (A : Vec) (v : R24) :
    mvReal (kr Kmat2 (ad (repeatVec A))) v 23 = -(A 0 * v 7 - A 1 * v 6) := by
  simp [mvReal, kr, Kmat2, signedMatrix, ad, repeatVec,
    slot, fibre, Fin.coe_ofNat_eq_mod, Fin.sum_univ_succ, Matrix.one_apply]
  <;> ring

theorem row_0 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 0 =
      cartRHS A1 A2 P0 P1 P2 a b da db 0 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_0, mv_Y_0]
  simp only [mv_I_9, mv_I_18, mv_Kmat0_0, mv_Kmat1_0, mv_Kmat2_0]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_1 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 1 =
      cartRHS A1 A2 P0 P1 P2 a b da db 1 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_1, mv_Y_1]
  simp only [mv_I_10, mv_I_19, mv_Kmat0_1, mv_Kmat1_1, mv_Kmat2_1]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_2 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 2 =
      cartRHS A1 A2 P0 P1 P2 a b da db 2 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_2, mv_Y_2]
  simp only [mv_I_11, mv_I_20, mv_Kmat0_2, mv_Kmat1_2, mv_Kmat2_2]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_3 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 3 =
      cartRHS A1 A2 P0 P1 P2 a b da db 3 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_3, mv_Y_3]
  simp only [mv_I_18, mv_I_9, mv_Kmat0_3, mv_Kmat1_3, mv_Kmat2_3]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_4 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 4 =
      cartRHS A1 A2 P0 P1 P2 a b da db 4 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_4, mv_Y_4]
  simp only [mv_I_19, mv_I_10, mv_Kmat0_4, mv_Kmat1_4, mv_Kmat2_4]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_5 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 5 =
      cartRHS A1 A2 P0 P1 P2 a b da db 5 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_5, mv_Y_5]
  simp only [mv_I_20, mv_I_11, mv_Kmat0_5, mv_Kmat1_5, mv_Kmat2_5]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_6 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 6 =
      cartRHS A1 A2 P0 P1 P2 a b da db 6 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_6, mv_Y_6]
  simp only [mv_I_15, mv_I_12, mv_Kmat0_6, mv_Kmat1_6, mv_Kmat2_6]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_7 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 7 =
      cartRHS A1 A2 P0 P1 P2 a b da db 7 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_7, mv_Y_7]
  simp only [mv_I_16, mv_I_13, mv_Kmat0_7, mv_Kmat1_7, mv_Kmat2_7]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_8 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 8 =
      cartRHS A1 A2 P0 P1 P2 a b da db 8 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_8, mv_Y_8]
  simp only [mv_I_17, mv_I_14, mv_Kmat0_8, mv_Kmat1_8, mv_Kmat2_8]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_9 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 9 =
      cartRHS A1 A2 P0 P1 P2 a b da db 9 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_9, mv_Y_9]
  simp only [mv_I_0, mv_I_3, mv_Kmat0_9, mv_Kmat1_9, mv_Kmat2_9]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_10 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 10 =
      cartRHS A1 A2 P0 P1 P2 a b da db 10 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_10, mv_Y_10]
  simp only [mv_I_1, mv_I_4, mv_Kmat0_10, mv_Kmat1_10, mv_Kmat2_10]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_11 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 11 =
      cartRHS A1 A2 P0 P1 P2 a b da db 11 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_11, mv_Y_11]
  simp only [mv_I_2, mv_I_5, mv_Kmat0_11, mv_Kmat1_11, mv_Kmat2_11]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_12 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 12 =
      cartRHS A1 A2 P0 P1 P2 a b da db 12 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_12, mv_Y_12]
  simp only [mv_I_21, mv_I_6, mv_Kmat0_12, mv_Kmat1_12, mv_Kmat2_12]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_13 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 13 =
      cartRHS A1 A2 P0 P1 P2 a b da db 13 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_13, mv_Y_13]
  simp only [mv_I_22, mv_I_7, mv_Kmat0_13, mv_Kmat1_13, mv_Kmat2_13]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_14 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 14 =
      cartRHS A1 A2 P0 P1 P2 a b da db 14 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_14, mv_Y_14]
  simp only [mv_I_23, mv_I_8, mv_Kmat0_14, mv_Kmat1_14, mv_Kmat2_14]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_15 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 15 =
      cartRHS A1 A2 P0 P1 P2 a b da db 15 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_15, mv_Y_15]
  simp only [mv_I_6, mv_I_21, mv_Kmat0_15, mv_Kmat1_15, mv_Kmat2_15]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_16 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 16 =
      cartRHS A1 A2 P0 P1 P2 a b da db 16 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_16, mv_Y_16]
  simp only [mv_I_7, mv_I_22, mv_Kmat0_16, mv_Kmat1_16, mv_Kmat2_16]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_17 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 17 =
      cartRHS A1 A2 P0 P1 P2 a b da db 17 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_17, mv_Y_17]
  simp only [mv_I_8, mv_I_23, mv_Kmat0_17, mv_Kmat1_17, mv_Kmat2_17]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_18 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 18 =
      cartRHS A1 A2 P0 P1 P2 a b da db 18 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_18, mv_Y_18]
  simp only [mv_I_3, mv_I_0, mv_Kmat0_18, mv_Kmat1_18, mv_Kmat2_18]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_19 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 19 =
      cartRHS A1 A2 P0 P1 P2 a b da db 19 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_19, mv_Y_19]
  simp only [mv_I_4, mv_I_1, mv_Kmat0_19, mv_Kmat1_19, mv_Kmat2_19]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_20 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 20 =
      cartRHS A1 A2 P0 P1 P2 a b da db 20 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_20, mv_Y_20]
  simp only [mv_I_5, mv_I_2, mv_Kmat0_20, mv_Kmat1_20, mv_Kmat2_20]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_21 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 21 =
      cartRHS A1 A2 P0 P1 P2 a b da db 21 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_21, mv_Y_21]
  simp only [mv_I_12, mv_I_15, mv_Kmat0_21, mv_Kmat1_21, mv_Kmat2_21]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_22 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 22 =
      cartRHS A1 A2 P0 P1 P2 a b da db 22 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_22, mv_Y_22]
  simp only [mv_I_13, mv_I_16, mv_Kmat0_22, mv_Kmat1_22, mv_Kmat2_22]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem row_23 (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db 23 =
      cartRHS A1 A2 P0 P1 P2 a b da db 23 := by
  simp only [cartRHS, Pi.add_apply, mv_matrix_add, mv_X_23, mv_Y_23]
  simp only [mv_I_14, mv_I_17, mv_Kmat0_23, mv_Kmat1_23, mv_Kmat2_23]
  simp [signedRows, flat, repeatVec, slot, fibre, Fin.coe_ofNat_eq_mod, Islot, Jsign, Jrow,
    KWA3StaticTimeSplit.normalize, orderedRows, linearQ, linearC, linearB,
    linearG, gaugeS, cov, hodge, bracket, Matrix.vecHead, Matrix.vecTail]
  <;> ring

theorem finite_rows (A1 A2 P0 P1 P2 : Vec) (a b : Fields)
    (da db : Fin 3 → Fields) :
    signedRows A1 A2 P0 P1 P2 a b da db = cartRHS A1 A2 P0 P1 P2 a b da db := by
  funext k
  fin_cases k
  · exact row_0 A1 A2 P0 P1 P2 a b da db
  · exact row_1 A1 A2 P0 P1 P2 a b da db
  · exact row_2 A1 A2 P0 P1 P2 a b da db
  · exact row_3 A1 A2 P0 P1 P2 a b da db
  · exact row_4 A1 A2 P0 P1 P2 a b da db
  · exact row_5 A1 A2 P0 P1 P2 a b da db
  · exact row_6 A1 A2 P0 P1 P2 a b da db
  · exact row_7 A1 A2 P0 P1 P2 a b da db
  · exact row_8 A1 A2 P0 P1 P2 a b da db
  · exact row_9 A1 A2 P0 P1 P2 a b da db
  · exact row_10 A1 A2 P0 P1 P2 a b da db
  · exact row_11 A1 A2 P0 P1 P2 a b da db
  · exact row_12 A1 A2 P0 P1 P2 a b da db
  · exact row_13 A1 A2 P0 P1 P2 a b da db
  · exact row_14 A1 A2 P0 P1 P2 a b da db
  · exact row_15 A1 A2 P0 P1 P2 a b da db
  · exact row_16 A1 A2 P0 P1 P2 a b da db
  · exact row_17 A1 A2 P0 P1 P2 a b da db
  · exact row_18 A1 A2 P0 P1 P2 a b da db
  · exact row_19 A1 A2 P0 P1 P2 a b da db
  · exact row_20 A1 A2 P0 P1 P2 a b da db
  · exact row_21 A1 A2 P0 P1 P2 a b da db
  · exact row_22 A1 A2 P0 P1 P2 a b da db
  · exact row_23 A1 A2 P0 P1 P2 a b da db

end CPhysOriginalH2CartesianRows218
