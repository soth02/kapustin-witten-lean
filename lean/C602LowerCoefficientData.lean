import C602RestrictedActions
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace C602LowerCoefficients
open C602RestrictedActions CPhysZeroCurrentDerivativeClearing168
noncomputable def AR (A : Matrix (Fin 24) (Fin 4) ℤ) : Matrix (Fin 24) (Fin 4) ℝ := A.map Int.cast
noncomputable def weights : Fin 9 → List ℤ := ![[0, -6, 0, -14, 0, 14, 0, 6], [0, 0, 12, 0, 40, 0, 12], [0, 0, -48, 0, 96, 0, -48], [0, -6, 0, -14, 0, 14, 0, 6], [0, 24, 0, -72, 0, 72, 0, -24], [0, 12, 0, -36, 0, 36, 0, -12], [0, 12, 0, 156, 0, -156, 0, -12], [-6, 0, 24, 0, -36, 0, 24, 0, -6], [-6, 0, -72, 0, 156, 0, -72, 0, -6]]
noncomputable def weightPrimes : Fin 9 → List ℤ := ![[-6, 0, -42, 0, 70, 0, 42], [0, 24, 0, 160, 0, 72], [0, -96, 0, 384, 0, -288], [-6, 0, -42, 0, 70, 0, 42], [24, 0, -216, 0, 360, 0, -168], [12, 0, -108, 0, 180, 0, -84], [12, 0, 468, 0, -780, 0, -84], [0, 48, 0, -144, 0, 144, 0, -48], [0, -144, 0, 624, 0, -432, 0, -48]]
noncomputable def action : Fin 9 → Matrix (Fin 24) (Fin 4) ℤ := ![A0,A1,A2,A3,A4,A5,A6,A7,A8]
noncomputable def psums : List (List ℤ) → List ℤ := List.foldr B557.padd []
theorem eval_psums (l : List (List ℤ)) (t : ℝ) :
    B557.pev (psums l) t = (l.map (fun p => B557.pev p t)).sum := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    change B557.pev (B557.padd p (psums l)) t = _
    simp only [B557.pev_padd, ih, List.map_cons, List.sum_cons]
noncomputable def evalMat {m n : ℕ} (A : Matrix (Fin m) (Fin n) (List ℤ)) (t : ℝ) : Matrix (Fin m) (Fin n) ℝ := fun i j => B557.pev (A i j) t
noncomputable def pmm {m n k : ℕ} (A : Matrix (Fin m) (Fin n) (List ℤ)) (B : Matrix (Fin n) (Fin k) (List ℤ)) : Matrix (Fin m) (Fin k) (List ℤ) :=
  fun i j => psums (List.ofFn (fun a : Fin n => B557.pmul (A i a) (B a j)))
theorem eval_pmm {m n k : ℕ} (A : Matrix (Fin m) (Fin n) (List ℤ)) (B : Matrix (Fin n) (Fin k) (List ℤ)) (t : ℝ) :
  evalMat (pmm A B) t = evalMat A t * evalMat B t := by
  ext i j
  simp [evalMat, pmm, eval_psums, List.map_ofFn, List.sum_ofFn, B557.pev_pmul, Matrix.mul_apply]
noncomputable def pc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) (List ℤ) := fun i j => [A i j]
theorem eval_pc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (t : ℝ) : evalMat (pc A) t = A.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp [pc, evalMat, Matrix.map_apply]
noncomputable def ncComputed (i : Fin 24) (j : Fin 4) : List ℤ :=
  psums (List.ofFn (fun a : Fin 9 => B557.psc (action a i j) (weights a)))
noncomputable def npcComputed (i : Fin 24) (j : Fin 4) : List ℤ :=
  psums (List.ofFn (fun a : Fin 9 => B557.psc (action a i j) (weightPrimes a)))
noncomputable def nR (t : ℝ) : Matrix (Fin 24) (Fin 4) ℝ := evalMat ncComputed t
noncomputable def npR (t : ℝ) : Matrix (Fin 24) (Fin 4) ℝ := evalMat npcComputed t
noncomputable def NC : Matrix (Fin 24) (Fin 4) (List ℤ) := ![![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[0, -6, 0, -14, 0, 14, 0, 6], [-12, 0, 48, 0, -72, 0, 48, 0, -12], [0, 0, 24, 0, 80, 0, 24], [0, -24, 0, 72, 0, -72, 0, 24]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[0, 12, 0, -36, 0, 36, 0, -12], [6, 0, 48, 0, 20, 0, 48, 0, 6], [6, 0, -24, 0, 36, 0, -24, 0, 6], [0, 18, 0, 42, 0, -42, 0, -18]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[-6, 0, 24, 0, -36, 0, 24, 0, -6], [0, 18, 0, 42, 0, -42, 0, -18], [0, 12, 0, -36, 0, 36, 0, -12], [-6, 0, -72, 0, -100, 0, -72, 0, -6]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[-6, 0, 24, 0, -36, 0, 24, 0, -6], [0, 18, 0, 42, 0, -42, 0, -18], [0, 12, 0, -36, 0, 36, 0, -12], [-6, 0, -72, 0, -100, 0, -72, 0, -6]],
  ![[], [0, 24, 0, -72, 0, 72, 0, -24], [0, 6, 0, 14, 0, -14, 0, -6], [-12, 0, 48, 0, -72, 0, 48, 0, -12]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[0, -12, 0, 36, 0, -36, 0, 12], [-6, 0, -48, 0, -20, 0, -48, 0, -6], [-6, 0, 24, 0, -36, 0, 24, 0, -6], [0, -18, 0, -42, 0, 42, 0, 18]],
  ![[], [], [], []]]
noncomputable def NPC : Matrix (Fin 24) (Fin 4) (List ℤ) := ![![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[-6, 0, -42, 0, 70, 0, 42], [0, 96, 0, -288, 0, 288, 0, -96], [0, 48, 0, 320, 0, 144], [-24, 0, 216, 0, -360, 0, 168]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[12, 0, -108, 0, 180, 0, -84], [0, 96, 0, 80, 0, 288, 0, 48], [0, -48, 0, 144, 0, -144, 0, 48], [18, 0, 126, 0, -210, 0, -126]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[0, 48, 0, -144, 0, 144, 0, -48], [18, 0, 126, 0, -210, 0, -126], [12, 0, -108, 0, 180, 0, -84], [0, -144, 0, -400, 0, -432, 0, -48]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[0, 48, 0, -144, 0, 144, 0, -48], [18, 0, 126, 0, -210, 0, -126], [12, 0, -108, 0, 180, 0, -84], [0, -144, 0, -400, 0, -432, 0, -48]],
  ![[], [24, 0, -216, 0, 360, 0, -168], [6, 0, 42, 0, -70, 0, -42], [0, 96, 0, -288, 0, 288, 0, -96]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[-12, 0, 108, 0, -180, 0, 84], [0, -96, 0, -80, 0, -288, 0, -48], [0, 48, 0, -144, 0, 144, 0, -48], [-18, 0, -126, 0, 210, 0, 126]],
  ![[], [], [], []]]
noncomputable def XC : Matrix (Fin 24) (Fin 4) (List ℤ) := ![![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [0, 24, 0, -72, 0, 72, 0, -24], [0, 6, 0, 14, 0, -14, 0, -6], [-12, 0, 48, 0, -72, 0, 48, 0, -12]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[6, 0, -24, 0, 36, 0, -24, 0, 6], [0, -18, 0, -42, 0, 42, 0, 18], [0, -12, 0, 36, 0, -36, 0, 12], [6, 0, 72, 0, 100, 0, 72, 0, 6]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[0, 12, 0, -36, 0, 36, 0, -12], [6, 0, 48, 0, 20, 0, 48, 0, 6], [6, 0, -24, 0, 36, 0, -24, 0, 6], [0, 18, 0, 42, 0, -42, 0, -18]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[0, 12, 0, -36, 0, 36, 0, -12], [6, 0, 48, 0, 20, 0, 48, 0, 6], [6, 0, -24, 0, 36, 0, -24, 0, 6], [0, 18, 0, 42, 0, -42, 0, -18]],
  ![[0, 6, 0, 14, 0, -14, 0, -6], [12, 0, -48, 0, 72, 0, -48, 0, 12], [0, 0, -24, 0, -80, 0, -24], [0, 24, 0, -72, 0, 72, 0, -24]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[-6, 0, 24, 0, -36, 0, 24, 0, -6], [0, 18, 0, 42, 0, -42, 0, -18], [0, 12, 0, -36, 0, 36, 0, -12], [-6, 0, -72, 0, -100, 0, -72, 0, -6]],
  ![[], [], [], []]]
noncomputable def XPC : Matrix (Fin 24) (Fin 4) (List ℤ) := ![![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [24, 0, -216, 0, 360, 0, -168], [6, 0, 42, 0, -70, 0, -42], [0, 96, 0, -288, 0, 288, 0, -96]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[0, -48, 0, 144, 0, -144, 0, 48], [-18, 0, -126, 0, 210, 0, 126], [-12, 0, 108, 0, -180, 0, 84], [0, 144, 0, 400, 0, 432, 0, 48]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[12, 0, -108, 0, 180, 0, -84], [0, 96, 0, 80, 0, 288, 0, 48], [0, -48, 0, 144, 0, -144, 0, 48], [18, 0, 126, 0, -210, 0, -126]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[12, 0, -108, 0, 180, 0, -84], [0, 96, 0, 80, 0, 288, 0, 48], [0, -48, 0, 144, 0, -144, 0, 48], [18, 0, 126, 0, -210, 0, -126]],
  ![[6, 0, 42, 0, -70, 0, -42], [0, -96, 0, 288, 0, -288, 0, 96], [0, -48, 0, -320, 0, -144], [24, 0, -216, 0, 360, 0, -168]],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[], [], [], []],
  ![[0, 48, 0, -144, 0, 144, 0, -48], [18, 0, 126, 0, -210, 0, -126], [12, 0, -108, 0, 180, 0, -84], [0, -144, 0, -400, 0, -432, 0, -48]],
  ![[], [], [], []]]
theorem NC_coeff_row0 (j : Fin 4) : B557.allZero (B557.psub (NC 0 j) ((ncComputed) 0 j)) = true := by decide +kernel +revert
theorem NC_coeff_row1 (j : Fin 4) : B557.allZero (B557.psub (NC 1 j) ((ncComputed) 1 j)) = true := by decide +kernel +revert
theorem NC_coeff_row2 (j : Fin 4) : B557.allZero (B557.psub (NC 2 j) ((ncComputed) 2 j)) = true := by decide +kernel +revert
theorem NC_coeff_row3 (j : Fin 4) : B557.allZero (B557.psub (NC 3 j) ((ncComputed) 3 j)) = true := by decide +kernel +revert
theorem NC_coeff_row4 (j : Fin 4) : B557.allZero (B557.psub (NC 4 j) ((ncComputed) 4 j)) = true := by decide +kernel +revert
theorem NC_coeff_row5 (j : Fin 4) : B557.allZero (B557.psub (NC 5 j) ((ncComputed) 5 j)) = true := by decide +kernel +revert
theorem NC_coeff_row6 (j : Fin 4) : B557.allZero (B557.psub (NC 6 j) ((ncComputed) 6 j)) = true := by decide +kernel +revert
theorem NC_coeff_row7 (j : Fin 4) : B557.allZero (B557.psub (NC 7 j) ((ncComputed) 7 j)) = true := by decide +kernel +revert
theorem NC_coeff_row8 (j : Fin 4) : B557.allZero (B557.psub (NC 8 j) ((ncComputed) 8 j)) = true := by decide +kernel +revert
theorem NC_coeff_row9 (j : Fin 4) : B557.allZero (B557.psub (NC 9 j) ((ncComputed) 9 j)) = true := by decide +kernel +revert
theorem NC_coeff_row10 (j : Fin 4) : B557.allZero (B557.psub (NC 10 j) ((ncComputed) 10 j)) = true := by decide +kernel +revert
theorem NC_coeff_row11 (j : Fin 4) : B557.allZero (B557.psub (NC 11 j) ((ncComputed) 11 j)) = true := by decide +kernel +revert
theorem NC_coeff_row12 (j : Fin 4) : B557.allZero (B557.psub (NC 12 j) ((ncComputed) 12 j)) = true := by decide +kernel +revert
theorem NC_coeff_row13 (j : Fin 4) : B557.allZero (B557.psub (NC 13 j) ((ncComputed) 13 j)) = true := by decide +kernel +revert
theorem NC_coeff_row14 (j : Fin 4) : B557.allZero (B557.psub (NC 14 j) ((ncComputed) 14 j)) = true := by decide +kernel +revert
theorem NC_coeff_row15 (j : Fin 4) : B557.allZero (B557.psub (NC 15 j) ((ncComputed) 15 j)) = true := by decide +kernel +revert
theorem NC_coeff_row16 (j : Fin 4) : B557.allZero (B557.psub (NC 16 j) ((ncComputed) 16 j)) = true := by decide +kernel +revert
theorem NC_coeff_row17 (j : Fin 4) : B557.allZero (B557.psub (NC 17 j) ((ncComputed) 17 j)) = true := by decide +kernel +revert
theorem NC_coeff_row18 (j : Fin 4) : B557.allZero (B557.psub (NC 18 j) ((ncComputed) 18 j)) = true := by decide +kernel +revert
theorem NC_coeff_row19 (j : Fin 4) : B557.allZero (B557.psub (NC 19 j) ((ncComputed) 19 j)) = true := by decide +kernel +revert
theorem NC_coeff_row20 (j : Fin 4) : B557.allZero (B557.psub (NC 20 j) ((ncComputed) 20 j)) = true := by decide +kernel +revert
theorem NC_coeff_row21 (j : Fin 4) : B557.allZero (B557.psub (NC 21 j) ((ncComputed) 21 j)) = true := by decide +kernel +revert
theorem NC_coeff_row22 (j : Fin 4) : B557.allZero (B557.psub (NC 22 j) ((ncComputed) 22 j)) = true := by decide +kernel +revert
theorem NC_coeff_row23 (j : Fin 4) : B557.allZero (B557.psub (NC 23 j) ((ncComputed) 23 j)) = true := by decide +kernel +revert
theorem NC_coeff (i : Fin 24) (j : Fin 4) : B557.allZero (B557.psub (NC i j) ((ncComputed) i j)) = true := by
  fin_cases i
  exacts [NC_coeff_row0 j, NC_coeff_row1 j, NC_coeff_row2 j, NC_coeff_row3 j, NC_coeff_row4 j, NC_coeff_row5 j, NC_coeff_row6 j, NC_coeff_row7 j, NC_coeff_row8 j, NC_coeff_row9 j, NC_coeff_row10 j, NC_coeff_row11 j, NC_coeff_row12 j, NC_coeff_row13 j, NC_coeff_row14 j, NC_coeff_row15 j, NC_coeff_row16 j, NC_coeff_row17 j, NC_coeff_row18 j, NC_coeff_row19 j, NC_coeff_row20 j, NC_coeff_row21 j, NC_coeff_row22 j, NC_coeff_row23 j]
theorem eval_NC (t : ℝ) : evalMat NC t = evalMat (ncComputed) t := by
  ext i j
  have h := B557.pev_allZero _ (NC_coeff i j) t
  simpa only [B557.pev_psub, sub_eq_zero, evalMat] using h
theorem NPC_coeff_row0 (j : Fin 4) : B557.allZero (B557.psub (NPC 0 j) ((npcComputed) 0 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row1 (j : Fin 4) : B557.allZero (B557.psub (NPC 1 j) ((npcComputed) 1 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row2 (j : Fin 4) : B557.allZero (B557.psub (NPC 2 j) ((npcComputed) 2 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row3 (j : Fin 4) : B557.allZero (B557.psub (NPC 3 j) ((npcComputed) 3 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row4 (j : Fin 4) : B557.allZero (B557.psub (NPC 4 j) ((npcComputed) 4 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row5 (j : Fin 4) : B557.allZero (B557.psub (NPC 5 j) ((npcComputed) 5 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row6 (j : Fin 4) : B557.allZero (B557.psub (NPC 6 j) ((npcComputed) 6 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row7 (j : Fin 4) : B557.allZero (B557.psub (NPC 7 j) ((npcComputed) 7 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row8 (j : Fin 4) : B557.allZero (B557.psub (NPC 8 j) ((npcComputed) 8 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row9 (j : Fin 4) : B557.allZero (B557.psub (NPC 9 j) ((npcComputed) 9 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row10 (j : Fin 4) : B557.allZero (B557.psub (NPC 10 j) ((npcComputed) 10 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row11 (j : Fin 4) : B557.allZero (B557.psub (NPC 11 j) ((npcComputed) 11 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row12 (j : Fin 4) : B557.allZero (B557.psub (NPC 12 j) ((npcComputed) 12 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row13 (j : Fin 4) : B557.allZero (B557.psub (NPC 13 j) ((npcComputed) 13 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row14 (j : Fin 4) : B557.allZero (B557.psub (NPC 14 j) ((npcComputed) 14 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row15 (j : Fin 4) : B557.allZero (B557.psub (NPC 15 j) ((npcComputed) 15 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row16 (j : Fin 4) : B557.allZero (B557.psub (NPC 16 j) ((npcComputed) 16 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row17 (j : Fin 4) : B557.allZero (B557.psub (NPC 17 j) ((npcComputed) 17 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row18 (j : Fin 4) : B557.allZero (B557.psub (NPC 18 j) ((npcComputed) 18 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row19 (j : Fin 4) : B557.allZero (B557.psub (NPC 19 j) ((npcComputed) 19 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row20 (j : Fin 4) : B557.allZero (B557.psub (NPC 20 j) ((npcComputed) 20 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row21 (j : Fin 4) : B557.allZero (B557.psub (NPC 21 j) ((npcComputed) 21 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row22 (j : Fin 4) : B557.allZero (B557.psub (NPC 22 j) ((npcComputed) 22 j)) = true := by decide +kernel +revert
theorem NPC_coeff_row23 (j : Fin 4) : B557.allZero (B557.psub (NPC 23 j) ((npcComputed) 23 j)) = true := by decide +kernel +revert
theorem NPC_coeff (i : Fin 24) (j : Fin 4) : B557.allZero (B557.psub (NPC i j) ((npcComputed) i j)) = true := by
  fin_cases i
  exacts [NPC_coeff_row0 j, NPC_coeff_row1 j, NPC_coeff_row2 j, NPC_coeff_row3 j, NPC_coeff_row4 j, NPC_coeff_row5 j, NPC_coeff_row6 j, NPC_coeff_row7 j, NPC_coeff_row8 j, NPC_coeff_row9 j, NPC_coeff_row10 j, NPC_coeff_row11 j, NPC_coeff_row12 j, NPC_coeff_row13 j, NPC_coeff_row14 j, NPC_coeff_row15 j, NPC_coeff_row16 j, NPC_coeff_row17 j, NPC_coeff_row18 j, NPC_coeff_row19 j, NPC_coeff_row20 j, NPC_coeff_row21 j, NPC_coeff_row22 j, NPC_coeff_row23 j]
theorem eval_NPC (t : ℝ) : evalMat NPC t = evalMat (npcComputed) t := by
  ext i j
  have h := B557.pev_allZero _ (NPC_coeff i j) t
  simpa only [B557.pev_psub, sub_eq_zero, evalMat] using h
theorem XC_coeff_row0 (j : Fin 4) : B557.allZero (B557.psub (XC 0 j) ((pmm (pc XZ) NC) 0 j)) = true := by decide +kernel +revert
theorem XC_coeff_row1 (j : Fin 4) : B557.allZero (B557.psub (XC 1 j) ((pmm (pc XZ) NC) 1 j)) = true := by decide +kernel +revert
theorem XC_coeff_row2 (j : Fin 4) : B557.allZero (B557.psub (XC 2 j) ((pmm (pc XZ) NC) 2 j)) = true := by decide +kernel +revert
theorem XC_coeff_row3 (j : Fin 4) : B557.allZero (B557.psub (XC 3 j) ((pmm (pc XZ) NC) 3 j)) = true := by decide +kernel +revert
theorem XC_coeff_row4 (j : Fin 4) : B557.allZero (B557.psub (XC 4 j) ((pmm (pc XZ) NC) 4 j)) = true := by decide +kernel +revert
theorem XC_coeff_row5 (j : Fin 4) : B557.allZero (B557.psub (XC 5 j) ((pmm (pc XZ) NC) 5 j)) = true := by decide +kernel +revert
theorem XC_coeff_row6 (j : Fin 4) : B557.allZero (B557.psub (XC 6 j) ((pmm (pc XZ) NC) 6 j)) = true := by decide +kernel +revert
theorem XC_coeff_row7 (j : Fin 4) : B557.allZero (B557.psub (XC 7 j) ((pmm (pc XZ) NC) 7 j)) = true := by decide +kernel +revert
theorem XC_coeff_row8 (j : Fin 4) : B557.allZero (B557.psub (XC 8 j) ((pmm (pc XZ) NC) 8 j)) = true := by decide +kernel +revert
theorem XC_coeff_row9 (j : Fin 4) : B557.allZero (B557.psub (XC 9 j) ((pmm (pc XZ) NC) 9 j)) = true := by decide +kernel +revert
theorem XC_coeff_row10 (j : Fin 4) : B557.allZero (B557.psub (XC 10 j) ((pmm (pc XZ) NC) 10 j)) = true := by decide +kernel +revert
theorem XC_coeff_row11 (j : Fin 4) : B557.allZero (B557.psub (XC 11 j) ((pmm (pc XZ) NC) 11 j)) = true := by decide +kernel +revert
theorem XC_coeff_row12 (j : Fin 4) : B557.allZero (B557.psub (XC 12 j) ((pmm (pc XZ) NC) 12 j)) = true := by decide +kernel +revert
theorem XC_coeff_row13 (j : Fin 4) : B557.allZero (B557.psub (XC 13 j) ((pmm (pc XZ) NC) 13 j)) = true := by decide +kernel +revert
theorem XC_coeff_row14 (j : Fin 4) : B557.allZero (B557.psub (XC 14 j) ((pmm (pc XZ) NC) 14 j)) = true := by decide +kernel +revert
theorem XC_coeff_row15 (j : Fin 4) : B557.allZero (B557.psub (XC 15 j) ((pmm (pc XZ) NC) 15 j)) = true := by decide +kernel +revert
theorem XC_coeff_row16 (j : Fin 4) : B557.allZero (B557.psub (XC 16 j) ((pmm (pc XZ) NC) 16 j)) = true := by decide +kernel +revert
theorem XC_coeff_row17 (j : Fin 4) : B557.allZero (B557.psub (XC 17 j) ((pmm (pc XZ) NC) 17 j)) = true := by decide +kernel +revert
theorem XC_coeff_row18 (j : Fin 4) : B557.allZero (B557.psub (XC 18 j) ((pmm (pc XZ) NC) 18 j)) = true := by decide +kernel +revert
theorem XC_coeff_row19 (j : Fin 4) : B557.allZero (B557.psub (XC 19 j) ((pmm (pc XZ) NC) 19 j)) = true := by decide +kernel +revert
theorem XC_coeff_row20 (j : Fin 4) : B557.allZero (B557.psub (XC 20 j) ((pmm (pc XZ) NC) 20 j)) = true := by decide +kernel +revert
theorem XC_coeff_row21 (j : Fin 4) : B557.allZero (B557.psub (XC 21 j) ((pmm (pc XZ) NC) 21 j)) = true := by decide +kernel +revert
theorem XC_coeff_row22 (j : Fin 4) : B557.allZero (B557.psub (XC 22 j) ((pmm (pc XZ) NC) 22 j)) = true := by decide +kernel +revert
theorem XC_coeff_row23 (j : Fin 4) : B557.allZero (B557.psub (XC 23 j) ((pmm (pc XZ) NC) 23 j)) = true := by decide +kernel +revert
theorem XC_coeff (i : Fin 24) (j : Fin 4) : B557.allZero (B557.psub (XC i j) ((pmm (pc XZ) NC) i j)) = true := by
  fin_cases i
  exacts [XC_coeff_row0 j, XC_coeff_row1 j, XC_coeff_row2 j, XC_coeff_row3 j, XC_coeff_row4 j, XC_coeff_row5 j, XC_coeff_row6 j, XC_coeff_row7 j, XC_coeff_row8 j, XC_coeff_row9 j, XC_coeff_row10 j, XC_coeff_row11 j, XC_coeff_row12 j, XC_coeff_row13 j, XC_coeff_row14 j, XC_coeff_row15 j, XC_coeff_row16 j, XC_coeff_row17 j, XC_coeff_row18 j, XC_coeff_row19 j, XC_coeff_row20 j, XC_coeff_row21 j, XC_coeff_row22 j, XC_coeff_row23 j]
theorem eval_XC (t : ℝ) : evalMat XC t = evalMat (pmm (pc XZ) NC) t := by
  ext i j
  have h := B557.pev_allZero _ (XC_coeff i j) t
  simpa only [B557.pev_psub, sub_eq_zero, evalMat] using h
theorem XPC_coeff_row0 (j : Fin 4) : B557.allZero (B557.psub (XPC 0 j) ((pmm (pc XZ) NPC) 0 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row1 (j : Fin 4) : B557.allZero (B557.psub (XPC 1 j) ((pmm (pc XZ) NPC) 1 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row2 (j : Fin 4) : B557.allZero (B557.psub (XPC 2 j) ((pmm (pc XZ) NPC) 2 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row3 (j : Fin 4) : B557.allZero (B557.psub (XPC 3 j) ((pmm (pc XZ) NPC) 3 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row4 (j : Fin 4) : B557.allZero (B557.psub (XPC 4 j) ((pmm (pc XZ) NPC) 4 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row5 (j : Fin 4) : B557.allZero (B557.psub (XPC 5 j) ((pmm (pc XZ) NPC) 5 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row6 (j : Fin 4) : B557.allZero (B557.psub (XPC 6 j) ((pmm (pc XZ) NPC) 6 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row7 (j : Fin 4) : B557.allZero (B557.psub (XPC 7 j) ((pmm (pc XZ) NPC) 7 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row8 (j : Fin 4) : B557.allZero (B557.psub (XPC 8 j) ((pmm (pc XZ) NPC) 8 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row9 (j : Fin 4) : B557.allZero (B557.psub (XPC 9 j) ((pmm (pc XZ) NPC) 9 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row10 (j : Fin 4) : B557.allZero (B557.psub (XPC 10 j) ((pmm (pc XZ) NPC) 10 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row11 (j : Fin 4) : B557.allZero (B557.psub (XPC 11 j) ((pmm (pc XZ) NPC) 11 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row12 (j : Fin 4) : B557.allZero (B557.psub (XPC 12 j) ((pmm (pc XZ) NPC) 12 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row13 (j : Fin 4) : B557.allZero (B557.psub (XPC 13 j) ((pmm (pc XZ) NPC) 13 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row14 (j : Fin 4) : B557.allZero (B557.psub (XPC 14 j) ((pmm (pc XZ) NPC) 14 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row15 (j : Fin 4) : B557.allZero (B557.psub (XPC 15 j) ((pmm (pc XZ) NPC) 15 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row16 (j : Fin 4) : B557.allZero (B557.psub (XPC 16 j) ((pmm (pc XZ) NPC) 16 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row17 (j : Fin 4) : B557.allZero (B557.psub (XPC 17 j) ((pmm (pc XZ) NPC) 17 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row18 (j : Fin 4) : B557.allZero (B557.psub (XPC 18 j) ((pmm (pc XZ) NPC) 18 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row19 (j : Fin 4) : B557.allZero (B557.psub (XPC 19 j) ((pmm (pc XZ) NPC) 19 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row20 (j : Fin 4) : B557.allZero (B557.psub (XPC 20 j) ((pmm (pc XZ) NPC) 20 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row21 (j : Fin 4) : B557.allZero (B557.psub (XPC 21 j) ((pmm (pc XZ) NPC) 21 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row22 (j : Fin 4) : B557.allZero (B557.psub (XPC 22 j) ((pmm (pc XZ) NPC) 22 j)) = true := by decide +kernel +revert
theorem XPC_coeff_row23 (j : Fin 4) : B557.allZero (B557.psub (XPC 23 j) ((pmm (pc XZ) NPC) 23 j)) = true := by decide +kernel +revert
theorem XPC_coeff (i : Fin 24) (j : Fin 4) : B557.allZero (B557.psub (XPC i j) ((pmm (pc XZ) NPC) i j)) = true := by
  fin_cases i
  exacts [XPC_coeff_row0 j, XPC_coeff_row1 j, XPC_coeff_row2 j, XPC_coeff_row3 j, XPC_coeff_row4 j, XPC_coeff_row5 j, XPC_coeff_row6 j, XPC_coeff_row7 j, XPC_coeff_row8 j, XPC_coeff_row9 j, XPC_coeff_row10 j, XPC_coeff_row11 j, XPC_coeff_row12 j, XPC_coeff_row13 j, XPC_coeff_row14 j, XPC_coeff_row15 j, XPC_coeff_row16 j, XPC_coeff_row17 j, XPC_coeff_row18 j, XPC_coeff_row19 j, XPC_coeff_row20 j, XPC_coeff_row21 j, XPC_coeff_row22 j, XPC_coeff_row23 j]
theorem eval_XPC (t : ℝ) : evalMat XPC t = evalMat (pmm (pc XZ) NPC) t := by
  ext i j
  have h := B557.pev_allZero _ (XPC_coeff i j) t
  simpa only [B557.pev_psub, sub_eq_zero, evalMat] using h
end C602LowerCoefficients
