import GmOffDiagSym159
open scoped BigOperators
open GmOffDiagSym159
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmConjKernel266

theorem conj_cR (P : Matrix (Fin 24) (Fin 24) ℚ) :
    (cR P).map (starRingEnd ℂ) = cR P := by
  ext i j
  simp [cR]

theorem conj_Ec (a : ℤ) : (Ec a).map (starRingEnd ℂ) = Ec a :=
  conj_cR _

theorem conj_add (A B : M24) :
    (A + B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) := by
  ext i j
  simp

theorem conj_neg (A : M24) :
    (-A).map (starRingEnd ℂ) = -A.map (starRingEnd ℂ) := by
  ext i j
  simp

theorem conj_rsmul (k : ℝ) (A : M24) :
    ((k : ℂ) • A).map (starRingEnd ℂ) = (k : ℂ) • A.map (starRingEnd ℂ) := by
  ext i j
  simp

theorem conj_mul (A B : M24) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) := by
  exact Matrix.map_mul

theorem conj_blk
    (hT : ∀ n : Fin 3 → ℤ, (Tn (-n)).map (starRingEnd ℂ) = Tn n)
    (n : Fin 3 → ℤ) (a : ℕ) (k1 k2 k3 k4 : ℝ) :
    (blk (-n) a k1 k2 k3 k4).map (starRingEnd ℂ) = blk n a k1 k2 k3 k4 := by
  simp only [blk, conj_add, conj_rsmul, conj_mul, conj_Ec, hT]

theorem conj_plusBlk
    (hL : ∀ n : Fin 3 → ℤ, lam (-n) = lam n)
    (hT : ∀ n : Fin 3 → ℤ, (Tn (-n)).map (starRingEnd ℂ) = Tn n)
    (n : Fin 3 → ℤ) (a : ℕ) (y s : ℝ) :
    (kPlusBlk (-n) a y s).map (starRingEnd ℂ) = kPlusBlk n a y s := by
  simp only [kPlusBlk, hL]
  exact conj_blk hT n a _ _ _ _

theorem conj_minusBlk
    (hL : ∀ n : Fin 3 → ℤ, lam (-n) = lam n)
    (hT : ∀ n : Fin 3 → ℤ, (Tn (-n)).map (starRingEnd ℂ) = Tn n)
    (n : Fin 3 → ℤ) (a : ℕ) (y s : ℝ) :
    (kMinusBlk (-n) a y s).map (starRingEnd ℂ) = kMinusBlk n a y s := by
  simp only [kMinusBlk, hL]
  exact conj_blk hT n a _ _ _ _

theorem conj_kPlus266
    (hL : ∀ n : Fin 3 → ℤ, lam (-n) = lam n)
    (hT : ∀ n : Fin 3 → ℤ, (Tn (-n)).map (starRingEnd ℂ) = Tn n)
    (n : Fin 3 → ℤ) (y s : ℝ) :
    (kPlus (-n) y s).map (starRingEnd ℂ) = kPlus n y s := by
  by_cases hn : n = 0
  · subst n
    simp only [neg_zero, kPlus, if_pos rfl, if_true, conj_add, conj_rsmul, conj_Ec]
  · simp only [kPlus, if_neg hn, if_neg (neg_ne_zero.mpr hn), conj_add,
      conj_plusBlk hL hT]

theorem conj_kMinus266
    (hL : ∀ n : Fin 3 → ℤ, lam (-n) = lam n)
    (hT : ∀ n : Fin 3 → ℤ, (Tn (-n)).map (starRingEnd ℂ) = Tn n)
    (n : Fin 3 → ℤ) (y s : ℝ) :
    (kMinus (-n) y s).map (starRingEnd ℂ) = kMinus n y s := by
  by_cases hn : n = 0
  · subst n
    simp only [neg_zero, kMinus, if_pos rfl, if_true, conj_neg, conj_add, conj_rsmul, conj_Ec]
  · simp only [kMinus, if_neg hn, if_neg (neg_ne_zero.mpr hn), conj_add,
      conj_minusBlk hL hT]
end GmConjKernel266
