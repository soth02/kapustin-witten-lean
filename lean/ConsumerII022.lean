/-
  Job zero-familyii-raw-interface-022 -- SEPARATE IMPORTING CONSUMER.

  Frozen plan: "A separate final ConsumerII022 imports only FamilyIIRaw022 and
  invokes the indexed theorem for arbitrary a,b in both triples."

  This module imports NOTHING but FamilyIIRaw022.  It is the shape in which
  Z0-DEC-R-Join-Lean is intended to consume the exact missing eighteen entries
  alongside the accepted thirty-four.
-/
import FamilyIIRaw022

set_option autoImplicit false

namespace KWConsumerII022

open KWFamilyIIRaw022 KWZeroRaw012 KWZeroFamilyII013 KWPhysK2096

/-- Arbitrary ordered index, first family-II triple `T = (e3, e9, e17 - e19)`. -/
theorem consumer_T022 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (a b : Fin 3) :
    B012 h (colT a) (colT b) = N022 h a b :=
  (familyII_raw_entries022 h h0 h1 a b).1

/-- Arbitrary ordered index, second family-II triple `T' = (e6, e12, e16 + e20)`. -/
theorem consumer_Tp022 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (a b : Fin 3) :
    B012 h (colTp a) (colTp b) = Np022 h a b :=
  (familyII_raw_entries022 h h0 h1 a b).2

/-- Both 3x3 raw targets are symmetric, so the enumerated transposes agree. -/
theorem N022_symm022 (h : ℝ) (a b : Fin 3) : N022 h a b = N022 h b a := by
  fin_cases a <;> fin_cases b <;> rfl

theorem Np022_symm022 (h : ℝ) (a b : Fin 3) : Np022 h a b = Np022 h b a := by
  fin_cases a <;> fin_cases b <;> rfl

/-- The restricted raw pairing is symmetric in its two family-II arguments. -/
theorem consumer_T022_symm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (a b : Fin 3) :
    B012 h (colT a) (colT b) = B012 h (colT b) (colT a) := by
  rw [consumer_T022 h h0 h1 a b, consumer_T022 h h0 h1 b a, N022_symm022]

theorem consumer_Tp022_symm (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (a b : Fin 3) :
    B012 h (colTp a) (colTp b) = B012 h (colTp b) (colTp a) := by
  rw [consumer_Tp022 h h0 h1 a b, consumer_Tp022 h h0 h1 b a, Np022_symm022]

/-- **The join-shaped consumer.**  The restricted quadratic form of the ACTUAL
derivative-defined `R096` on an arbitrary family-II coefficient vector `y` is the
unweighted `Fin 3` double sum of the DEFINED raw matrix.  This is exactly the
form in which the R-join reads a three-column block. -/
theorem consumer_quad_T022 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 3 → ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, y a * B012 h (colT a) (colT b) * y b)
      = Q013 (N022 h) y := by
  unfold Q013
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [consumer_T022 h h0 h1 a b]

theorem consumer_quad_Tp022 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (y : Fin 3 → ℝ) :
    (∑ a : Fin 3, ∑ b : Fin 3, y a * B012 h (colTp a) (colTp b) * y b)
      = Q013 (Np022 h) y := by
  unfold Q013
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  rw [consumer_Tp022 h h0 h1 a b]

/-- Non-vacuity at a concrete admissible height: the interface really pins a
nonzero number, and the two triples disagree there. -/
theorem consumer_nonvacuous022 :
    B012 (3 / 5 : ℝ) (colT 0) (colT 2) ≠ B012 (3 / 5 : ℝ) (colTp 0) (colTp 2) :=
  raw_02_signs_differ022

end KWConsumerII022
