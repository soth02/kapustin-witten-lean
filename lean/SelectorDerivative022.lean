/-
Job `zero-familyi-derivative-interface-022`, target `Z0-DEC-R-FI-Lean`, part 1.

GENERIC MACHINERY for the two complete family-I `E` normalization interfaces.

Nothing here is a supplied hypothesis: every statement below is proved from the
accepted `ZeroRaw012` / `RawRestrictions020` / `RawRestrictions021` /
`FamilyINormalization021` definitions, the accepted `SeedData091` objects and
the accepted `FamilyIAdmissionData092` literal selectors.

Contents:
 * `embed`      -- the constant signed-column embedding `embed col y = sum_a y a * col a`.
 * `deriv_lincomb` -- ONE generic finite constant-linear derivative transport
   lemma with coordinate differentiability EXPLICIT.  It is stated for an
   arbitrary `Fintype` index, an arbitrary slot map and arbitrary constants, and
   is the only differentiation input used later.
 * `B012_bilin3` -- the literal 9-term expansion of the accepted raw form on a
   3-column span (bilinearity of the accepted `B012` double sum).
 * `gram_expand3` -- the literal 6-term expansion of the Euclidean squared norm.
 * literal column values and the SIX Gram entries of each family-I block.

No energy, sign, positivity, integrability or limit statement appears here.
-/
import FamilyINormalization021
import FamilyIAdmissionData092
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWFamilyIDeriv022

open KWZeroRaw012 KWPhysK2096 KWRawRestrictions020 KWRestrictions021 KWFamilyIB021 KWAdmission092

/-! ## 0.  Index bridges: the literal `Fin 24` numerals used by `familyA092` /
`familyB092` are the accepted named slots of `ZeroRaw012` / `RawRestrictions020`
/ `FamilyINormalization021`.  Proved by kernel decision, once. -/

theorem n18 : (18 : Fin 24) = jj18 := by decide
theorem n15 : (15 : Fin 24) = jj15 := by decide
theorem n4  : (4  : Fin 24) = ii4  := by decide
theorem n5  : (5  : Fin 24) = ii5  := by decide
theorem n7  : (7  : Fin 24) = ii7  := by decide
theorem n8  : (8  : Fin 24) = ii8  := by decide
theorem n10 : (10 : Fin 24) = ii10 := by decide
theorem n11 : (11 : Fin 24) = ii11 := by decide
theorem n13 : (13 : Fin 24) = ii13 := by decide
theorem n14 : (14 : Fin 24) = ii14 := by decide

/-- Value form of the accepted standard basis column. -/
theorem eval_all (a b : Fin 24) : e012 a b = if (b : ℕ) = (a : ℕ) then (1 : ℝ) else 0 := by
  simp only [e012, Fin.ext_iff]

/-! ## 1.  The constant signed-column embedding. -/

/-- `embed col y = sum_{a : Fin 3} y a * col a`, pointwise in the slot index. -/
noncomputable def embed (col : Fin 3 → (Fin 24 → ℝ)) (y : Fin 3 → ℝ) : Fin 24 → ℝ :=
  fun i => ∑ a : Fin 3, y a * col a i

theorem embed_eq (col : Fin 3 → (Fin 24 → ℝ)) (y : Fin 3 → ℝ) (i : Fin 24) :
    embed col y i = y 0 * col 0 i + y 1 * col 1 i + y 2 * col 2 i := by
  simp only [embed, Fin.sum_univ_three]

/-- The literal family-A signed columns `(e18, e4+e8, -e10+e14)` of the accepted
`RawRestrictions020` / `RawRestrictions021` matrix match. -/
noncomputable def colA : Fin 3 → (Fin 24 → ℝ) := ![cA0, cA1, cA2]
/-- The literal family-B signed columns `(-e15, e5-e7, -e11-e13)`. -/
noncomputable def colB : Fin 3 → (Fin 24 → ℝ) := ![cB0, cB1, cB2]

theorem colA0 : colA 0 = cA0 := rfl
theorem colA1 : colA 1 = cA1 := rfl
theorem colA2 : colA 2 = cA2 := rfl
theorem colB0 : colB 0 = cB0 := rfl
theorem colB1 : colB 1 = cB1 := rfl
theorem colB2 : colB 2 = cB2 := rfl

/-! ## 2.  Literal column values. -/

theorem cA0_at (i : Fin 24) : cA0 i = e012 jj18 i := by
  simp only [cA0, quad012]; ring
theorem cA1_at (i : Fin 24) : cA1 i = e012 ii4 i + e012 ii8 i := by
  simp only [cA1, quad012]; ring
theorem cA2_at (i : Fin 24) : cA2 i = -e012 ii10 i + e012 ii14 i := by
  simp only [cA2, quad012]; ring
theorem cB0_at (i : Fin 24) : cB0 i = -e012 jj15 i := by
  simp only [cB0, quad012]; ring
theorem cB1_at (i : Fin 24) : cB1 i = e012 ii5 i - e012 ii7 i := by
  simp only [cB1, quad012]; ring
theorem cB2_at (i : Fin 24) : cB2 i = -e012 ii11 i - e012 ii13 i := by
  simp only [cB2, quad012]; ring

/-! ## 3.  THE generic finite constant-linear derivative transport lemma.

Differentiability of each used coordinate is an EXPLICIT hypothesis; the index
type, the slot map and the constants are arbitrary.  This is the single
differentiation input of the whole packet. -/

theorem deriv_lincomb {ι κ : Type} [Fintype ι] (z : ℝ → κ → ℝ) (σ : ι → κ)
    (c : ι → ℝ) (h : ℝ) (hd : ∀ a : ι, DifferentiableAt ℝ (fun t => z t (σ a)) h) :
    deriv (fun t => ∑ a : ι, c a * z t (σ a)) h
      = ∑ a : ι, c a * deriv (fun t => z t (σ a)) h := by
  have H : HasDerivAt (fun t => ∑ a : ι, c a * z t (σ a))
      (∑ a : ι, c a * deriv (fun t => z t (σ a)) h) h := by
    refine HasDerivAt.sum (fun a _ => ?_)
    exact HasDerivAt.const_mul (c a) ((hd a).hasDerivAt)
  exact H.deriv

/-! ## 4.  Bilinearity of the accepted raw form on a three-column span. -/

theorem B012_bilin3 (h : ℝ) (u v w : Fin 24 → ℝ) (a0 a1 a2 b0 b1 b2 : ℝ) :
    B012 h (fun i => a0 * u i + a1 * v i + a2 * w i)
           (fun i => b0 * u i + b1 * v i + b2 * w i)
      = a0 * b0 * B012 h u u + a0 * b1 * B012 h u v + a0 * b2 * B012 h u w
      + a1 * b0 * B012 h v u + a1 * b1 * B012 h v v + a1 * b2 * B012 h v w
      + a2 * b0 * B012 h w u + a2 * b1 * B012 h w v + a2 * b2 * B012 h w w := by
  simp only [B012]
  have key : ∀ i j : Fin 24,
      (a0 * u i + a1 * v i + a2 * w i) * R096 h i j * (b0 * u j + b1 * v j + b2 * w j)
        = a0 * b0 * (u i * R096 h i j * u j) + a0 * b1 * (u i * R096 h i j * v j)
        + a0 * b2 * (u i * R096 h i j * w j) + a1 * b0 * (v i * R096 h i j * u j)
        + a1 * b1 * (v i * R096 h i j * v j) + a1 * b2 * (v i * R096 h i j * w j)
        + a2 * b0 * (w i * R096 h i j * u j) + a2 * b1 * (w i * R096 h i j * v j)
        + a2 * b2 * (w i * R096 h i j * w j) := by
    intro i j; ring
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => key i j))]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ## 5.  The Euclidean squared-norm expansion on a three-column span. -/

theorem gram_expand3 (u v w : Fin 24 → ℝ) (al be ga : ℝ) :
    (∑ i : Fin 24, (al * u i + be * v i + ga * w i) ^ 2)
      = al ^ 2 * G012 u u + be ^ 2 * G012 v v + ga ^ 2 * G012 w w
        + 2 * al * be * G012 u v + 2 * al * ga * G012 u w + 2 * be * ga * G012 v w := by
  simp only [G012]
  have key : ∀ i : Fin 24, (al * u i + be * v i + ga * w i) ^ 2
      = al ^ 2 * (u i * u i) + be ^ 2 * (v i * v i) + ga ^ 2 * (w i * w i)
        + 2 * al * be * (u i * v i) + 2 * al * ga * (u i * w i)
        + 2 * be * ga * (v i * w i) := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => key i)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]

/-! ## 6.  The six Euclidean Gram entries of each family-I block:
`diag (1, 2, 2)`, off-diagonals zero.  The weight `2` is produced by the
TWO-slot columns; it is not inserted by hand. -/

theorem gram_A00 : G012 cA0 cA0 = 1 := by
  have h1 : (∑ i : Fin 24, cA0 i * cA0 i)
      = 1 * cA0 jj18 + 0 * cA0 jj18 + 0 * cA0 jj18 + 0 * cA0 jj18 :=
    sum_quad_mul cA0 jj18 jj18 jj18 jj18 1 0 0 0
  rw [G012, h1, cA0_at]; simp (config := { decide := true }) [eval_all] <;> norm_num

theorem gram_A11 : G012 cA1 cA1 = 2 := by
  have h1 : (∑ i : Fin 24, cA1 i * cA1 i)
      = 1 * cA1 ii4 + 1 * cA1 ii8 + 0 * cA1 ii10 + 0 * cA1 ii14 :=
    sum_quad_mul cA1 ii4 ii8 ii10 ii14 1 1 0 0
  rw [G012, h1, cA1_at, cA1_at, cA1_at, cA1_at]
  simp (config := { decide := true }) [eval_all, ii4, ii8, ii10, ii14] <;> norm_num

theorem gram_A22 : G012 cA2 cA2 = 2 := by
  have h1 : (∑ i : Fin 24, cA2 i * cA2 i)
      = 0 * cA2 ii4 + 0 * cA2 ii8 + (-1) * cA2 ii10 + 1 * cA2 ii14 :=
    sum_quad_mul cA2 ii4 ii8 ii10 ii14 0 0 (-1) 1
  rw [G012, h1, cA2_at, cA2_at, cA2_at, cA2_at]
  simp (config := { decide := true }) [eval_all, ii4, ii8, ii10, ii14] <;> norm_num

theorem gram_A01 : G012 cA0 cA1 = 0 := by
  have h1 : (∑ i : Fin 24, cA0 i * cA1 i)
      = 1 * cA1 jj18 + 0 * cA1 jj18 + 0 * cA1 jj18 + 0 * cA1 jj18 :=
    sum_quad_mul cA1 jj18 jj18 jj18 jj18 1 0 0 0
  rw [G012, h1, cA1_at]; simp (config := { decide := true }) [eval_all, jj18, ii4, ii8] <;> norm_num

theorem gram_A02 : G012 cA0 cA2 = 0 := by
  have h1 : (∑ i : Fin 24, cA0 i * cA2 i)
      = 1 * cA2 jj18 + 0 * cA2 jj18 + 0 * cA2 jj18 + 0 * cA2 jj18 :=
    sum_quad_mul cA2 jj18 jj18 jj18 jj18 1 0 0 0
  rw [G012, h1, cA2_at]; simp (config := { decide := true }) [eval_all, jj18, ii10, ii14] <;> norm_num

theorem gram_A12 : G012 cA1 cA2 = 0 := by
  have h1 : (∑ i : Fin 24, cA1 i * cA2 i)
      = 1 * cA2 ii4 + 1 * cA2 ii8 + 0 * cA2 ii10 + 0 * cA2 ii14 :=
    sum_quad_mul cA2 ii4 ii8 ii10 ii14 1 1 0 0
  rw [G012, h1, cA2_at, cA2_at, cA2_at, cA2_at]
  simp (config := { decide := true }) [eval_all, ii4, ii8, ii10, ii14] <;> norm_num

theorem gram_B00 : G012 cB0 cB0 = 1 := by
  have h1 : (∑ i : Fin 24, cB0 i * cB0 i)
      = (-1) * cB0 jj15 + 0 * cB0 jj15 + 0 * cB0 jj15 + 0 * cB0 jj15 :=
    sum_quad_mul cB0 jj15 jj15 jj15 jj15 (-1) 0 0 0
  rw [G012, h1, cB0_at]; simp (config := { decide := true }) [eval_all] <;> norm_num

theorem gram_B11 : G012 cB1 cB1 = 2 := by
  have h1 : (∑ i : Fin 24, cB1 i * cB1 i)
      = 1 * cB1 ii5 + (-1) * cB1 ii7 + 0 * cB1 ii11 + 0 * cB1 ii13 :=
    sum_quad_mul cB1 ii5 ii7 ii11 ii13 1 (-1) 0 0
  rw [G012, h1, cB1_at, cB1_at, cB1_at, cB1_at]
  simp (config := { decide := true }) [eval_all, ii5, ii7, ii11, ii13] <;> norm_num

theorem gram_B22 : G012 cB2 cB2 = 2 := by
  have h1 : (∑ i : Fin 24, cB2 i * cB2 i)
      = 0 * cB2 ii5 + 0 * cB2 ii7 + (-1) * cB2 ii11 + (-1) * cB2 ii13 :=
    sum_quad_mul cB2 ii5 ii7 ii11 ii13 0 0 (-1) (-1)
  rw [G012, h1, cB2_at, cB2_at, cB2_at, cB2_at]
  simp (config := { decide := true }) [eval_all, ii5, ii7, ii11, ii13] <;> norm_num

theorem gram_B01 : G012 cB0 cB1 = 0 := by
  have h1 : (∑ i : Fin 24, cB0 i * cB1 i)
      = (-1) * cB1 jj15 + 0 * cB1 jj15 + 0 * cB1 jj15 + 0 * cB1 jj15 :=
    sum_quad_mul cB1 jj15 jj15 jj15 jj15 (-1) 0 0 0
  rw [G012, h1, cB1_at]; simp (config := { decide := true }) [eval_all, jj15, ii5, ii7] <;> norm_num

theorem gram_B02 : G012 cB0 cB2 = 0 := by
  have h1 : (∑ i : Fin 24, cB0 i * cB2 i)
      = (-1) * cB2 jj15 + 0 * cB2 jj15 + 0 * cB2 jj15 + 0 * cB2 jj15 :=
    sum_quad_mul cB2 jj15 jj15 jj15 jj15 (-1) 0 0 0
  rw [G012, h1, cB2_at]; simp (config := { decide := true }) [eval_all, jj15, ii11, ii13] <;> norm_num

theorem gram_B12 : G012 cB1 cB2 = 0 := by
  have h1 : (∑ i : Fin 24, cB1 i * cB2 i)
      = 1 * cB2 ii5 + (-1) * cB2 ii7 + 0 * cB2 ii11 + 0 * cB2 ii13 :=
    sum_quad_mul cB2 ii5 ii7 ii11 ii13 1 (-1) 0 0
  rw [G012, h1, cB2_at, cB2_at, cB2_at, cB2_at]
  simp (config := { decide := true }) [eval_all, ii5, ii7, ii11, ii13] <;> norm_num

end KWFamilyIDeriv022
