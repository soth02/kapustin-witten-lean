/-
Job `zero-restriction-normalization-repair-021`, target Z0-DEC-R-Lean: EXPORT.

One theorem holding, for arbitrary real block coefficients and every `0 < h < 1`:

  * ALL EIGHTEEN family-I within-block entries -- the nine ordered `FI-A` entries
    and the nine ordered `FI-B` entries -- at literal selectors, signs and values;
  * BOTH complete family-I `E` normalization matches against `SeedData091`;
  * the EIGHT pair-block entries (`P1`, `P2`), reused from the ACCEPTED
    `KWZeroRaw012` restrictions, whose literal values are the written014 `P`;
  * the EIGHT scalar-block restrictions (`E0`, `E21`, `A1`, `A2`, `B1`, `B2`,
    `C`, `D`), reused from the ACCEPTED `KWZeroRaw012` restrictions, in their
    accepted arbitrary-coefficient form.

That is 34 of the 52 within-block entries of the fourteen fixed restrictions.
The EIGHTEEN family-II entries (`FII-T`, `FII-T'`, matrices `N` and `N'`) are
NOT supplied here and remain OPEN; nothing below asserts them.  No cross-zero
premise, no shifted `R + 2G` substitution and no positivity claim is used.

Raw versus shifted: every entry below is the RAW derivative-defined `R096`.
Family-I Gram weights are `diag(1,2,2)`; the family-II Gram `diag(1,1,2)` is not
touched here because no family-II entry is claimed.
-/
import FamilyINormalization021

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWRestrictionsComplete021

open KWZeroRaw012 KWPhysK2096 KWRawBlocks016 KWRawRestrictions020 KWRestrictions021 KWFamilyIB021

/-- **Z0-DEC-R (partial export).**  Eighteen family-I entries, both family-I `E`
matches, eight pair entries and eight scalar restrictions, unconditionally. -/
theorem restrictions_and_normalization021 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    -- (1) the nine ordered FI-A entries
    (B012 h cA0 cA0 = 2 * (1 - h ^ 2) / h ^ 2
      ∧ B012 h cA0 cA1 = -4 * h ∧ B012 h cA1 cA0 = -4 * h
      ∧ B012 h cA1 cA1 = (4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2
      ∧ B012 h cA0 cA2 = -4 * sq096 h * (1 + h ^ 2) / h ^ 2
      ∧ B012 h cA2 cA0 = -4 * sq096 h * (1 + h ^ 2) / h ^ 2
      ∧ B012 h cA1 cA2 = -8 * h * sq096 h ∧ B012 h cA2 cA1 = -8 * h * sq096 h
      ∧ B012 h cA2 cA2 = (8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2)))
    -- (2) the nine ordered FI-B entries
    ∧ (B012 h cB0 cB0 = 2 * (1 - h ^ 2) / h ^ 2
      ∧ B012 h cB0 cB1 = -4 * h ∧ B012 h cB1 cB0 = -4 * h
      ∧ B012 h cB1 cB1 = (4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2
      ∧ B012 h cB0 cB2 = -4 * sq096 h * (1 + h ^ 2) / h ^ 2
      ∧ B012 h cB2 cB0 = -4 * sq096 h * (1 + h ^ 2) / h ^ 2
      ∧ B012 h cB1 cB2 = -8 * h * sq096 h ∧ B012 h cB2 cB1 = -8 * h * sq096 h
      ∧ B012 h cB2 cB2 = (8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2)))
    -- (3) BOTH complete family-I E normalization matches
    ∧ ((B012 h cA0 cA0 = KWFamilyI091.M00 h ∧ B012 h cA0 cA1 = KWFamilyI091.M01 h
        ∧ B012 h cA1 cA0 = KWFamilyI091.M01 h ∧ B012 h cA1 cA1 = KWFamilyI091.M11 h
        ∧ B012 h cA0 cA2 = KWFamilyI091.M02 h ∧ B012 h cA2 cA0 = KWFamilyI091.M02 h
        ∧ B012 h cA1 cA2 = KWFamilyI091.M12 h ∧ B012 h cA2 cA1 = KWFamilyI091.M12 h
        ∧ B012 h cA2 cA2 = KWFamilyI091.M22 h)
      ∧ (B012 h cB0 cB0 = KWFamilyI091.M00 h ∧ B012 h cB0 cB1 = KWFamilyI091.M01 h
        ∧ B012 h cB1 cB0 = KWFamilyI091.M01 h ∧ B012 h cB1 cB1 = KWFamilyI091.M11 h
        ∧ B012 h cB0 cB2 = KWFamilyI091.M02 h ∧ B012 h cB2 cB0 = KWFamilyI091.M02 h
        ∧ B012 h cB1 cB2 = KWFamilyI091.M12 h ∧ B012 h cB2 cB1 = KWFamilyI091.M12 h
        ∧ B012 h cB2 cB2 = KWFamilyI091.M22 h))
    -- (4) the eight pair-block entries (accepted 012 values)
    ∧ (B012 h (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0) (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0)
          = (4 + 4*h^2 + 8*h^4) / h^2
      ∧ B012 h (quad012 ii4 ii8 ii10 ii14 0 0 1 1) (quad012 ii4 ii8 ii10 ii14 0 0 1 1)
          = (14 - 20*h^2 + 8*h^4) / (1 - h^2)
      ∧ B012 h (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0) (quad012 ii4 ii8 ii10 ii14 0 0 1 1)
          = -8 * h * sq096 h
      ∧ B012 h (quad012 ii4 ii8 ii10 ii14 0 0 1 1) (quad012 ii4 ii8 ii10 ii14 1 (-1) 0 0)
          = -8 * h * sq096 h
      ∧ B012 h (quad012 ii5 ii7 ii11 ii13 1 1 0 0) (quad012 ii5 ii7 ii11 ii13 1 1 0 0)
          = (4 + 4*h^2 + 8*h^4) / h^2
      ∧ B012 h (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1)) (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1))
          = (14 - 20*h^2 + 8*h^4) / (1 - h^2)
      ∧ B012 h (quad012 ii5 ii7 ii11 ii13 1 1 0 0) (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1))
          = -8 * h * sq096 h
      ∧ B012 h (quad012 ii5 ii7 ii11 ii13 0 0 1 (-1)) (quad012 ii5 ii7 ii11 ii13 1 1 0 0)
          = -8 * h * sq096 h)
    -- (5) the eight scalar-block restrictions, for EVERY real coefficient y
    ∧ (∀ y : ℝ,
        Q012 h (quad012 ii0 ii0 ii0 ii0 y 0 0 0) = (y*y) * ((2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2)))
        ∧ Q012 h (quad012 ii21 ii21 ii21 ii21 y 0 0 0) = (y*y) * ((2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2)))
        ∧ Q012 h (quad012 ii1 ii23 ii1 ii23 y (1*y) 0 0) = (y*y) * ((4 - 2*h^2) / (h^2 * (1 - h^2)))
        ∧ Q012 h (quad012 ii1 ii23 ii1 ii23 y ((-1)*y) 0 0) = (y*y) * ((4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2)))
        ∧ Q012 h (quad012 ii2 ii22 ii2 ii22 y (1*y) 0 0) = (y*y) * ((4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2)))
        ∧ Q012 h (quad012 ii2 ii22 ii2 ii22 y ((-1)*y) 0 0) = (y*y) * ((4 - 2*h^2) / (h^2 * (1 - h^2)))
        ∧ Q012 h (quad012 ii17 ii19 ii17 ii19 y (1*y) 0 0) = (y*y) * 8
        ∧ Q012 h (quad012 ii16 ii20 ii16 ii20 y ((-1)*y) 0 0) = (y*y) * 8) := by
  refine ⟨⟨entry_A_00 h h0 h1, entry_A_01 h h0 h1, entry_A_10 h h0 h1, entry_A_11 h h0 h1,
      entry_A_02 h h0 h1, entry_A_20 h h0 h1, entry_A_12 h h0 h1, entry_A_21 h h0 h1,
      entry_A_22 h h0 h1⟩,
    ⟨entry_B_00 h h0 h1, entry_B_01 h h0 h1, entry_B_10 h h0 h1, entry_B_11 h h0 h1,
      entry_B_02 h h0 h1, entry_B_20 h h0 h1, entry_B_12 h h0 h1, entry_B_21 h h0 h1,
      entry_B_22 h h0 h1⟩,
    familyI_both_E_matches h h0 h1,
    ⟨M00_P1 h h0 h1, M11_P1 h h0 h1, M01_P1 h h0 h1, M10_P1 h h0 h1,
      M00_P2 h h0 h1, M11_P2 h h0 h1, M01_P2 h h0 h1, M10_P2 h h0 h1⟩,
    fun y => ⟨restr_E0 h h0 h1 y, restr_E21 h h0 h1 y, restr_A1 h h0 h1 y,
      restr_A2 h h0 h1 y, restr_B1 h h0 h1 y, restr_B2 h h0 h1 y,
      restr_C h h0 h1 y, restr_D h h0 h1 y⟩⟩

end KWRestrictionsComplete021
