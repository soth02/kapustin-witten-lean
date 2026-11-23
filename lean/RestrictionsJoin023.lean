/-
Job `zero-restrictions-join-023`, target `Z0-DEC-R-Join-Lean`: THE JOIN EXPORT.

ONE theorem whose conclusion literally contains, for every `0 < h < 1`:

  (1) the 34 accepted within-block restrictions of
      `KWRestrictionsComplete021.restrictions_and_normalization021`
      -- 9 ordered FI-A entries, 9 ordered FI-B entries, BOTH nine-entry
      family-I matrix matches against `KWFamilyI091.M**`, the 8 pair-block
      entries and the 8 scalar-block restrictions with their `∀ y : ℝ`
      binder and `y*y` factors;
  (2) `∀ a b : Fin 3`, BOTH conjuncts of
      `KWFamilyIIRaw022.familyII_raw_entries022` -- the 18 family-II entries
      at the literal `colT`, `colTp`, `N022`, `Np022`;
  (3) for EVERY `z : ℝ → Fin 24 → ℝ` with `∀ i, DifferentiableAt ℝ (fun t => z t i) h`,
      the ENTIRE conclusion of `KWFamilyIDeriv022.familyI_normalization022` --
      both selector round trips, both projection-nonidentity witnesses, all six
      derivative identities, both derivative Gram identities and BOTH full
      projected-energy correspondences.

Nothing here is a supplied premise: the outer hypotheses are exactly
`(h : ℝ) (h0 : 0 < h) (h1 : h < 1)` and the profile differentiability stays
INSIDE clause (3), so the finite-table claims (1) and (2) acquire no profile
premise.  No new mathematics is proved; every conjunct is discharged by the
accepted export at its accepted type.

Entry partition: 18 family-I + 18 family-II + 8 pair + 8 scalar = 52.
All entries are the RAW derivative-defined `R096 = H096 - deriv B096`; there is
no `R + 2G` shift and no `2I` substitution.  `PA`/`PB` are five-slot block
projections, NOT identities on an arbitrary 24-vector (the nonidentity witnesses
in clause (3) prove this).  Clause (3)'s correspondence is a ONE-BLOCK identity,
not a decomposition of the whole 24-coordinate raw energy.  No sign, positivity,
integrability, endpoint or KW-existence claim is created here.
-/
import RestrictionsComplete021
import FamilyIIRaw022
import FamilyINormalization022

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWRestrictionsJoin023

open KWZeroRaw012 KWPhysK2096 KWRawBlocks016 KWRawRestrictions020 KWRestrictions021
open KWFamilyIB021 KWAdmission092 KWFamilyIDeriv022

/-- **Z0-DEC-R-Join.**  All 52 raw within-block restrictions AND both complete
literal family-I selector/derivative/Gram-to-`E` normalizations, in one export. -/
theorem restrictions_and_normalization023 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ---------------------------------------------------------------- (1) 021
    ((B012 h cA0 cA0 = 2 * (1 - h ^ 2) / h ^ 2
      ∧ B012 h cA0 cA1 = -4 * h ∧ B012 h cA1 cA0 = -4 * h
      ∧ B012 h cA1 cA1 = (4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2
      ∧ B012 h cA0 cA2 = -4 * sq096 h * (1 + h ^ 2) / h ^ 2
      ∧ B012 h cA2 cA0 = -4 * sq096 h * (1 + h ^ 2) / h ^ 2
      ∧ B012 h cA1 cA2 = -8 * h * sq096 h ∧ B012 h cA2 cA1 = -8 * h * sq096 h
      ∧ B012 h cA2 cA2 = (8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2)))
    ∧ (B012 h cB0 cB0 = 2 * (1 - h ^ 2) / h ^ 2
      ∧ B012 h cB0 cB1 = -4 * h ∧ B012 h cB1 cB0 = -4 * h
      ∧ B012 h cB1 cB1 = (4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2
      ∧ B012 h cB0 cB2 = -4 * sq096 h * (1 + h ^ 2) / h ^ 2
      ∧ B012 h cB2 cB0 = -4 * sq096 h * (1 + h ^ 2) / h ^ 2
      ∧ B012 h cB1 cB2 = -8 * h * sq096 h ∧ B012 h cB2 cB1 = -8 * h * sq096 h
      ∧ B012 h cB2 cB2 = (8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2)))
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
    ∧ (∀ y : ℝ,
        Q012 h (quad012 ii0 ii0 ii0 ii0 y 0 0 0) = (y*y) * ((2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2)))
        ∧ Q012 h (quad012 ii21 ii21 ii21 ii21 y 0 0 0) = (y*y) * ((2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2)))
        ∧ Q012 h (quad012 ii1 ii23 ii1 ii23 y (1*y) 0 0) = (y*y) * ((4 - 2*h^2) / (h^2 * (1 - h^2)))
        ∧ Q012 h (quad012 ii1 ii23 ii1 ii23 y ((-1)*y) 0 0) = (y*y) * ((4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2)))
        ∧ Q012 h (quad012 ii2 ii22 ii2 ii22 y (1*y) 0 0) = (y*y) * ((4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2)))
        ∧ Q012 h (quad012 ii2 ii22 ii2 ii22 y ((-1)*y) 0 0) = (y*y) * ((4 - 2*h^2) / (h^2 * (1 - h^2)))
        ∧ Q012 h (quad012 ii17 ii19 ii17 ii19 y (1*y) 0 0) = (y*y) * 8
        ∧ Q012 h (quad012 ii16 ii20 ii16 ii20 y ((-1)*y) 0 0) = (y*y) * 8))
    ---------------------------------------------------------------- (2) II022
    ∧ (∀ a b : Fin 3,
        B012 h (KWZeroFamilyII013.colT a) (KWZeroFamilyII013.colT b)
            = KWFamilyIIRaw022.N022 h a b
          ∧ B012 h (KWZeroFamilyII013.colTp a) (KWZeroFamilyII013.colTp b)
            = KWFamilyIIRaw022.Np022 h a b)
    ---------------------------------------------------------------- (3) FI022
    ∧ (∀ z : ℝ → Fin 24 → ℝ, (∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) →
        ((∀ (y : Fin 3 → ℝ) (t : ℝ), familyA092 (fun _ => embed colA y) t = y)
            ∧ (∀ t : ℝ, embed colA (familyA092 z t) = KWFamilyIDeriv022.PA z t)
            ∧ (∃ (w : ℝ → Fin 24 → ℝ) (t : ℝ), KWFamilyIDeriv022.PA w t ≠ w t))
          ∧ (deriv (fun t => familyA092 z t 0) h = deriv (fun t => z t 18) h
            ∧ deriv (fun t => familyA092 z t 1) h
                = (deriv (fun t => z t 4) h + deriv (fun t => z t 8) h) / 2
            ∧ deriv (fun t => familyA092 z t 2) h
                = (-deriv (fun t => z t 10) h + deriv (fun t => z t 14) h) / 2)
          ∧ ((∑ i : Fin 24, (deriv (fun t => KWFamilyIDeriv022.PA z t i) h) ^ 2)
              = (KWFamilyI091.dy (familyA092 z) 0 h) ^ 2
                + 2 * (KWFamilyI091.dy (familyA092 z) 1 h) ^ 2
                + 2 * (KWFamilyI091.dy (familyA092 z) 2 h) ^ 2)
          ∧ (KWFamilyI091.pw h * (∑ i : Fin 24, (deriv (fun t => KWFamilyIDeriv022.PA z t i) h) ^ 2)
              + B012 h (KWFamilyIDeriv022.PA z h) (KWFamilyIDeriv022.PA z h)
              = KWFamilyI091.E (familyA092 z) h)
          ∧ ((∀ (y : Fin 3 → ℝ) (t : ℝ), familyB092 (fun _ => embed colB y) t = y)
            ∧ (∀ t : ℝ, embed colB (familyB092 z t) = KWFamilyIDeriv022.PB z t)
            ∧ (∃ (w : ℝ → Fin 24 → ℝ) (t : ℝ), KWFamilyIDeriv022.PB w t ≠ w t))
          ∧ (deriv (fun t => familyB092 z t 0) h = -deriv (fun t => z t 15) h
            ∧ deriv (fun t => familyB092 z t 1) h
                = (deriv (fun t => z t 5) h - deriv (fun t => z t 7) h) / 2
            ∧ deriv (fun t => familyB092 z t 2) h
                = (-deriv (fun t => z t 11) h - deriv (fun t => z t 13) h) / 2)
          ∧ ((∑ i : Fin 24, (deriv (fun t => KWFamilyIDeriv022.PB z t i) h) ^ 2)
              = (KWFamilyI091.dy (familyB092 z) 0 h) ^ 2
                + 2 * (KWFamilyI091.dy (familyB092 z) 1 h) ^ 2
                + 2 * (KWFamilyI091.dy (familyB092 z) 2 h) ^ 2)
          ∧ (KWFamilyI091.pw h * (∑ i : Fin 24, (deriv (fun t => KWFamilyIDeriv022.PB z t i) h) ^ 2)
              + B012 h (KWFamilyIDeriv022.PB z h) (KWFamilyIDeriv022.PB z h)
              = KWFamilyI091.E (familyB092 z) h)) :=
  ⟨KWRestrictionsComplete021.restrictions_and_normalization021 h h0 h1,
   fun a b => KWFamilyIIRaw022.familyII_raw_entries022 h h0 h1 a b,
   fun z hd => KWFamilyIDeriv022.familyI_normalization022 z h h0 h1 hd⟩

end KWRestrictionsJoin023
