/-
Job zero-full-q-join-027 (slot scout-1). Target Z0-DEC-Q-Join-Lean.

`full_decomposition027` is the COMPLETE UNCHANGED Z0-DEC-Q-Lean conjunction, obtained by joining the
accepted suppliers at their exact accepted types.  Every clause text below is spliced VERBATIM (by
tools/gen027.py, hashes in evidence/spliced-clause-hashes.json) from the accepted source statements:

  (A) signed reconstruction / coordinate inverse / Euclidean Gram for arbitrary z,w  — KWDecomp016.decomposition016_RG
      plus the Finset/colOf reconstruction for both vectors               — KWRawQuadratic026.reconstruction026
  (B) dual basis: the 24 selectors invert `mk24` exactly                   — KWDecomp016.dual_basis016
  (X) all 524 ordered cross pairings vanish (blockOf c ≠ blockOf d)         — KWCrossComplete020.cross_complete020
  (R) all 52 ordered raw restrictions, both FI matrix matches, family-II N/N', both complete FI
      normalization interfaces                                             — KWRestrictionsConsumer024.restrictions_and_normalization024
  (Q) universal evaluated fourteen-block raw quadratic identity, arbitrary z — KWRawQuadratic026.raw_quadratic026
  (D) all 24 selector derivative transports, weighted/explicit/p-weighted derivative Grams, six FI
      derivatives (transport form and literal form), both projected E091 energies
                                                                            — KWSelectorTransport026.* , KWFamilyIDeriv022.dA0…dB2, fullA, fullB

Domain: 0 < h < 1 throughout (only (A),(B) are h-free; they are stated inside the same theorem for a
single returned conjunction).  Actual unshifted `Q012 h z = B012 h z z = ∑ᵢⱼ zᵢ R096(h)ᵢⱼ zⱼ`,
`R096 = H096 − deriv B096`, `sq096 h = √(1−h²)`.  No sign, integrability, endpoint or existence
hypothesis or conclusion.  Neither accepted `Consumer026` module is imported (both share that basename).
-/
import RawQuadratic026
import SelectorTransport026
import ZeroDecomposition016
import RestrictionsConsumer024
import CrossComplete020

set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace KWFullQJoin027

open KWZeroRaw012 KWPhysK2096 KWRawBlocks016 KWBasis016 KWCrossZero016 KWCrossComplete020 KWBasisBridge025
open KWRawRestrictions020 KWRestrictions021 KWFamilyIB021 KWAdmission092 KWFamilyIDeriv022 KWZeroFamilyII013
open KWRestrictionsConsumer024 KWRawQuadratic026 KWSelectorTransport026 KWDecomp016

/-- **Z0-DEC-Q-Join-Lean: the complete unchanged Q conjunction.**  Clauses (A),(B),(X),(R),(Q),(D) as
documented in the module header; each is the accepted supplier's own statement text. -/
theorem full_decomposition027 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    ---------------------------------------------------------------- (A) 016 RG + 026 Finset reconstruction, arbitrary z,w
    (∀ z w : Fin 24 → ℝ,
          recon z = z
            ∧ (z 0 = sel_s0 z
            ∧ z 1 = sel_ap z + sel_am z
            ∧ z 2 = sel_bp z + sel_bm z
            ∧ z 3 = sel_t0 z
            ∧ z 4 = sel_a1 z + sel_u1 z
            ∧ z 5 = sel_b1 z + sel_u2 z
            ∧ z 6 = sel_tp0 z
            ∧ z 7 = -sel_b1 z + sel_u2 z
            ∧ z 8 = sel_a1 z - sel_u1 z
            ∧ z 9 = sel_t1 z
            ∧ z 10 = -sel_a2 z + sel_v1 z
            ∧ z 11 = -sel_b2 z + sel_v2 z
            ∧ z 12 = sel_tp1 z
            ∧ z 13 = -sel_b2 z - sel_v2 z
            ∧ z 14 = sel_a2 z + sel_v1 z
            ∧ z 15 = -sel_b0 z
            ∧ z 16 = sel_de z + sel_tp2 z
            ∧ z 17 = sel_ga z + sel_t2 z
            ∧ z 18 = sel_a0 z
            ∧ z 19 = sel_ga z - sel_t2 z
            ∧ z 20 = -sel_de z + sel_tp2 z
            ∧ z 21 = sel_s21 z
            ∧ z 22 = sel_bp z - sel_bm z
            ∧ z 23 = sel_ap z - sel_am z)
            ∧ (∑ i : Fin 24, (z i) ^ 2) = sel_a0 z ^ 2 + 2 * sel_a1 z ^ 2 + 2 * sel_a2 z ^ 2 + sel_b0 z ^ 2 + 2 * sel_b1 z ^ 2 + 2 * sel_b2 z ^ 2 + sel_t0 z ^ 2 + sel_t1 z ^ 2 + 2 * sel_t2 z ^ 2 + sel_tp0 z ^ 2 + sel_tp1 z ^ 2 + 2 * sel_tp2 z ^ 2 + 2 * sel_u1 z ^ 2 + 2 * sel_v1 z ^ 2 + 2 * sel_u2 z ^ 2 + 2 * sel_v2 z ^ 2 + sel_s0 z ^ 2 + sel_s21 z ^ 2 + 2 * sel_ap z ^ 2 + 2 * sel_am z ^ 2 + 2 * sel_bp z ^ 2 + 2 * sel_bm z ^ 2 + 2 * sel_ga z ^ 2 + 2 * sel_de z ^ 2
            ∧ (∑ i : Fin 24, (w i) ^ 2) = sel_a0 w ^ 2 + 2 * sel_a1 w ^ 2 + 2 * sel_a2 w ^ 2 + sel_b0 w ^ 2 + 2 * sel_b1 w ^ 2 + 2 * sel_b2 w ^ 2 + sel_t0 w ^ 2 + sel_t1 w ^ 2 + 2 * sel_t2 w ^ 2 + sel_tp0 w ^ 2 + sel_tp1 w ^ 2 + 2 * sel_tp2 w ^ 2 + 2 * sel_u1 w ^ 2 + 2 * sel_v1 w ^ 2 + 2 * sel_u2 w ^ 2 + 2 * sel_v2 w ^ 2 + sel_s0 w ^ 2 + sel_s21 w ^ 2 + 2 * sel_ap w ^ 2 + 2 * sel_am w ^ 2 + 2 * sel_bp w ^ 2 + 2 * sel_bm w ^ 2 + 2 * sel_ga w ^ 2 + 2 * sel_de w ^ 2
            ∧ (∑ i : Fin 24, z i * w i) = sel_a0 z * sel_a0 w + 2 * (sel_a1 z * sel_a1 w) + 2 * (sel_a2 z * sel_a2 w) + sel_b0 z * sel_b0 w + 2 * (sel_b1 z * sel_b1 w) + 2 * (sel_b2 z * sel_b2 w) + sel_t0 z * sel_t0 w + sel_t1 z * sel_t1 w + 2 * (sel_t2 z * sel_t2 w) + sel_tp0 z * sel_tp0 w + sel_tp1 z * sel_tp1 w + 2 * (sel_tp2 z * sel_tp2 w) + 2 * (sel_u1 z * sel_u1 w) + 2 * (sel_v1 z * sel_v1 w) + 2 * (sel_u2 z * sel_u2 w) + 2 * (sel_v2 z * sel_v2 w) + sel_s0 z * sel_s0 w + sel_s21 z * sel_s21 w + 2 * (sel_ap z * sel_ap w) + 2 * (sel_am z * sel_am w) + 2 * (sel_bp z * sel_bp w) + 2 * (sel_bm z * sel_bm w) + 2 * (sel_ga z * sel_ga w) + 2 * (sel_de z * sel_de w)
      ∧ (z = fun i => ∑ k : Fin 24, selOf k z * colOf k i)
      ∧ (w = fun i => ∑ k : Fin 24, selOf k w * colOf k i))
    ---------------------------------------------------------------- (B) 016 dual basis
    ∧ (∀ y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de : ℝ,
          sel_a0 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_a0
          ∧ sel_a1 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_a1
          ∧ sel_a2 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_a2
          ∧ sel_b0 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_b0
          ∧ sel_b1 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_b1
          ∧ sel_b2 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_b2
          ∧ sel_t0 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_t0
          ∧ sel_t1 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_t1
          ∧ sel_t2 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_t2
          ∧ sel_tp0 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_tp0
          ∧ sel_tp1 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_tp1
          ∧ sel_tp2 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_tp2
          ∧ sel_u1 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_u1
          ∧ sel_v1 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_v1
          ∧ sel_u2 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_u2
          ∧ sel_v2 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_v2
          ∧ sel_s0 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_s0
          ∧ sel_s21 (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_s21
          ∧ sel_ap (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_ap
          ∧ sel_am (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_am
          ∧ sel_bp (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_bp
          ∧ sel_bm (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_bm
          ∧ sel_ga (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_ga
          ∧ sel_de (mk24 y_a0 y_a1 y_a2 y_b0 y_b1 y_b2 y_t0 y_t1 y_t2 y_tp0 y_tp1 y_tp2 y_u1 y_v1 y_u2 y_v2 y_s0 y_s21 y_ap y_am y_bp y_bm y_ga y_de) = y_de)
    ---------------------------------------------------------------- (X) 020 all 524 ordered cross pairings
    ∧ (∀ c d : Fin 24, blockOf c ≠ blockOf d → B012 h (colOf c) (colOf d) = 0)
    ---------------------------------------------------------------- (R) 024 all 52 restrictions, matrix matches, N/N', FI interfaces
    ∧ (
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
                  = KWFamilyI091.E (familyB092 z) h)))
    ---------------------------------------------------------------- (Q) 026 universal evaluated raw quadratic identity
    ∧ (∀ z : Fin 24 → ℝ,
        Q012 h z
          = (sel_a0 z * sel_a0 z * (2 * (1 - h ^ 2) / h ^ 2) + sel_a0 z * sel_a1 z * (-4 * h) + sel_a0 z * sel_a2 z * (-4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_a1 z * sel_a0 z * (-4 * h) + sel_a1 z * sel_a1 z * ((4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2) + sel_a1 z * sel_a2 z * (-8 * h * sq096 h) + sel_a2 z * sel_a0 z * (-4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_a2 z * sel_a1 z * (-8 * h * sq096 h) + sel_a2 z * sel_a2 z * ((8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2))))
          + (sel_b0 z * sel_b0 z * (2 * (1 - h ^ 2) / h ^ 2) + sel_b0 z * sel_b1 z * (-4 * h) + sel_b0 z * sel_b2 z * (-4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_b1 z * sel_b0 z * (-4 * h) + sel_b1 z * sel_b1 z * ((4 + 4 * h ^ 2 - 8 * h ^ 4) / h ^ 2) + sel_b1 z * sel_b2 z * (-8 * h * sq096 h) + sel_b2 z * sel_b0 z * (-4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_b2 z * sel_b1 z * (-8 * h * sq096 h) + sel_b2 z * sel_b2 z * ((8 - 10 * h ^ 2 + 12 * h ^ 4 - 8 * h ^ 6) / (h ^ 2 * (1 - h ^ 2))))
          + (sel_t0 z * sel_t0 z * (2 * (1 - h ^ 2) / h ^ 2) + sel_t0 z * sel_t1 z * (0) + sel_t0 z * sel_t2 z * (-4 * h) + sel_t1 z * sel_t0 z * (0) + sel_t1 z * sel_t1 z * ((2 - 3 * h ^ 2 + 2 * h ^ 4) / (h ^ 2 * (1 - h ^ 2))) + sel_t1 z * sel_t2 z * (4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_t2 z * sel_t0 z * (-4 * h) + sel_t2 z * sel_t1 z * (4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_t2 z * sel_t2 z * (8 / h ^ 2))
          + (sel_tp0 z * sel_tp0 z * (2 * (1 - h ^ 2) / h ^ 2) + sel_tp0 z * sel_tp1 z * (0) + sel_tp0 z * sel_tp2 z * (4 * h) + sel_tp1 z * sel_tp0 z * (0) + sel_tp1 z * sel_tp1 z * ((2 - 3 * h ^ 2 + 2 * h ^ 4) / (h ^ 2 * (1 - h ^ 2))) + sel_tp1 z * sel_tp2 z * (4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_tp2 z * sel_tp0 z * (4 * h) + sel_tp2 z * sel_tp1 z * (4 * sq096 h * (1 + h ^ 2) / h ^ 2) + sel_tp2 z * sel_tp2 z * (8 / h ^ 2))
          + (sel_u1 z * sel_u1 z * ((4 + 4*h^2 + 8*h^4) / h^2) + sel_u1 z * sel_v1 z * (-8 * h * sq096 h) + sel_v1 z * sel_u1 z * (-8 * h * sq096 h) + sel_v1 z * sel_v1 z * ((14 - 20*h^2 + 8*h^4) / (1 - h^2)))
          + (sel_u2 z * sel_u2 z * ((4 + 4*h^2 + 8*h^4) / h^2) + sel_u2 z * sel_v2 z * (-8 * h * sq096 h) + sel_v2 z * sel_u2 z * (-8 * h * sq096 h) + sel_v2 z * sel_v2 z * ((14 - 20*h^2 + 8*h^4) / (1 - h^2)))
          + (sel_s0 z * sel_s0 z * ((2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2))))
          + (sel_s21 z * sel_s21 z * ((2 - 3*h^2 + 2*h^4) / (h^2 * (1 - h^2))))
          + (sel_ap z * sel_ap z * ((4 - 2*h^2) / (h^2 * (1 - h^2))))
          + (sel_am z * sel_am z * ((4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2))))
          + (sel_bp z * sel_bp z * ((4 + 6*h^2 - 8*h^4) / (h^2 * (1 - h^2))))
          + (sel_bm z * sel_bm z * ((4 - 2*h^2) / (h^2 * (1 - h^2))))
          + (sel_ga z * sel_ga z * (8))
          + (sel_de z * sel_de z * (8)))
    ---------------------------------------------------------------- (D) 026 all-selector transport, derivative Grams, FI derivatives, both E091 energies
    ∧ (∀ z : ℝ → Fin 24 → ℝ, (∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) →
        -- (1) all 24 selector derivative transports
        (∀ k : Fin 24, deriv (fun t => selOf k (z t)) h = selOf k (fun i => deriv (fun t => z t i) h))
        -- (2) weighted derivative Gram decomposition, summed and explicit
        ∧ ((∑ i : Fin 24, (deriv (fun t => z t i) h) ^ 2)
            = ∑ k : Fin 24, wt026 k * (deriv (fun t => selOf k (z t)) h) ^ 2)
        ∧ ((∑ i : Fin 24, (deriv (fun t => z t i) h) ^ 2)
            = (deriv (fun t => selOf 0 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 1 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 2 (z t)) h) ^ 2 + (deriv (fun t => selOf 3 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 4 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 5 (z t)) h) ^ 2 + (deriv (fun t => selOf 6 (z t)) h) ^ 2 + (deriv (fun t => selOf 7 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 8 (z t)) h) ^ 2 + (deriv (fun t => selOf 9 (z t)) h) ^ 2 + (deriv (fun t => selOf 10 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 11 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 12 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 13 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 14 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 15 (z t)) h) ^ 2 + (deriv (fun t => selOf 16 (z t)) h) ^ 2 + (deriv (fun t => selOf 17 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 18 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 19 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 20 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 21 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 22 (z t)) h) ^ 2 + 2 * (deriv (fun t => selOf 23 (z t)) h) ^ 2)
        -- (3) p-weighted form
        ∧ (KWFamilyI091.pw h * (∑ i : Fin 24, (deriv (fun t => z t i) h) ^ 2)
            = KWFamilyI091.pw h * ∑ k : Fin 24, wt026 k * (deriv (fun t => selOf k (z t)) h) ^ 2)
        -- (4) the six family-I derivatives, as selector transports and as the accepted literal formulas
        ∧ (deriv (fun t => familyA092 z t 0) h = deriv (fun t => selOf 0 (z t)) h
          ∧ deriv (fun t => familyA092 z t 1) h = deriv (fun t => selOf 1 (z t)) h
          ∧ deriv (fun t => familyA092 z t 2) h = deriv (fun t => selOf 2 (z t)) h
          ∧ deriv (fun t => familyB092 z t 0) h = deriv (fun t => selOf 3 (z t)) h
          ∧ deriv (fun t => familyB092 z t 1) h = deriv (fun t => selOf 4 (z t)) h
          ∧ deriv (fun t => familyB092 z t 2) h = deriv (fun t => selOf 5 (z t)) h)
        ∧ (deriv (fun t => familyA092 z t 0) h = deriv (fun t => z t 18) h
            ∧ deriv (fun t => familyA092 z t 1) h
                = (deriv (fun t => z t 4) h + deriv (fun t => z t 8) h) / 2
            ∧ deriv (fun t => familyA092 z t 2) h
                = (-deriv (fun t => z t 10) h + deriv (fun t => z t 14) h) / 2)
        ∧ (deriv (fun t => familyB092 z t 0) h = -deriv (fun t => z t 15) h
            ∧ deriv (fun t => familyB092 z t 1) h
                = (deriv (fun t => z t 5) h - deriv (fun t => z t 7) h) / 2
            ∧ deriv (fun t => familyB092 z t 2) h
                = (-deriv (fun t => z t 11) h - deriv (fun t => z t 13) h) / 2)
        -- (5) both complete accepted E091 projected-energy correspondences (need 0<h<1)
        ∧ (KWFamilyI091.pw h * (∑ i : Fin 24, (deriv (fun t => PA z t i) h) ^ 2)
              + B012 h (PA z h) (PA z h) = KWFamilyI091.E (familyA092 z) h)
        ∧ (KWFamilyI091.pw h * (∑ i : Fin 24, (deriv (fun t => PB z t i) h) ^ 2)
              + B012 h (PB z h) (PB z h) = KWFamilyI091.E (familyB092 z) h)) :=
  ⟨fun z w => by
     obtain ⟨a, b, c, d, e⟩ := decomposition016_RG z w
     exact ⟨a, b, c, d, e, reconstruction026 z, reconstruction026 w⟩,
   dual_basis016,
   fun c d hcd => cross_complete020 h h0 h1 c d hcd,
   restrictions_and_normalization024 h h0 h1,
   fun z => raw_quadratic026 h h0 h1 z,
   fun z hd =>
    ⟨all_selector_derivatives026 z h hd,
     weighted_norm026 z h hd,
     weighted_norm_explicit026 z h hd,
     pw_weighted_norm026 z h hd,
     ⟨fiA0_transport026 z h hd, fiA1_transport026 z h hd, fiA2_transport026 z h hd,
      fiB0_transport026 z h hd, fiB1_transport026 z h hd, fiB2_transport026 z h hd⟩,
     ⟨dA0 z h hd, dA1 z h hd, dA2 z h hd⟩,
     ⟨dB0 z h hd, dB1 z h hd, dB2 z h hd⟩,
     fullA z h h0 h1 hd,
     fullB z h h0 h1 hd⟩⟩

end KWFullQJoin027
