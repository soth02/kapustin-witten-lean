/-
FIGlue033 — job zero-energy-residual-033 (target Z0-E-Join-Lean; changed-mechanism repair of partial 032).
R1: the FOUR family-I glue signs hFIAu / hFIBu / hFIAv / hFIBv of the accepted parent-shaped conditional
`KWZeroEnergyJoin032.zero_energy_of_FI_SUM032`, compiled bottom-up from pinned accepted declarations only:
  pointwise  blk029 0 z h + blkA h (z h) = KWFamilyI091.E (familyA092 z) h   (0<h<1, z differentiable at h)
    = blkA_explicit029 (derivative block, weights (1,2,2) on selOf 0,1,2)
    + fiA0/1/2_transport026 (family-I derivatives are selector transports)
    + fullA / gradA (022: complete family-I E normalization)
    + B012_bilin3 on `embed colA` against the NINE cA entries of restrictions_and_normalization021 (1)
  (B analogue: owned blkB_explicit033, fiB*_transport026, fullB/gradB, colB, the nine cB entries of (2)),
then setIntegral_congr on Ioo 0 1 + integral_add with the accepted integrabilities (blocks_all029, raw_int030)
and the accepted integrated family-I sign familyI_actual_admission092.  Written-026 clause FI lifted to Lean.
No sign, block, integrability, endpoint or compensating-term premise.  Nothing is assumed, moved or dropped.
-/
import ZeroEnergyJoin032
import FullPassage031
import RestrictionsComplete021
import FamilyIActual092

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace KWZeroEnergyResidual033
open Set MeasureTheory
open KWInteger084 KWData086 KWDerInt029 KWRawInt030 KWCompact010 KWEnergy085
open KWZeroRaw012 KWPhysK2096 KWBasis016 KWBasisBridge025 KWSelectorTransport026
open KWRawRestrictions020 KWRestrictions021 KWFamilyIB021 KWAdmission092 KWFamilyIDeriv022
open KWRestrictionsComplete021 KWCurrent009 KWZeroEnergyJoin032 KWFamilyIActual092

/-! ### Selector aliases (definitional) -/
theorem selOf0 (z : Fin 24 → ℝ) : selOf 0 z = sel_a0 z := rfl
theorem selOf1 (z : Fin 24 → ℝ) : selOf 1 z = sel_a1 z := rfl
theorem selOf2 (z : Fin 24 → ℝ) : selOf 2 z = sel_a2 z := rfl
theorem selOf3 (z : Fin 24 → ℝ) : selOf 3 z = sel_b0 z := rfl
theorem selOf4 (z : Fin 24 → ℝ) : selOf 4 z = sel_b1 z := rfl
theorem selOf5 (z : Fin 24 → ℝ) : selOf 5 z = sel_b2 z := rfl

/-- Explicit form of the B block: weights `(1,2,2)` on `(b0,b1,b2) = (selOf 3, selOf 4, selOf 5)`
(mirror of the accepted `blkA_explicit029`). -/
theorem blkB_explicit033 (z : ℝ → Fin 24 → ℝ) (h : ℝ) :
    blk029 1 z h = p096 h * (1 * (dsel029 z 3 h) ^ 2 + 2 * (dsel029 z 4 h) ^ 2
      + 2 * (dsel029 z 5 h) ^ 2) := by
  have hS : Finset.univ.filter (fun k : Fin 24 => g029 k = 1) = {3, 4, 5} := by decide
  unfold blk029; rw [hS]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  have h3 : w029 3 = 1 := rfl
  have h4 : w029 4 = 2 := rfl
  have h5 : w029 5 = 2 := rfl
  rw [h3, h4, h5]; ring

/-! ### The embedded family-I columns as literal linear combinations of the nine-entry columns -/
theorem embedA_lin (y : Fin 3 → ℝ) :
    embed colA y = fun i => y 0 * cA0 i + y 1 * cA1 i + y 2 * cA2 i := by
  funext i; rw [embed_eq]; rfl
theorem embedB_lin (y : Fin 3 → ℝ) :
    embed colB y = fun i => y 0 * cB0 i + y 1 * cB1 i + y 2 * cB2 i := by
  funext i; rw [embed_eq]; rfl

/-- **B012 bilinear expansion (A).**  The raw pairing of the family-A projection is the literal raw A block:
nine `cA` entries, nothing else. -/
theorem B012_PA_eq_blkA (z : ℝ → Fin 24 → ℝ) (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (PA z h) (PA z h) = blkA h (z h) := by
  obtain ⟨⟨e00, e01, e10, e11, e02, e20, e12, e21, e22⟩, -⟩ :=
    restrictions_and_normalization021 h h0 h1
  rw [← embedA_sel, embedA_lin, B012_bilin3, e00, e01, e10, e11, e02, e20, e12, e21, e22]
  unfold blkA
  simp only [sel_a0, sel_a1, sel_a2, familyA092_zero, familyA092_one, familyA092_two]

/-- **B012 bilinear expansion (B).** -/
theorem B012_PB_eq_blkB (z : ℝ → Fin 24 → ℝ) (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    B012 h (PB z h) (PB z h) = blkB h (z h) := by
  obtain ⟨-, ⟨e00, e01, e10, e11, e02, e20, e12, e21, e22⟩, -⟩ :=
    restrictions_and_normalization021 h h0 h1
  rw [← embedB_sel, embedB_lin, B012_bilin3, e00, e01, e10, e11, e02, e20, e12, e21, e22]
  unfold blkB
  simp only [sel_b0, sel_b1, sel_b2, familyB092_zero, familyB092_one, familyB092_two]

/-- **GATE (FI-A pointwise).**  Derivative A block plus raw A block IS the accepted family-I energy density
of the family-A selection, on the original domain, for any curve differentiable at `h`. -/
theorem fiA_pointwise033 (z : ℝ → Fin 24 → ℝ) (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    blk029 0 z h + blkA h (z h) = KWFamilyI091.E (familyA092 z) h := by
  rw [← fullA z h h0 h1 hd, gradA z h hd, B012_PA_eq_blkA z h h0 h1, blkA_explicit029]
  have d0 := fiA0_transport026 z h hd
  have d1 := fiA1_transport026 z h hd
  have d2 := fiA2_transport026 z h hd
  unfold dsel029 KWFamilyI091.dy KWFamilyI091.pw p096
  rw [d0, d1, d2]
  ring

theorem fiB_pointwise033 (z : ℝ → Fin 24 → ℝ) (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hd : ∀ i : Fin 24, DifferentiableAt ℝ (fun t => z t i) h) :
    blk029 1 z h + blkB h (z h) = KWFamilyI091.E (familyB092 z) h := by
  rw [← fullB z h h0 h1 hd, gradB z h hd, B012_PB_eq_blkB z h h0 h1, blkB_explicit033]
  have d0 := fiB0_transport026 z h hd
  have d1 := fiB1_transport026 z h hd
  have d2 := fiB2_transport026 z h hd
  unfold dsel029 KWFamilyI091.dy KWFamilyI091.pw p096
  rw [d0, d1, d2]
  ring

/-- Integration of a pointwise glue identity against the accepted integrated family-I sign. -/
theorem fi_integrated033 (z : ℝ → Fin 24 → ℝ) (b : Fin 14) (R : ℝ → (Fin 24 → ℝ) → ℝ)
    (y : ℝ → Fin 3 → ℝ)
    (hpt : ∀ h : ℝ, 0 < h → h < 1 → blk029 b z h + R h (z h) = KWFamilyI091.E y h)
    (hI1 : IntegrableOn (blk029 b z) (Ioo (0:ℝ) 1) volume)
    (hI2 : IntegrableOn (fun h => R h (z h)) (Ioo (0:ℝ) 1) volume)
    (hE : 0 ≤ ∫ h in Ioo (0:ℝ) 1, KWFamilyI091.E y h) :
    0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 b z h) + ∫ h in Ioo (0:ℝ) 1, R h (z h) := by
  have hc : (∫ h in Ioo (0:ℝ) 1, (blk029 b z h + R h (z h)))
      = ∫ h in Ioo (0:ℝ) 1, KWFamilyI091.E y h := by
    first
      | exact setIntegral_congr_fun measurableSet_Ioo (fun h hh => hpt h hh.1 hh.2)
      | exact setIntegral_congr measurableSet_Ioo (fun h hh => hpt h hh.1 hh.2)
  have hadd : (∫ h in Ioo (0:ℝ) 1, (blk029 b z h + R h (z h)))
      = (∫ h in Ioo (0:ℝ) 1, blk029 b z h) + ∫ h in Ioo (0:ℝ) 1, R h (z h) :=
    integral_add hI1 hI2
  linarith [hadd, hc, hE]

/-! ### The four FI hypotheses of the printed parent signature, under exactly the five original binders -/

theorem fiAu033 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) (hm : Mode084 0 q r) :
    0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 0 (uMer086 q r) h) + ∫ h in Ioo (0:ℝ) 1, blkA h (uMer086 q r h) := by
  obtain ⟨-, -, hu, -⟩ := raw_int030 q hq r hr hm
  refine fi_integrated033 (uMer086 q r) 0 blkA (uA092 q r) ?_
    ((blocks_all029 q hq r hr hm 0).1.2.2) hu.1 (familyI_actual_admission092 q hq r hr hm).2.1
  intro h h0 h1
  exact fiA_pointwise033 (uMer086 q r) h h0 h1
    (fun i => (hasDerivAt_u009 q hq r h0 h1 i).differentiableAt)

theorem fiBu033 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) (hm : Mode084 0 q r) :
    0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 1 (uMer086 q r) h) + ∫ h in Ioo (0:ℝ) 1, blkB h (uMer086 q r h) := by
  obtain ⟨-, -, hu, -⟩ := raw_int030 q hq r hr hm
  refine fi_integrated033 (uMer086 q r) 1 blkB (uB092 q r) ?_
    ((blocks_all029 q hq r hr hm 1).1.2.2) hu.2.1 (familyI_actual_admission092 q hq r hr hm).2.2.1
  intro h h0 h1
  exact fiB_pointwise033 (uMer086 q r) h h0 h1
    (fun i => (hasDerivAt_u009 q hq r h0 h1 i).differentiableAt)

theorem fiAv033 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) (hm : Mode084 0 q r) :
    0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 0 (vMer086 q r) h) + ∫ h in Ioo (0:ℝ) 1, blkA h (vMer086 q r h) := by
  obtain ⟨-, -, -, hv⟩ := raw_int030 q hq r hr hm
  refine fi_integrated033 (vMer086 q r) 0 blkA (vA092 q r) ?_
    ((blocks_all029 q hq r hr hm 0).2.2.2) hv.1 (familyI_actual_admission092 q hq r hr hm).2.2.2.1
  intro h h0 h1
  exact fiA_pointwise033 (vMer086 q r) h h0 h1
    (fun i => (hasDerivAt_v009 q hq r h0 h1 i).differentiableAt)

theorem fiBv033 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r) (hm : Mode084 0 q r) :
    0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 1 (vMer086 q r) h) + ∫ h in Ioo (0:ℝ) 1, blkB h (vMer086 q r h) := by
  obtain ⟨-, -, -, hv⟩ := raw_int030 q hq r hr hm
  refine fi_integrated033 (vMer086 q r) 1 blkB (vB092 q r) ?_
    ((blocks_all029 q hq r hr hm 1).2.2.2) hv.2.1 (familyI_actual_admission092 q hq r hr hm).2.2.2.2
  intro h h0 h1
  exact fiB_pointwise033 (vMer086 q r) h h0 h1
    (fun i => (hasDerivAt_v009 q hq r h0 h1 i).differentiableAt)

end KWZeroEnergyResidual033
