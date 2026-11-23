import KerRealSeamACoordNorm1190
import KerRealSeamAHardyFromEnergy1191
import KerRealSeamAWhitneyHardy1191
import KerRealSeamAAffineVolume1194
import KerRealSeamARescaledSmooth1191
import KerRealSeamARescaledMeasurable1191
import KerRealSeamAFrobenius1190
import KerRealSeamAWeightPointwise1191
import KerRealSeamAGradientHeight1194
import KerRealSeamAPotentialBound1198
import KerRealSeamARescaledSystem1193
import KerRealSeamARadiusAlgebra1190
import KerRealSeamAFibreFromBound1191
import KerRealAbstractCliffordLocalSystem1196
import KerRealStep5RowA6S2Weight776

/-!
# J10 seam (a), instantiated (1200)

The accepted 1186 composition `seamA_composition1186` (contract src :211-249), copied, with every
binder other than the seven J10 binders discharged by an accepted theorem:
SA0 (1190), SA1 (1191), SA2 (1191), SA3 (1194), SA5 (1191), SA6 (1191), SA7a (1190), SA7b (1191),
SA7c (1194), SA7d (1198), SA8 (1193), SA9 (1190), F3 (1191), R1 = `localSystemBoundA_1196` (L10) and
S2Weight = 776 `s2Weight`.

This module does NOT import the sorry-bearing 1186 contract (its src :6). The three target Props and
`hardy2` are restated verbatim from contract src :32-50; `zero_mem_half1200` restates contract
src :205-207. The check unit `KerRealSeamACompositionInstantiated1200Check` (which alone imports the
contract) matches all of them to the contract by `Iff.rfl` / `rfl` / type ascription.
-/

set_option autoImplicit false

namespace KerRealSeamACompositionInstantiated1200

open MeasureTheory Set
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation
open KerRealSectorTwoSeamAdapter1183

/-! ## The three target Props and `hardy2`, verbatim from contract src :32-50 -/

/-- Pointwise weakening of accepted Written 1172 (i). -/
def Bound1172i (f : Field) : Prop :=
  ∃ K : ℝ, ∀ z : SpatialPoint, 0 < z 2 → ∀ k : ℕ, k < 6 → |co 2 k f z| ≤ K / Real.sqrt (z 2)

/-- The integrability clause of accepted Written 1172 (ii). -/
def Fibre1172ii (f : Field) : Prop :=
  ∀ q : Fin 2 → ℝ, ∀ y : ℝ, 0 < y →
    IntervalIntegrable
      (fun s => pair (co 2 3 f (![q 0, q 1, s] : SpatialPoint)) (co 2 2 f (![q 0, q 1, s] : SpatialPoint)))
      volume 0 y

/-- The `Hd(f) < ∞` clause of accepted Written 1172 (i). -/
def Hardy1172 (f : Field) : Prop :=
  Integrable (fun z : SpatialPoint => (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2) spatialMeasure

/-- 1172 PROOF §1: `Hd(f) = (∫_H Σ_{k<6} (co 2 k f)² / (z 2)²)^{1/2}` (the `Hardy1172` integrand). -/
noncomputable def hardy2 (f : Field) : ℝ :=
  Real.sqrt (∫ z, (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2 ∂spatialMeasure)

/-! ## Composition, instantiated -/

/-- Contract src :205-207, restated. -/
theorem zero_mem_half1200 : (0 : KerRealE1SymbolBridge924.Z) ∈ KerRealLocalSystem974.ball908 0 (1/2) := by
  refine ⟨by norm_num, ?_⟩
  simp

/-- Seam (a) of J10: the three targets at the literal `f` under the seven J10 binders only.
Body: contract src :221-249, with `sa0 … f3`, `hR1`, `hS2W` the accepted supplier theorems. -/
theorem seamA_instantiated1200
    (d : Data) (_hd : ValidData d) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH)
    (hE : Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 2 f)) z) spatialMeasure)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 2 f)) z = 0) :
    Bound1172i f ∧ Fibre1172ii f ∧ Hardy1172 f := by
  have sa0 := KerRealSeamACoordNorm1190.seamA_SA0_coordNorm1190
  have sa1 := KerRealSeamAHardyFromEnergy1191.seamA_SA1_hardyFromEnergy1191
  have sa2 := KerRealSeamAWhitneyHardy1191.seamA_SA2_whitneyHardy1191
  have sa3 := KerRealSeamAAffineVolume1194.seamA_SA3_affineVolume1194
  have sa5 := KerRealSeamARescaledSmooth1191.seamA_SA5_rescaledSmooth1191
  have sa6 := KerRealSeamARescaledMeasurable1191.seamA_SA6_rescaledMeasurable1191
  have sa7a := KerRealSeamAFrobenius1190.seamA_SA7a_frobenius1190
  have sa7b := KerRealSeamAWeightPointwise1191.seamA_SA7b_weightPointwise1191
  have sa7c := KerRealSeamAGradientHeight1194.seamA_SA7c_gradientHeight1194
  have sa7d := KerRealSeamAPotentialBound1198.seamA_SA7d_potentialBound1198
  have sa8 := KerRealSeamARescaledSystem1193.seamA_SA8_rescaledSystem1193
  have sa9 := KerRealSeamARadiusAlgebra1190.seamA_SA9_radiusAlgebra1190
  have f3 := KerRealSeamAFibreFromBound1191.seamA_F3_fibreFromBound1191
  -- `Sector2Instantiation1175` (contract src :75-77), body inlined; supplier: L10 (1196 src :176).
  have hR1 : ∀ H : Fin 3 → (KerRealAbstractCliffordAlgebra1178.En 6 →L[ℝ] KerRealAbstractCliffordAlgebra1178.En 24),
      KerRealAbstractCliffordAlgebra1178.CliffordRel H → KerRealAbstractCliffordDerivative1178.LocalSystemBoundA H :=
    fun H hH => KerRealAbstractCliffordLocalSystem1196.localSystemBoundA_1196 H hH
  have hS2W : KWSequential713.S2Weight := KerRealStep5RowA6S2Weight776.s2Weight
  -- contract src :221-249, verbatim except `zero_mem_half1186` ↦ `zero_mem_half1200`.
  have hH : Hardy1172 f := sa1 f hf hE
  obtain ⟨C1, hC1, hsys⟩ := hR1 alpha2 cliffordRel_alpha2_1183
  obtain ⟨K2, hK2, hpot⟩ := sa7d sa7a sa7b sa7c d hs hS2W
  have hpt : ∀ z : KerRealE1SymbolBridge924.Z,
      ‖F2 f z‖ ^ 2 = ∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2 := fun z => (sa0 f z).1
  have hB : Bound1172i f := by
    refine ⟨10 * C1 * (1 + K2) ^ 2 * hardy2 f, ?_⟩
    intro c hc k hk
    have hint : IntegrableOn (fun z : SpatialPoint => ‖F2 f z‖ ^ 2)
        (KerRealLocalSystem974.ball908 c (c 2 / 4)) volume := by
      simpa only [hpt] using (sa2 f hH c hc).1
    have hI : (∫ z in KerRealLocalSystem974.ball908 c (c 2 / 4), ‖F2 f z‖ ^ 2) ≤
        (5 * c 2 / 4) ^ 2 * hardy2 f ^ 2 := by
      simpa only [hpt] using (sa2 f hH c hc).2
    have key := hsys (fun q : KerRealE1SymbolBridge924.Z => F2 f (c + (c 2 / 4) • q))
      (fun q : KerRealE1SymbolBridge924.Z => (c 2 / 4) • V2 d (c + (c 2 / 4) • q)) K2 hK2
      (sa5 f hf c hc) (sa6 d hs c hc) ((sa3 c hc (fun z => ‖F2 f z‖ ^ 2)).1.mpr hint)
      (hpot c hc) (sa8 d f hker c hc) 0 zero_mem_half1200
    have h3 := (sa3 c hc (fun z => ‖F2 f z‖ ^ 2)).2
    beta_reduce at key h3
    rw [smul_zero, add_zero, h3] at key
    have hsq := sa9 (c 2) _ (hardy2 f) hc (Real.sqrt_nonneg _) hI
    calc |co 2 k f c| ≤ ‖F2 f c‖ := (sa0 f c).2 k hk
      _ ≤ C1 * (1 + K2) ^ 2 * Real.sqrt (((c 2 / 4) ^ 3)⁻¹ *
            ∫ z in KerRealLocalSystem974.ball908 c (c 2 / 4), ‖F2 f z‖ ^ 2) := key
      _ ≤ C1 * (1 + K2) ^ 2 * (10 * hardy2 f / Real.sqrt (c 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 10 * C1 * (1 + K2) ^ 2 * hardy2 f / Real.sqrt (c 2) := by ring
  exact ⟨hB, f3 f hf hB, hH⟩

end KerRealSeamACompositionInstantiated1200
