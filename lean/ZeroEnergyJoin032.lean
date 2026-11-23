/-
ZeroEnergyJoin032 — job zero-energy-join-032.  PARENT-SHAPED CONDITIONAL JOIN (explicit hypotheses).

The unconditional target `actual_zero_energy032 : ∀ q hq r hr hm, 0 ≤ E085 q hq r hr` is NOT produced.
This module compiles the assembly from the actual binder path `E085 = 2π ∫ f = 2π (∫D + ∫Ru + ∫Rv)`
(accepted 090 + 031) down to the 28 + 28 block integrals, and closes the sign from: the four FII
components (`fii_all032`, unconditional), the twenty raw contributions (`raw20_all032`,
unconditional), the 28 derivative Gram signs (`der_all_nonneg032`, unconditional), and TWO families
of explicit hypotheses that this job did not compile:
  (FI)   the four family-I integrated signs `0 ≤ ∫ blk029 a w + ∫ blkA/blkB (w)`, a = 0 (A), 1 (B);
  (SUM)  the integral block-sum identities `∫ D = Σ_{b<14} ∫ blk029 b u + Σ_{b<14} ∫ blk029 b v`
         (written with the ten b ≥ 4 blocks bundled as `restD`) and `∫ Ru = Σ_X ∫ blkX(u)`,
         `∫ Rv = Σ_X ∫ blkX(v)` over the fourteen literal raw blocks.
  Each SUM identity follows from the accepted 031 pointwise identities + integrabilities via
  setIntegral_congr / integral_finset_sum; they were NOT compiled here (time).  Nothing else is assumed.
-/
import RawSigns032
import ProfileFinal090

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace KWZeroEnergyJoin032
open Set MeasureTheory
open KWInteger084 KWData086 KWDerInt029 KWRawInt030 KWCompact010 KWProfileData090 KWEnergy085 KWProfileFinal090

/-- Fourteen raw block integrals of a curve, bundled. -/
noncomputable def rawSum032 (z : ℝ → Fin 24 → ℝ) : ℝ :=
  (∫ h in Ioo (0:ℝ) 1, blkA h (z h)) + (∫ h in Ioo (0:ℝ) 1, blkB h (z h))
  + (∫ h in Ioo (0:ℝ) 1, blkT h (z h)) + (∫ h in Ioo (0:ℝ) 1, blkTp h (z h))
  + (∫ h in Ioo (0:ℝ) 1, blkU1 h (z h)) + (∫ h in Ioo (0:ℝ) 1, blkU2 h (z h))
  + (∫ h in Ioo (0:ℝ) 1, blkS0 h (z h)) + (∫ h in Ioo (0:ℝ) 1, blkS21 h (z h))
  + (∫ h in Ioo (0:ℝ) 1, blkAp h (z h)) + (∫ h in Ioo (0:ℝ) 1, blkAm h (z h))
  + (∫ h in Ioo (0:ℝ) 1, blkBp h (z h)) + (∫ h in Ioo (0:ℝ) 1, blkBm h (z h))
  + (∫ h in Ioo (0:ℝ) 1, blkGa h (z h)) + (∫ h in Ioo (0:ℝ) 1, blkDe h (z h))

/-- Derivative block integrals of a curve: the four named (A,B,T,T') plus the ten remaining. -/
noncomputable def derSum032 (z : ℝ → Fin 24 → ℝ) : ℝ :=
  (∫ h in Ioo (0:ℝ) 1, blk029 0 z h) + (∫ h in Ioo (0:ℝ) 1, blk029 1 z h)
  + (∫ h in Ioo (0:ℝ) 1, blk029 2 z h) + (∫ h in Ioo (0:ℝ) 1, blk029 3 z h)
  + (∫ h in Ioo (0:ℝ) 1, blk029 4 z h) + (∫ h in Ioo (0:ℝ) 1, blk029 5 z h)
  + (∫ h in Ioo (0:ℝ) 1, blk029 6 z h) + (∫ h in Ioo (0:ℝ) 1, blk029 7 z h)
  + (∫ h in Ioo (0:ℝ) 1, blk029 8 z h) + (∫ h in Ioo (0:ℝ) 1, blk029 9 z h)
  + (∫ h in Ioo (0:ℝ) 1, blk029 10 z h) + (∫ h in Ioo (0:ℝ) 1, blk029 11 z h)
  + (∫ h in Ioo (0:ℝ) 1, blk029 12 z h) + (∫ h in Ioo (0:ℝ) 1, blk029 13 z h)

/-- **Conditional zero-mode sign.**  Hypotheses (FI) and (SUM) are the exact uncompiled residual. -/
theorem zero_energy_of_FI_SUM032 (q : Pair084) (hq : PairCore084 q) (r : ℝ) (hr : 0 < r)
    (hm : Mode084 0 q r)
    (hFIAu : 0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 0 (uMer086 q r) h) + ∫ h in Ioo (0:ℝ) 1, blkA h (uMer086 q r h))
    (hFIBu : 0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 1 (uMer086 q r) h) + ∫ h in Ioo (0:ℝ) 1, blkB h (uMer086 q r h))
    (hFIAv : 0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 0 (vMer086 q r) h) + ∫ h in Ioo (0:ℝ) 1, blkA h (vMer086 q r h))
    (hFIBv : 0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 1 (vMer086 q r) h) + ∫ h in Ioo (0:ℝ) 1, blkB h (vMer086 q r h))
    (hSumD : (∫ h in Ioo (0:ℝ) 1, D010 q r h) = derSum032 (uMer086 q r) + derSum032 (vMer086 q r))
    (hSumRu : (∫ h in Ioo (0:ℝ) 1, Ru010 q r h) = rawSum032 (uMer086 q r))
    (hSumRv : (∫ h in Ioo (0:ℝ) 1, Rv010 q r h) = rawSum032 (vMer086 q r)) :
    0 ≤ E085 q hq r hr := by
  have hE := physical_profile_energy090 q hq 0 r hr hm
  have hF := KWPassageF2031.passage_identity031 q hq r hr hm
  obtain ⟨hTu, hTpu, hTv, hTpv⟩ := fii_all032 q hq r hr hm
  obtain ⟨u1, u2, s0u, s21u, apu, amu, bpu, bmu, gau, deu, v1, v2, s0v, s21v, apv, amv, bpv, bmv, gav, dev⟩ :=
    raw20_all032 q r
  have hd : ∀ b : Fin 14, 0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 b (uMer086 q r) h)
      ∧ 0 ≤ (∫ h in Ioo (0:ℝ) 1, blk029 b (vMer086 q r) h) := der_all_nonneg032 q r
  have hf : 0 ≤ ∫ h in Ioo (0:ℝ) 1, profileDensity090 0 q r h := by
    rw [hF, hSumD, hSumRu, hSumRv]
    unfold derSum032 rawSum032
    have := hd 4; have := hd 5; have := hd 6; have := hd 7; have := hd 8; have := hd 9
    have := hd 10; have := hd 11; have := hd 12; have := hd 13
    linarith [hTu, hTpu, hTv, hTpv, hFIAu, hFIBu, hFIAv, hFIBv, (hd 4).1, (hd 4).2, (hd 5).1, (hd 5).2,
      (hd 6).1, (hd 6).2, (hd 7).1, (hd 7).2, (hd 8).1, (hd 8).2, (hd 9).1, (hd 9).2, (hd 10).1, (hd 10).2,
      (hd 11).1, (hd 11).2, (hd 12).1, (hd 12).2, (hd 13).1, (hd 13).2]
  rw [hE]
  exact mul_nonneg (by positivity) hf

end KWZeroEnergyJoin032
