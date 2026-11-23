/-
Branch zero-pole-coefficients-020, module 3/3 — `Z0-PASS-C-Lean`, clause 3:
the EXPORTED finite majorant package for the later actual passage.

This module adds no new mathematics.  It bundles the two certified suppliers
into one interface that the consumer instantiates:

  * complete 576-entry coverage of the literal `B096` bound and of the
    `√(1-h²)`-weighted `Bp009` bound on `1/2 ≤ h < 1`;
  * the exact pole matrix: `B096 h i j → -projection_Z i j` as `h → 1⁻`,
    with `projection_Z` the diagonal 0/1 projection onto the twelve
    coordinates {0,1,2,9,10,11,12,13,14,21,22,23};
  * every raw block scalar coefficient in `residue / p + bounded remainder`
    form, with the corrected residue `1` at the scalar rows 7/8.

NO actual `J1` limit, profile rate, integrability or energy sign is asserted
here.  Identifying these literal scalars with the actual blocks is the separate
pending DEC-Q obligation; consuming them for `J1` is `Z0-PASS-F-Lean`.
-/
import PoleMatrix020
import RawResidues020

set_option autoImplicit false

namespace KWPoleCoefficients020

open KWPoleMatrix020 KWRawResidues020 KWPhysK2096 KWCurrent009

/-- **The exported finite coefficient majorant package.** -/
structure PoleCoefficientData020 : Prop where
  /-- Uniform entry bound for the actual `B096`, all 576 positions. -/
  B_bound : ∀ {h : ℝ}, (1 : ℝ) / 2 ≤ h → h < 1 → ∀ i j : Fin 24, |B096 h i j| ≤ 10
  /-- Uniform weighted bound for the actual `Bp009`, all 576 positions. -/
  Bp_bound : ∀ {h : ℝ}, (1 : ℝ) / 2 ≤ h → h < 1 → ∀ i j : Fin 24,
    Real.sqrt (1 - h ^ 2) * |Bp009 h i j| ≤ 92
  /-- Quantitative proximity to the pole matrix, all 576 positions. -/
  B_near_pole : ∀ {h : ℝ}, (1 : ℝ) / 2 ≤ h → h < 1 → ∀ i j : Fin 24,
    |B096 h i j + projection_Z i j| ≤ 8 * sq096 h
  /-- The pole matrix limit itself. -/
  B_limit : ∀ i j : Fin 24, Filter.Tendsto (fun h => B096 h i j)
    (nhdsWithin 1 (Set.Iio 1)) (nhds (-(projection_Z i j)))
  /-- Raw singular scalars: residue over `p` plus an exact remainder. -/
  M22_res : ∀ {h : ℝ}, 0 < h → h < 1 →
    M22coef020 h = 2 / pp020 h + (8 * h ^ 4 - 4 * h ^ 2 + 8) / h ^ 2
  N11_res : ∀ {h : ℝ}, 0 < h → h < 1 →
    N11coef020 h = 1 / pp020 h + 2 * pp020 h / h ^ 2
  P11_res : ∀ {h : ℝ}, 0 < h → h < 1 → P11coef020 h = 2 / pp020 h + 4 * (3 - 2 * h ^ 2)
  /-- The CORRECTED scalar residue at rows 7/8: it is `1`, not `2`. -/
  e_res : ∀ {h : ℝ}, 0 < h → h < 1 → ecoef020 h = 1 / pp020 h + 2 * pp020 h / h ^ 2
  f_res : ∀ {h : ℝ}, 0 < h → h < 1 → fcoef020 h = 2 / pp020 h + 4 / h ^ 2
  g_res : ∀ {h : ℝ}, 0 < h → h < 1 → gcoef020 h = 2 / pp020 h + 4 * (2 * h ^ 2 + 1) / h ^ 2
  /-- Every singular remainder is bounded on the collar. -/
  M22_rem : ∀ {h : ℝ}, (1 : ℝ) / 2 ≤ h → h < 1 → |M22coef020 h - 2 / pp020 h| ≤ 64
  N11_rem : ∀ {h : ℝ}, (1 : ℝ) / 2 ≤ h → h < 1 → |N11coef020 h - 1 / pp020 h| ≤ 64
  P11_rem : ∀ {h : ℝ}, (1 : ℝ) / 2 ≤ h → h < 1 → |P11coef020 h - 2 / pp020 h| ≤ 64
  e_rem : ∀ {h : ℝ}, (1 : ℝ) / 2 ≤ h → h < 1 → |ecoef020 h - 1 / pp020 h| ≤ 64
  f_rem : ∀ {h : ℝ}, (1 : ℝ) / 2 ≤ h → h < 1 → |fcoef020 h - 2 / pp020 h| ≤ 64
  g_rem : ∀ {h : ℝ}, (1 : ℝ) / 2 ≤ h → h < 1 → |gcoef020 h - 2 / pp020 h| ≤ 64
  /-- Every remaining coefficient is bounded near `h = 1`. -/
  regular : ∀ {h s : ℝ}, (1 : ℝ) / 2 ≤ h → h < 1 → 0 < s → s ^ 2 = 1 - h ^ 2 →
    |M00coef020 h| ≤ 64 ∧ |M01coef020 h| ≤ 64 ∧ |M02coef020 h s| ≤ 64 ∧
    |M11coef020 h| ≤ 64 ∧ |M12coef020 h s| ≤ 64 ∧
    |N02coef020 h| ≤ 64 ∧ |Nprime02coef020 h| ≤ 64 ∧ |N12coef020 h s| ≤ 64 ∧
    |N22coef020 h| ≤ 64 ∧ |P00coef020 h| ≤ 64 ∧ |P01coef020 h s| ≤ 64 ∧
    |gammaCoef020| ≤ 64

/-- **The package is inhabited: every clause is a compiled theorem.** -/
theorem poleCoefficients020 : PoleCoefficientData020 where
  B_bound := fun hh hh1 i j => B096_abs_le020 hh hh1 i j
  Bp_bound := fun hh hh1 i j => Bp009_weighted_le020 hh hh1 i j
  B_near_pole := fun hh hh1 i j => B096_sub_pole020 hh hh1 i j
  B_limit := B096_tendsto_pole020
  M22_res := fun h0 h1 => M22_residue020 h0 h1
  N11_res := fun h0 h1 => N11_residue020 h0 h1
  P11_res := fun h0 h1 => P11_residue020 h0 h1
  e_res := fun h0 h1 => e_residue_is_one020 h0 h1
  f_res := fun h0 h1 => f_residue020 h0 h1
  g_res := fun h0 h1 => g_residue020 h0 h1
  M22_rem := fun hh h1 => M22_remainder_bound020 hh h1
  N11_rem := fun hh h1 => N11_remainder_bound020 hh h1
  P11_rem := fun hh h1 => P11_remainder_bound020 hh h1
  e_rem := fun hh h1 => e_remainder_bound020 hh h1
  f_rem := fun hh h1 => f_remainder_bound020 hh h1
  g_rem := fun hh h1 => g_remainder_bound020 hh h1
  regular := fun hh h1 hs0 hs => regular_bounds020 hh h1 hs0 hs

/-- `e` and `N₁₁` are the SAME rational function, which is why written-017
cannot consistently assign them residues `2` and `1`. -/
theorem e_eq_N11_020 (h : ℝ) : ecoef020 h = N11coef020 h := rfl

end KWPoleCoefficients020
