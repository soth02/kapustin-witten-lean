import KerRealSectorTwoSeamAdapter1183

/-!
# J10 seam (a) unit SA5 (1191): smoothness of the rescaled sector-2 field on the unit ball

Target: the accepted contract unit `KerRealSeamAPort1186.SA5_stmt`
(kerreal-seamaport-1186-0c3dee src/KerRealSeamAPortContract1186.lean:125-128), stated here verbatim
(same `open` lines) and NOT imported (the contract module carries 14 `sorry` unit theorems).

Proof (Mathlib only, no project theorem):
* `F2 f x = coeff2 f (zOf x) = (WithLp.equiv 2 _).symm (fun k => co 2 k f x)` and
  `co 2 k f z = ⟪f z, b_k⟫` (796): each coordinate is a fixed continuous linear functional of `f z`,
  so `F2 f` is `C^∞` on `spatialH` (`contDiffOn_piLp`, `ContDiffOn.inner`);
* the affine map `q ↦ c + (c 2 / 4) • q` is `C^∞` and maps `ball908 0 1` into `spatialH`
  (`q 2 > -1` on the open unit ball, so the height is `c 2 + (c 2 / 4) q 2 > (3/4) c 2 > 0`);
* `ContDiffOn.comp`.
Proof shape copied from accepted off-path 999 `guard_smooth999` (template only; not imported).
-/

set_option autoImplicit false

namespace KerRealSeamARescaledSmooth1191

open MeasureTheory Set
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation
open KerRealSectorTwoSeamAdapter1183

/-- `F2 f` is smooth on the half space when `f` is: each of its six coordinates is the inner
product of `f` with a fixed vector. -/
theorem sectorTwoField_contDiffOn_spatialH1191 (f : Field)
    (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (F2 f) spatialH := by
  apply (contDiffOn_piLp 2).mpr
  intro k
  exact ContDiffOn.inner ℝ hf contDiffOn_const

/-- The quarter-radius affine map sends the open unit ball `ball908 0 1` into `spatialH`. -/
theorem quarterAffine_mapsTo_spatialH1191 (c : SpatialPoint) (hc : 0 < c 2) :
    Set.MapsTo (fun q : KerRealE1SymbolBridge924.Z => c + (c 2 / 4) • q)
      (KerRealLocalSystem974.ball908 0 1) spatialH := by
  intro q hq
  have hs := hq.2
  rw [Fin.sum_univ_three] at hs
  simp only [Pi.zero_apply, sub_zero, one_pow] at hs
  have hq2 : -1 < q 2 := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1), sq_nonneg (q 2 + 1)]
  show 0 < (c + (c 2 / 4) • q) 2
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith [mul_pos hc (by linarith : (0:ℝ) < q 2 + 1)]

/-- SA5: the accepted contract unit `KerRealSeamAPort1186.SA5_stmt` (1186 src :125-128). -/
theorem seamA_SA5_rescaledSmooth1191 :
    ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → ∀ c : SpatialPoint, 0 < c 2 →
      ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun q : KerRealE1SymbolBridge924.Z => F2 f (c + (c 2 / 4) • q))
        (KerRealLocalSystem974.ball908 0 1) := by
  intro f hf c hc
  have hA : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q : KerRealE1SymbolBridge924.Z => c + (c 2 / 4) • q) :=
    contDiff_const.add (contDiff_id.const_smul (c 2 / 4))
  exact (sectorTwoField_contDiffOn_spatialH1191 f hf).comp hA.contDiffOn
    (quarterAffine_mapsTo_spatialH1191 c hc)

end KerRealSeamARescaledSmooth1191
