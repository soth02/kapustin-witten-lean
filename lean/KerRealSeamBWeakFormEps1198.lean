import KerRealSeamBTruncatedFTC1195
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# J10 seam (b) unit U1d (1198): weak form of the truncated-primitive height identities at fixed ε

Port of accepted Written 1174 PROOF Prop 2 Step 3 (the ε form), 1183 contract unit `U1d_stmt`. For a field `f`
that is C^∞ on the open upper half space `spatialH` and satisfies rows 15 and 18 (`Rows1518`) there, heights
`0 < ε ≤ y`, and every real test `φ : ℝ² → ℝ` that is C^∞ with compact support,

* `∫ (R_ε ∂_wφ + I_ε ∂_xφ) = −∫ (A(·,y) − A(·,ε)) φ`,
* `∫ (I_ε ∂_wφ − R_ε ∂_xφ) = −∫ (B(·,y) − B(·,ε)) φ`,

with `R_ε = truncR f ε y`, `I_ε = truncI f ε y`, `A = co 2 0 f`, `B = co 2 1 f` (volume on `Fin 2 → ℝ`).

Route. Mathlib's `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` in the directions `Pi.single 1 1`
(`∂_w`) and `Pi.single 0 1` (`∂_x`), with `f := R_ε` or `I_ε` (C^∞ by the accepted U1b theorem
`seamB_truncatedPrimitives1192`) and `g := φ`; every integrability side condition is continuity times compact
support of `φ` or of its directional derivative. The pointwise identities of the accepted U1c theorem
`seamB_truncatedFTC1195` then close each identity under the integral.

`WeakAt` restates verbatim the premise-free definition of the 1183 contract (src :74-76); `dX`, `dW`, `Rows1518`
are the accepted U1c module's verbatim restatements, `truncR`, `truncI` the accepted U1b module's. This module does
not import the 1183 contract.
-/

set_option autoImplicit false

namespace KerRealSeamBWeakFormEps1198

open MeasureTheory Set
open KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KerRealSeamBTruncatedPrimitives1192 KerRealSeamBTruncatedFTC1195

/-- 1174 PROOF (2.1) against one real test `φ` (verbatim 1183 contract `WeakAt`, src :74-76). -/
def WeakAt (P Q a b φ : (Fin 2 → ℝ) → ℝ) : Prop :=
  (∫ q, (P q * dW φ q + Q q * dX φ q)) = -∫ q, a q * φ q ∧
  (∫ q, (Q q * dW φ q - P q * dX φ q)) = -∫ q, b q * φ q

/-- `1 ≤ ∞` in `WithTop ℕ∞` (smoothness order `↑(⊤ : ℕ∞)`). -/
theorem one_le_infty1198 : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  WithTop.coe_le_coe.2 le_top

/-- `P · ∂_vφ` is integrable on `ℝ²` for `P` C^1 and `φ` C^1 with compact support. -/
theorem integrable_mul_fderiv1198 (P φ : (Fin 2 → ℝ) → ℝ) (hP : ContDiff ℝ 1 P) (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) (v : Fin 2 → ℝ) :
    Integrable (fun q => P q * fderiv ℝ φ q v) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact hP.continuous.mul ((hφ.continuous_fderiv le_rfl).clm_apply continuous_const)
  · exact (hcs.fderiv_apply (𝕜 := ℝ) v).mul_left

/-- `∂_vP · φ` is integrable on `ℝ²` for `P` C^1 and `φ` continuous with compact support. -/
theorem integrable_fderiv_mul1198 (P φ : (Fin 2 → ℝ) → ℝ) (hP : ContDiff ℝ 1 P) (hφ : Continuous φ)
    (hcs : HasCompactSupport φ) (v : Fin 2 → ℝ) :
    Integrable (fun q => fderiv ℝ P q v * φ q) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact ((hP.continuous_fderiv le_rfl).clm_apply continuous_const).mul hφ
  · exact hcs.mul_left

/-- `P · φ` is integrable on `ℝ²` for `P`, `φ` continuous and `φ` compactly supported. -/
theorem integrable_mul1198 (P φ : (Fin 2 → ℝ) → ℝ) (hP : Continuous P) (hφ : Continuous φ)
    (hcs : HasCompactSupport φ) :
    Integrable (fun q => P q * φ q) := by
  apply Continuous.integrable_of_hasCompactSupport
  · exact hP.mul hφ
  · exact hcs.mul_left

/-- Integration by parts on `ℝ²` in a direction `v`: `∫ P ∂_vφ = −∫ ∂_vP φ` (P C^1, φ C^1 compactly supported). -/
theorem ibp_dir1198 (P φ : (Fin 2 → ℝ) → ℝ) (hP : ContDiff ℝ 1 P) (hφ : ContDiff ℝ 1 φ)
    (hcs : HasCompactSupport φ) (v : Fin 2 → ℝ) :
    ∫ q, P q * fderiv ℝ φ q v = -∫ q, fderiv ℝ P q v * φ q :=
  integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (integrable_fderiv_mul1198 P φ hP hφ.continuous hcs v)
    (integrable_mul_fderiv1198 P φ hP hφ hcs v)
    (integrable_mul1198 P φ hP.continuous hφ.continuous hcs)
    (hP.differentiable le_rfl) (hφ.differentiable le_rfl)

/-- U1d (1198): weak form of (2.2) at fixed `ε` against real C_c^∞ tests on `ℝ²`
(1183 contract `U1d_stmt`; 1174 PROOF Prop 2 Step 3). -/
theorem seamB_weakFormEps1198 :
    ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → (∀ z ∈ spatialH, Rows1518 f z) →
      ∀ ε y : ℝ, 0 < ε → ε ≤ y → ∀ φ : (Fin 2 → ℝ) → ℝ,
        ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
        WeakAt (truncR f ε y) (truncI f ε y)
          (fun q => co 2 0 f (![q 0, q 1, y] : SpatialPoint) - co 2 0 f (![q 0, q 1, ε] : SpatialPoint))
          (fun q => co 2 1 f (![q 0, q 1, y] : SpatialPoint) - co 2 1 f (![q 0, q 1, ε] : SpatialPoint))
          φ := by
  intro f hf hrows ε y hε hεy φ hφ hcs
  obtain ⟨hR, hI, -⟩ := seamB_truncatedPrimitives1192 f hf ε y hε hεy
  have hFTC := seamB_truncatedFTC1195 f hf hrows ε y hε hεy
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_infty1198
  have hR1 : ContDiff ℝ 1 (truncR f ε y) := hR.of_le one_le_infty1198
  have hI1 : ContDiff ℝ 1 (truncI f ε y) := hI.of_le one_le_infty1198
  -- the four integrations by parts
  have ibpRW : ∫ q, truncR f ε y q * dW φ q = -∫ q, dW (truncR f ε y) q * φ q :=
    ibp_dir1198 _ φ hR1 hφ1 hcs (Pi.single 1 1)
  have ibpIX : ∫ q, truncI f ε y q * dX φ q = -∫ q, dX (truncI f ε y) q * φ q :=
    ibp_dir1198 _ φ hI1 hφ1 hcs (Pi.single 0 1)
  have ibpIW : ∫ q, truncI f ε y q * dW φ q = -∫ q, dW (truncI f ε y) q * φ q :=
    ibp_dir1198 _ φ hI1 hφ1 hcs (Pi.single 1 1)
  have ibpRX : ∫ q, truncR f ε y q * dX φ q = -∫ q, dX (truncR f ε y) q * φ q :=
    ibp_dir1198 _ φ hR1 hφ1 hcs (Pi.single 0 1)
  -- integrability of the eight integrands
  have iRW : Integrable (fun q => truncR f ε y q * dW φ q) :=
    integrable_mul_fderiv1198 _ φ hR1 hφ1 hcs (Pi.single 1 1)
  have iIX : Integrable (fun q => truncI f ε y q * dX φ q) :=
    integrable_mul_fderiv1198 _ φ hI1 hφ1 hcs (Pi.single 0 1)
  have iIW : Integrable (fun q => truncI f ε y q * dW φ q) :=
    integrable_mul_fderiv1198 _ φ hI1 hφ1 hcs (Pi.single 1 1)
  have iRX : Integrable (fun q => truncR f ε y q * dX φ q) :=
    integrable_mul_fderiv1198 _ φ hR1 hφ1 hcs (Pi.single 0 1)
  have jRW : Integrable (fun q => dW (truncR f ε y) q * φ q) :=
    integrable_fderiv_mul1198 _ φ hR1 hφ1.continuous hcs (Pi.single 1 1)
  have jIX : Integrable (fun q => dX (truncI f ε y) q * φ q) :=
    integrable_fderiv_mul1198 _ φ hI1 hφ1.continuous hcs (Pi.single 0 1)
  have jIW : Integrable (fun q => dW (truncI f ε y) q * φ q) :=
    integrable_fderiv_mul1198 _ φ hI1 hφ1.continuous hcs (Pi.single 1 1)
  have jRX : Integrable (fun q => dX (truncR f ε y) q * φ q) :=
    integrable_fderiv_mul1198 _ φ hR1 hφ1.continuous hcs (Pi.single 0 1)
  -- the pointwise identities of U1c, multiplied by φ
  have key1 : (fun q => dW (truncR f ε y) q * φ q + dX (truncI f ε y) q * φ q) =
      fun q => (co 2 0 f (![q 0, q 1, y] : SpatialPoint) - co 2 0 f (![q 0, q 1, ε] : SpatialPoint)) * φ q := by
    funext q
    rw [← add_mul, (hFTC q).1]
  have key2 : (fun q => dW (truncI f ε y) q * φ q - dX (truncR f ε y) q * φ q) =
      fun q => (co 2 1 f (![q 0, q 1, y] : SpatialPoint) - co 2 1 f (![q 0, q 1, ε] : SpatialPoint)) * φ q := by
    funext q
    rw [← sub_mul, (hFTC q).2]
  refine ⟨?_, ?_⟩
  · calc (∫ q, (truncR f ε y q * dW φ q + truncI f ε y q * dX φ q))
          = (∫ q, truncR f ε y q * dW φ q) + ∫ q, truncI f ε y q * dX φ q := integral_add iRW iIX
      _ = -((∫ q, dW (truncR f ε y) q * φ q) + ∫ q, dX (truncI f ε y) q * φ q) := by
          rw [ibpRW, ibpIX]; ring
      _ = -∫ q, (dW (truncR f ε y) q * φ q + dX (truncI f ε y) q * φ q) := by
          rw [integral_add jRW jIX]
      _ = -∫ q, (co 2 0 f (![q 0, q 1, y] : SpatialPoint) - co 2 0 f (![q 0, q 1, ε] : SpatialPoint)) * φ q := by
          rw [key1]
  · calc (∫ q, (truncI f ε y q * dW φ q - truncR f ε y q * dX φ q))
          = (∫ q, truncI f ε y q * dW φ q) - ∫ q, truncR f ε y q * dX φ q := integral_sub iIW iRX
      _ = -((∫ q, dW (truncI f ε y) q * φ q) - ∫ q, dX (truncR f ε y) q * φ q) := by
          rw [ibpIW, ibpRX]; ring
      _ = -∫ q, (dW (truncI f ε y) q * φ q - dX (truncR f ε y) q * φ q) := by
          rw [integral_sub jIW jRX]
      _ = -∫ q, (co 2 1 f (![q 0, q 1, y] : SpatialPoint) - co 2 1 f (![q 0, q 1, ε] : SpatialPoint)) * φ q := by
          rw [key2]

end KerRealSeamBWeakFormEps1198
