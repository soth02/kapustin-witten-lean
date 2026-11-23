import Row0
import Row1
import Row2
import Row3
import Row4
import Row5
import Row6
import Row7

/-!
# Job 335 (ENERGY-STEPC3-HENT-Lean, repair 2): `HEnt` for every entry of `Mth`, assembled from the eight row modules

* `entry_generic`: for ANY `A P P' : Fields` with `|A l k| ≤ B` and `|P l k - P' l k| ≤ B` (24 atoms), every one of
  the 24 × 8 × 3 entries of `Mlin A P 0 P'` on the coordinate basis `E p` is `≤ B` (each entry is a single signed
  atom or 0: value lemmas `KWRows335R{r}.v_slm_r_k`, one per entry);
* `HConn` / `HHiggs`: the named gauged-background bounds on the strip (081 A_O / S3 content as hypotheses; 322 STATEMENT):
  gauged connection `A_d + g ⊗ e₀` and rotated Higgs minus frozen, each component `≤ κ/y`;
* `HEnt_of_bounds`: `HEnt d D dD θ g κ`; `multBound_of_bounds`: `MultBound D dD (24κ) (Mth d θ g)` through the
  accepted 307 `multBound_of_HEnt`; `AOTyped_of_bounds`: the literal 307 binder `AOSplitTheta d` with its `HEnt`
  clause replaced by `HConn ∧ HHiggs`, then `AOTyped_of_theta`.
No `maxHeartbeats` option anywhere.
-/

set_option autoImplicit false

noncomputable section

namespace KWHEnt335

open KWA3StaticSlices KWStaticKWAlgebra KWOperatorConjugation

/-- All 576 entries of the bracket-difference multiplier against `(0, P')` are bounded by the atom bound. -/
theorem entry_generic (A P P' : Fields) (B : ℝ) (hA : ∀ l k, |A l k| ≤ B) (hP : ∀ l k, |P l k - P' l k| ≤ B)
    (p : Fin 2 × Fin 4 × Fin 3) (r : Fin 8) (k : Fin 3) :
    |KWWDZ269.Mlin A P 0 P' (KWMTheta307.E p) r k| ≤ B := by
  fin_cases r
  · exact KWRows335R0.row_0 A P P' B hA hP p k
  · exact KWRows335R1.row_1 A P P' B hA hP p k
  · exact KWRows335R2.row_2 A P P' B hA hP p k
  · exact KWRows335R3.row_3 A P P' B hA hP p k
  · exact KWRows335R4.row_4 A P P' B hA hP p k
  · exact KWRows335R5.row_5 A P P' B hA hP p k
  · exact KWRows335R6.row_6 A P P' B hA hP p k
  · exact KWRows335R7.row_7 A P P' B hA hP p k

/-- Named gauged-connection bound on the strip: `|(A_d z)_l^k + g_l(z)·(e₀)^k| ≤ κ/y`. -/
def HConn (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) (g : SpatialPoint → Fin 4 → ℝ)
    (κ : ℝ) : Prop :=
  ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD, ∀ l k,
    |(staticSliceBackground d).1 z l k + g z l * KWMTheta307.e0 k| ≤ κ / z 2

/-- Named rotated-Higgs bound on the strip: `|(R(θ)ᵀ Φ_d z)_l^k - (frozenPhi z)_l^k| ≤ κ/y`. -/
def HHiggs (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : SpatialPoint → ℝ)
    (κ : ℝ) : Prop :=
  ∀ z ∈ KWEnergyStepC3S11Lean245.strip D dD, ∀ l k,
    |KWLeafO112.rotT (θ z) ((staticSliceBackground d).2 z l) k - KWLeafO112.frozenPhi z l k| ≤ κ / z 2

/-- **`HEnt` for every entry** of `Mth` from the two named background bounds (`frozenA z = 0` definitionally). -/
theorem HEnt_of_bounds (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : SpatialPoint → ℝ)
    (g : SpatialPoint → Fin 4 → ℝ) (κ : ℝ) (hC : HConn d D dD g κ) (hH : HHiggs d D dD θ κ) :
    KWMTheta307.HEnt d D dD θ g κ := by
  intro z hz p r k
  exact entry_generic (fun l => (staticSliceBackground d).1 z l + g z l • KWMTheta307.e0)
    (fun l => KWLeafO112.rotT (θ z) ((staticSliceBackground d).2 z l)) (KWLeafO112.frozenPhi z) (κ / z 2)
    (fun l k => by first | simpa using hC z hz l k | exact hC z hz l k) (fun l k => hH z hz l k) p r k

/-- **Exported**: `MultBound D dD (24κ) (Mth d θ g)` from `HConn`, `HHiggs` (through 307 `multBound_of_HEnt`). -/
theorem multBound_of_bounds (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ) (κ : ℝ) (hC : HConn d D dD g κ)
    (hH : HHiggs d D dD θ κ) :
    KWEnergyStepC3WDNorm265.MultBound D dD (24 * κ) (KWMTheta307.Mth d θ g) :=
  KWMTheta307.multBound_of_HEnt d D dD θ g κ (HEnt_of_bounds d D dD θ g κ hC hH)

/-- Consumer seam: the literal 307 binder `AOSplitTheta d` (MTheta307.lean:175) with its `HEnt` clause supplied by
`HEnt_of_bounds`. -/
theorem AOSplitTheta_of_bounds (d : KWTargetApproximation.Data)
    (h : ∀ D : Set (ℝ × ℝ), KWEnergyStepC3S11Lean245.diskD1 d D →
      ∃ (dD : ℝ) (θ : SpatialPoint → ℝ) (L : ℝ) (g : SpatialPoint → Fin 4 → ℝ) (κ : ℝ),
        KWEnergyStepC3AOTyped253.HTheta D dD θ L ∧ 0 ≤ κ ∧ 2 * Real.sqrt 5 * (24 * κ) ≤ 1 ∧
          KWEnergyStepC3WDNorm265.ZeroN d D dD θ (KWMTheta307.Mth d θ g) ∧ HConn d D dD g κ ∧ HHiggs d D dD θ κ) :
    KWMTheta307.AOSplitTheta d := by
  intro D hD
  obtain ⟨dD, θ, L, g, κ, hθ, hκ, hc, hZ, hC, hH⟩ := h D hD
  exact ⟨dD, θ, L, g, κ, hθ, hκ, hc, hZ, HEnt_of_bounds d D dD θ g κ hC hH⟩

/-- **Consumer**: `AOTyped d` (245 binder) through 307 `AOTyped_of_theta` (MTheta307.lean:188). -/
theorem AOTyped_of_bounds (d : KWTargetApproximation.Data)
    (h : ∀ D : Set (ℝ × ℝ), KWEnergyStepC3S11Lean245.diskD1 d D →
      ∃ (dD : ℝ) (θ : SpatialPoint → ℝ) (L : ℝ) (g : SpatialPoint → Fin 4 → ℝ) (κ : ℝ),
        KWEnergyStepC3AOTyped253.HTheta D dD θ L ∧ 0 ≤ κ ∧ 2 * Real.sqrt 5 * (24 * κ) ≤ 1 ∧
          KWEnergyStepC3WDNorm265.ZeroN d D dD θ (KWMTheta307.Mth d θ g) ∧ HConn d D dD g κ ∧ HHiggs d D dD θ κ) :
    KWEnergyStepC3S11Lean245.AOTyped d :=
  KWMTheta307.AOTyped_of_theta d (AOSplitTheta_of_bounds d h)

end KWHEnt335
