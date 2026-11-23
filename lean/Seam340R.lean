import Consumer340
import HEnt335

/-!
# Review 340 (reviewer objects): the 340 atom reductions joined to the accepted 335 `HEnt_of_bounds`

Reviewer-authored, not part of the submission. Imports the producer oleans (rebuilt here) and the accepted
335 review oleans read-only. No `maxHeartbeats` option.
-/

set_option autoImplicit false

noncomputable section

namespace KWReview340R

open KWA3StaticSlices

/-- The producer's `HConn` copy is definitionally 335's `HConn`. -/
theorem hconn_bridge (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (g : SpatialPoint → Fin 4 → ℝ) (κ : ℝ) :
    KWHEntAtoms340C.HConn d D dD g κ ↔ KWHEnt335.HConn d D dD g κ := Iff.rfl

/-- The producer's `HHiggs` copy is definitionally 335's `HHiggs`. -/
theorem hhiggs_bridge (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : SpatialPoint → ℝ) (κ : ℝ) :
    KWHEntAtoms340.HHiggs d D dD θ κ ↔ KWHEnt335.HHiggs d D dD θ κ := Iff.rfl

/-- The producer placeholder `HEntOfBoundsStmt` (322's uncompiled 2κ statement) holds, from accepted 335. -/
theorem hEOB_of_335 (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ) :
    KWHEntAtoms340X.HEntOfBoundsStmt d D dD θ g := by
  intro κ hC hH z hz p r k
  have h := KWHEnt335.HEnt_of_bounds d D dD θ g κ hC hH z hz p r k
  have h0 : 0 ≤ κ / z 2 := le_trans (abs_nonneg _) h
  have e : 2 * κ / z 2 = 2 * (κ / z 2) := by ring
  rw [e]
  linarith

/-- Consumer row with no placeholder: the two atom Props give `MultBound (24 κ)` for `Mth` through accepted
335 `multBound_of_bounds` (itself through 307 `multBound_of_HEnt`), `κ = 2ε + (G+L)·dD`. -/
theorem multBound_of_atoms_335 (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ) (h0 : SpatialPoint → ℝ)
    (lP : SpatialPoint → Fin 3 → ℝ) (ε G L : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hC : KWHEntAtoms340C.ConnAtoms d D dD g lP ε G L)
    (hH : KWHEntAtoms340.HiggsAtoms d D dD θ h0 lP ε G) :
    KWEnergyStepC3WDNorm265.MultBound D dD (24 * (2 * ε + (G + L) * dD)) (KWMTheta307.Mth d θ g) :=
  KWHEnt335.multBound_of_bounds d D dD θ g _
    (KWHEntAtoms340C.hConn_of_atoms d D dD g lP ε G L hε0 hG hL hC)
    (KWHEntAtoms340.hHiggs_of_atoms d D dD θ h0 lP ε G L hε0 hε1 hG hL hH)

/-- The producer consumer row, with its placeholder discharged. -/
theorem multBound_of_atoms_discharged (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ) (h0 : SpatialPoint → ℝ)
    (lP : SpatialPoint → Fin 3 → ℝ) (ε G L : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hC : KWHEntAtoms340C.ConnAtoms d D dD g lP ε G L)
    (hH : KWHEntAtoms340.HiggsAtoms d D dD θ h0 lP ε G) :
    KWEnergyStepC3WDNorm265.MultBound D dD (24 * (2 * (2 * ε + (G + L) * dD))) (KWMTheta307.Mth d θ g) :=
  KWHEntAtoms340X.multBound_of_atoms d D dD θ g h0 lP ε G L hε0 hε1 hG hL (hEOB_of_335 d D dD θ g) hC hH

end KWReview340R
