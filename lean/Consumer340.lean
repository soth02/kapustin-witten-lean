import Higgs340
import Conn340

/-!
# Job 340 consumer row (card (c)): the two atom families feed 322 `HEnt_of_bounds`, then 307 `multBound_of_HEnt`

322 `HEnt_of_bounds` is uncompiled (322 REVIEW R-a), so its exact statement enters as the concrete Prop
`HEntOfBoundsStmt` (quoted from HEnt322.lean:1054-1056); 307 `multBound_of_HEnt` is the reviewed compiled theorem.
-/

set_option autoImplicit false

noncomputable section

namespace KWHEntAtoms340X

open KWA3StaticSlices

/-- The two families use the same slice gradient. -/
theorem gU_eq : KWHEntAtoms340.gU = KWHEntAtoms340C.gUC := rfl

/-- 322 `HEnt_of_bounds` statement (HEnt322.lean:1054-1056), all `κ`. Concrete Prop, not an abstract binder. -/
def HEntOfBoundsStmt (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : SpatialPoint → ℝ)
    (g : SpatialPoint → Fin 4 → ℝ) : Prop :=
  ∀ κ : ℝ, KWHEntAtoms340C.HConn d D dD g κ → KWHEntAtoms340.HHiggs d D dD θ κ →
    KWMTheta307.HEnt d D dD θ g (2 * κ)

/-- **Consumer row**: `MultBound D dD (48 (2ε + (G+L) dD)) (Mth d θ g)` from the atoms and the 322 assembly. -/
theorem multBound_of_atoms (d : KWTargetApproximation.Data) (D : Set (ℝ × ℝ)) (dD : ℝ)
    (θ : SpatialPoint → ℝ) (g : SpatialPoint → Fin 4 → ℝ) (h0 : SpatialPoint → ℝ)
    (lP : SpatialPoint → Fin 3 → ℝ) (ε G L : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hG : 0 ≤ G) (hL : 0 ≤ L)
    (hEOB : HEntOfBoundsStmt d D dD θ g)
    (hC : KWHEntAtoms340C.ConnAtoms d D dD g lP ε G L)
    (hH : KWHEntAtoms340.HiggsAtoms d D dD θ h0 lP ε G) :
    KWEnergyStepC3WDNorm265.MultBound D dD (24 * (2 * (2 * ε + (G + L) * dD))) (KWMTheta307.Mth d θ g) :=
  KWMTheta307.multBound_of_HEnt d D dD θ g _
    (hEOB _ (KWHEntAtoms340C.hConn_of_atoms d D dD g lP ε G L hε0 hG hL hC)
      (KWHEntAtoms340.hHiggs_of_atoms d D dD θ h0 lP ε G L hε0 hε1 hG hL hH))

end KWHEntAtoms340X
