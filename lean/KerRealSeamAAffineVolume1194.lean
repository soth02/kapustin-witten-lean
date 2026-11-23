import KerRealAffineVolume995
import KerRealLocalSystem974

/-!
# J10 seam (a) unit SA3 (1194): affine volume transport onto the Whitney ball

Delivers `seamA_SA3_affineVolume1194`, whose type is the accepted 1186 contract unit
`KerRealSeamAPort1186.SA3_stmt` (src/KerRealSeamAPortContract1186.lean:106-112), copied verbatim.

Route (premise projection): `KerRealLocalSystem974.ball908` and `KerRealAffineVolume995.ball908` have the
same body `{z | 0 < R ∧ ∑ j : Fin 3, (z j - c j)^2 < R^2}`, and their carriers
`KerRealLocalSystem974.SpatialPoint = KerRealE1SymbolBridge924.Z` and `KWA3StaticSlices.SpatialPoint` are both
reducible abbreviations of `Fin 3 → ℝ` with the product volume `MeasureTheory.MeasureSpace.pi`.
The identification is by `rfl`; both conjuncts are then the accepted
`KerRealAffineVolume995.affine_integrableOn994` and `KerRealAffineVolume995.affine_setIntegral994`.
No new definition; no new analytic premise.
-/

set_option autoImplicit false

namespace KerRealSeamAAffineVolume1194

open MeasureTheory Set KWA3StaticSlices

/-- Carrier identification: the 974 point type and the 995 point type are the same type. -/
theorem spatialPoint_eq_static1194 :
    KerRealLocalSystem974.SpatialPoint = KWA3StaticSlices.SpatialPoint := rfl

/-- Volume identification: the volume measures on the two carriers coincide. -/
theorem volume_eq_static1194 :
    (volume : Measure KerRealLocalSystem974.SpatialPoint) =
      (volume : Measure KWA3StaticSlices.SpatialPoint) := rfl

/-- Identification anchor: the 974 ball and the 995 ball are the same set, for every centre and radius. -/
theorem ball908_eq_affineVolume995 (c : KerRealLocalSystem974.SpatialPoint) (R : ℝ) :
    KerRealLocalSystem974.ball908 c R = KerRealAffineVolume995.ball908 c R := rfl

/-- SA3: affine `IntegrableOn` equivalence and set-integral transport onto the Whitney ball of radius `c 2 / 4`.
The type is the 1186 contract unit `SA3_stmt` verbatim. -/
theorem seamA_SA3_affineVolume1194 :
  ∀ c : SpatialPoint, 0 < c 2 → ∀ g : SpatialPoint → ℝ,
    (IntegrableOn (fun q : KerRealE1SymbolBridge924.Z => g (c + (c 2 / 4) • q))
        (KerRealLocalSystem974.ball908 0 1) volume ↔
      IntegrableOn g (KerRealLocalSystem974.ball908 c (c 2 / 4)) volume) ∧
    (∫ q in KerRealLocalSystem974.ball908 0 1, g (c + (c 2 / 4) • q)) =
      ((c 2 / 4) ^ 3)⁻¹ * ∫ z in KerRealLocalSystem974.ball908 c (c 2 / 4), g z := by
  intro c hc g
  rw [ball908_eq_affineVolume995, ball908_eq_affineVolume995]
  exact ⟨KerRealAffineVolume995.affine_integrableOn994 c hc g,
    KerRealAffineVolume995.affine_setIntegral994 c hc g⟩

end KerRealSeamAAffineVolume1194
