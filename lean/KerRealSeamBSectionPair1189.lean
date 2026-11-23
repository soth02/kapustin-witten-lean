import KerRealCylinderObjects796

/-!
# J10 seam (b) unit U0 (1189): the literal section is `pair (primR f y q) (primI f y q)`

Lean, new module. Imports only `KerRealCylinderObjects796` (defines `KWJoinObjects796.phi`, `pair`, `co`, `Field` and
pulls in `KWSequential713.primitive`, `liftHeight` and `KWA3StaticSlices.SpatialPoint`); it does NOT import the 1183
contract `KerRealSeamBPortContract1183` (11 sorry theorems, not a supplier). `primR`, `primI` and `Fibre1172ii` are
verbatim restatements of the premise-free contract definitions (src/KerRealSeamBPortContract1183.lean:32-38, 85-90).

Route (accepted Written 1174 PROOF (0.2): "the continuous linear map pair commutes with the integral"):
`phi f ![q 0, q 1, y]` unfolds definitionally to `∫ s in 0..y, pair (co 2 3 f ![q 0, q 1, s]) (co 2 2 f ![q 0, q 1, s])`;
each coordinate `PiLp.proj` commutes with the interval integral (`ContinuousLinearMap.intervalIntegral_comp_comm`),
which uses the integrability `hF q y hy`.
-/

set_option autoImplicit false

namespace KerRealSeamBSectionPair1189

/-- 1174 PROOF (0.2): `R(q,y) = ∫_0^y D(q,s) ds`, `D = co 2 3 f` (verbatim contract `primR`). -/
noncomputable def primR (f : KWJoinObjects796.Field) (y : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, KWJoinObjects796.co 2 3 f (![q 0, q 1, s] : KWA3StaticSlices.SpatialPoint)

/-- 1174 PROOF (0.2): `I(q,y) = ∫_0^y Cc(q,s) ds`, `Cc = co 2 2 f` (verbatim contract `primI`). -/
noncomputable def primI (f : KWJoinObjects796.Field) (y : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, KWJoinObjects796.co 2 2 f (![q 0, q 1, s] : KWA3StaticSlices.SpatialPoint)

/-- The integrability clause of accepted Written 1172 (ii), verbatim (contract `Fibre1172ii`). -/
def Fibre1172ii (f : KWJoinObjects796.Field) : Prop :=
  ∀ q : Fin 2 → ℝ, ∀ y : ℝ, 0 < y →
    IntervalIntegrable
      (fun s => KWJoinObjects796.pair (KWJoinObjects796.co 2 3 f (![q 0, q 1, s] : KWA3StaticSlices.SpatialPoint))
        (KWJoinObjects796.co 2 2 f (![q 0, q 1, s] : KWA3StaticSlices.SpatialPoint)))
      MeasureTheory.volume 0 y

/-- First discriminator (b): the literal section at height `y` is the interval integral of the slice pair
(definitional unfolding of `phi`, `primitive`, `liftHeight` at the point `![q 0, q 1, y]`). -/
theorem phi_slice_eq1189 (f : KWJoinObjects796.Field) (q : Fin 2 → ℝ) (y : ℝ) :
    KWJoinObjects796.phi f (![q 0, q 1, y] : KWA3StaticSlices.SpatialPoint) =
      ∫ s in (0 : ℝ)..y,
        KWJoinObjects796.pair (KWJoinObjects796.co 2 3 f (![q 0, q 1, s] : KWA3StaticSlices.SpatialPoint))
          (KWJoinObjects796.co 2 2 f (![q 0, q 1, s] : KWA3StaticSlices.SpatialPoint)) :=
  rfl

/-- A coordinate of an interval integral in `EuclideanSpace ℝ (Fin 2)` is the interval integral of the coordinate
(the coordinate projection is a continuous linear map). -/
theorem coord_intervalIntegral1189 {F : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hF : IntervalIntegrable F MeasureTheory.volume a b) (i : Fin 2) :
    (∫ s in a..b, F s) i = ∫ s in a..b, F s i := by
  have h := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).intervalIntegral_comp_comm hF
  simp only [PiLp.proj_apply] at h
  exact h.symm

/-- U0 (contract `KerRealSeamBPort1183.U0_stmt`): the literal section is `pair (primR f y q) (primI f y q)`. -/
theorem seamB_sectionPair1189 (f : KWJoinObjects796.Field) (hF : Fibre1172ii f) (q : Fin 2 → ℝ) (y : ℝ) (hy : 0 < y) :
    KWJoinObjects796.phi f (![q 0, q 1, y] : KWA3StaticSlices.SpatialPoint) =
      KWJoinObjects796.pair (primR f y q) (primI f y q) := by
  rw [phi_slice_eq1189]
  have h := hF q y hy
  ext i
  rw [coord_intervalIntegral1189 h i]
  fin_cases i
  · simp [KWJoinObjects796.pair, primR]
  · simp [KWJoinObjects796.pair, primI]

end KerRealSeamBSectionPair1189
