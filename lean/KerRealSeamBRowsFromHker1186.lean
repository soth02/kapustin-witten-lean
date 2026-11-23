import KerRealEvenSixRawRows1174

/-!
# J10 seam (b) unit U1a (1186): rows 15/18 on `spatialH` from `Hpt`-nullness

Contract unit `KerRealSeamBPort1183.U1a_stmt` (accepted scoping contract kerreal-seambport-1183-412d12,
src `KerRealSeamBPortContract1183.lean:103-106`), re-homed as a producer theorem.

* `Rows1518` is restated verbatim from the contract (src :66-70; canonical text PRINTS.txt:105-114): the `r15`, `r18`
  lets (entries 9 and 10) of the accepted `KerRealEvenSixRawRows1174.residualsEven6`. This module does NOT import the
  1183 contract (it holds sorry theorems and is not a supplier); the match is made in the check unit only.
* Route: the accepted unconditional `KerRealEvenSixRawRows1174.hpt_eq_zero_iff_residualsEven6` at `z`, then entries
  9 and 10. No analytic content; no hypothesis beyond `hker`.
-/

set_option autoImplicit false

namespace KerRealSeamBRowsFromHker1186

/-- Rows 15 and 18 at `z` (verbatim the 1183 contract's `Rows1518`): `−B_y + Cc_w − D_x = 0` and
`A_y − Cc_x − D_w = 0` with `A, B, Cc, D = co 2 0..3 f`, derivative index `0, 1, 2 = x, w, y`. -/
def Rows1518 (f : KWJoinObjects796.Field) (z : KWA3StaticSlices.SpatialPoint) : Prop :=
  (-KWA3StaticSlices.spatialCoordDeriv (KWJoinObjects796.co 2 1 f) z 2 + KWA3StaticSlices.spatialCoordDeriv (KWJoinObjects796.co 2 2 f) z 1
     - KWA3StaticSlices.spatialCoordDeriv (KWJoinObjects796.co 2 3 f) z 0 = 0) ∧
  (KWA3StaticSlices.spatialCoordDeriv (KWJoinObjects796.co 2 0 f) z 2 - KWA3StaticSlices.spatialCoordDeriv (KWJoinObjects796.co 2 2 f) z 0
     - KWA3StaticSlices.spatialCoordDeriv (KWJoinObjects796.co 2 3 f) z 1 = 0)

/-- U1a: if the literal sector-2 operator `Hpt d (decode (proj 2 f))` vanishes at every point of the open half-space
`spatialH`, then rows 15 and 18 hold at every point of `spatialH`. -/
theorem seamB_rows1518_of_hker1186 (d : KWTargetApproximation.Data) (f : KWJoinObjects796.Field)
    (hker : ∀ z ∈ KWA3SliceCore.spatialH, KWE3HExt146.Hpt d (KWSequential713.decode (KWJoinObjects796.proj 2 f)) z = 0) :
    ∀ z ∈ KWA3SliceCore.spatialH, Rows1518 f z := by
  intro z hz
  have h := (KerRealEvenSixRawRows1174.hpt_eq_zero_iff_residualsEven6 d f z).mp (hker z hz)
  refine ⟨?_, ?_⟩
  · simpa [KerRealEvenSixRawRows1174.residualsEven6] using h 9
  · simpa [KerRealEvenSixRawRows1174.residualsEven6] using h 10

end KerRealSeamBRowsFromHker1186
