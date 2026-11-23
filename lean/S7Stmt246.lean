import S5Lean240
import RevEuclid147

/-!
# Job energy-stepc3-s7-lean-246 (ENERGY-STEPC3-S7-Lean): statement of StepC3 leaf S7* (080 G, D1-corrected)

232 PROOF.md:24 (S7): `∀ d, ValidData d → ScalarData d → ∃ χ_∞, χ_1..χ_N smooth real on SpatialPoint,
Σχ_j² = 1 on cl X, supports in the regional sets, supp ∇χ_j ⊆ KsetE R`, plus the D1 clause
`tsupport χ_j ⊆ {r ≤ 7R/4}` for every finite `j` (review 239 D1; 080 G5(c)).

Conventions: `SpatialPoint = Fin 3 → ℝ` with height `z 2` (`KWA3SliceCore.spatialH = {0 < z 2}`), so
`cl X = {0 ≤ z 2}`; `r = √(z0²+z1²+z2²)` exactly as in `KWE3RestrictK147Rev.KsetE`; smoothness is the 240 s5
convention `ContDiff ℝ ∞`; `∇` is the 240 `spatialGrad` (zero time row).

The 080 regional sets (knot balls `B̂_p`, collars `Q̂_i`, interior set `Ω`) use the A_K radii `d_p` and the A_O
heights `d_{D_i}`, which have no Lean object at the pin (232 S2/S3 GAP).  They enter here as an abstract finite
family `U : Fin N → Set SpatialPoint` of open sets with the named cover hypothesis `CoverHyp R U`
(080 G3/G4 imply it, since `{0 ≤ y, r ≤ 7R/4} ⊆ 𝒦 = {r ≤ 2R+1/2, y ≥ −h/2}`).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S7Lean246

open scoped ContDiff

/-- Euclidean radius on `SpatialPoint`, literally the one inside `KWE3RestrictK147Rev.KsetE`. -/
noncomputable def rad (z : KWA3StaticSlices.SpatialPoint) : ℝ := Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)

/-- `cl X` in slice coordinates: `{0 ≤ z 2}` (closure of `KWA3SliceCore.spatialH`). -/
noncomputable def clX : Set KWA3StaticSlices.SpatialPoint := {z | 0 ≤ z 2}

/-- Named hypothesis [H-G-cover] (080 G3/G4): the regional sets are open and cover `cl X ∩ {r ≤ 7R/4}`. -/
noncomputable def CoverHyp (R : ℝ) {N : ℕ} (U : Fin N → Set KWA3StaticSlices.SpatialPoint) : Prop :=
  (∀ j, IsOpen (U j)) ∧ ∀ z ∈ clX, rad z ≤ 7 * R / 4 → ∃ j, z ∈ U j

/-- The S7* conclusion (080 G5 (a),(c), 232 S7 row, D1 clause) for the regional family `U`. -/
noncomputable def S7Concl (R : ℝ) {N : ℕ} (U : Fin N → Set KWA3StaticSlices.SpatialPoint) : Prop :=
  ∃ (χinf : KWA3StaticSlices.SpatialPoint → ℝ) (χ : Fin N → KWA3StaticSlices.SpatialPoint → ℝ),
    ContDiff ℝ ∞ χinf ∧ (∀ j, ContDiff ℝ ∞ (χ j)) ∧
    (∀ z ∈ clX, χinf z ^ 2 + ∑ j, χ j z ^ 2 = 1) ∧
    tsupport χinf ⊆ {z | R < rad z} ∧
    (∀ z, 7 * R / 4 ≤ rad z → χinf z = 1) ∧
    (∀ j, tsupport (χ j) ⊆ U j) ∧
    (∀ j, tsupport (χ j) ⊆ {z | rad z ≤ 7 * R / 4}) ∧
    tsupport (KWEnergyStepC3S5Lean240.spatialGrad χinf) ⊆ KWE3RestrictK147Rev.KsetE R ∧
    (∀ j, tsupport (KWEnergyStepC3S5Lean240.spatialGrad (χ j)) ⊆ KWE3RestrictK147Rev.KsetE R)

/-- The same conclusion with the D1 support clause dropped (the uncorrected 232 S7 row), for control C2. -/
noncomputable def S7ConclNoD1 (R : ℝ) {N : ℕ} (U : Fin N → Set KWA3StaticSlices.SpatialPoint) : Prop :=
  ∃ (χinf : KWA3StaticSlices.SpatialPoint → ℝ) (χ : Fin N → KWA3StaticSlices.SpatialPoint → ℝ),
    ContDiff ℝ ∞ χinf ∧ (∀ j, ContDiff ℝ ∞ (χ j)) ∧
    (∀ z ∈ clX, χinf z ^ 2 + ∑ j, χ j z ^ 2 = 1) ∧
    tsupport χinf ⊆ {z | R < rad z} ∧
    (∀ z, 7 * R / 4 ≤ rad z → χinf z = 1) ∧
    (∀ j, tsupport (χ j) ⊆ U j) ∧
    tsupport (KWEnergyStepC3S5Lean240.spatialGrad χinf) ⊆ KWE3RestrictK147Rev.KsetE R ∧
    (∀ j, tsupport (KWEnergyStepC3S5Lean240.spatialGrad (χ j)) ⊆ KWE3RestrictK147Rev.KsetE R)

/-- **S7\* (guarded, D1-corrected)**, reduced to the named cover hypothesis on the abstract regional family. -/
noncomputable def S7 : Prop :=
  ∀ d : KWTargetApproximation.Data, KWTargetApproximation.ValidData d → KWMinimumTarget.ScalarData d →
    ∀ R : ℝ, 0 < R → ∀ (N : ℕ) (U : Fin N → Set KWA3StaticSlices.SpatialPoint), CoverHyp R U → S7Concl R U

end KWEnergyStepC3S7Lean246

#check @KWEnergyStepC3S7Lean246.S7
#check @KWEnergyStepC3S7Lean246.S7Concl
#check @KWEnergyStepC3S7Lean246.CoverHyp
