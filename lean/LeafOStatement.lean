/-
compact-leaf-o-lean-112: frozen card-level statement of leaf O (082) over the pinned corpus objects.
Complex C^24 fields are handled as pairs of real `SliceCorrection` fields: every operator below is real
(integer matrices, real rotation), so each complex statement is the sum of its real and imaginary parts.
-/
import OutputNormalization
import A3SliceEnergy
import A3SliceMeasure

set_option autoImplicit false

noncomputable section
namespace KWLeafO112

open MeasureTheory Set Finset
open KWA3StaticSlices KWA3SliceCore KWStaticKWAlgebra KWAngularOperator KWA3SliceMeasure KWA3SliceEnergy

/-! ## 1. Background-parametric rows and the corpus anchor -/

/-- `D_i a_l = ∂_i a_l + [A_i, a_l]` with the background connection `A` as a parameter. -/
def covAW (A : SpatialPoint → Fin 4 → Fin 3 → ℝ) (v : SliceCorrection) (z : SpatialPoint) (i l : Fin 4) :
    Fin 3 → ℝ := partialA v z l i + bracket (A z i) (aAt v z l)
def covBW (A : SpatialPoint → Fin 4 → Fin 3 → ℝ) (v : SliceCorrection) (z : SpatialPoint) (i l : Fin 4) :
    Fin 3 → ℝ := partialB v z l i + bracket (A z i) (bAt v z l)
def rowCW (A Phi : SpatialPoint → Fin 4 → Fin 3 → ℝ) (v : SliceCorrection) (z : SpatialPoint) (i j : Fin 4) :
    Fin 3 → ℝ :=
  covAW A v z i j - covAW A v z j i - bracket (bAt v z i) (Phi z j) - bracket (Phi z i) (bAt v z j)
def rowBW (A Phi : SpatialPoint → Fin 4 → Fin 3 → ℝ) (v : SliceCorrection) (z : SpatialPoint) (i j : Fin 4) :
    Fin 3 → ℝ :=
  covBW A v z i j - covBW A v z j i + bracket (aAt v z i) (Phi z j) - bracket (aAt v z j) (Phi z i)
def rowGW (A Phi : SpatialPoint → Fin 4 → Fin 3 → ℝ) (v : SliceCorrection) (z : SpatialPoint) : Fin 3 → ℝ :=
  fun k => -∑ i : Fin 4, (covBW A v z i i k + bracket (aAt v z i) (Phi z i) k)
def rowSW (A Phi : SpatialPoint → Fin 4 → Fin 3 → ℝ) (v : SliceCorrection) (z : SpatialPoint) : Fin 3 → ℝ :=
  fun k => ∑ i : Fin 4, (covAW A v z i i k + bracket (Phi z i) (bAt v z i) k)

/-- The eight rows of `origRows` with background `(A, Phi)` as parameters. -/
def rowsWith (A Phi : SpatialPoint → Fin 4 → Fin 3 → ℝ) (v : SliceCorrection) (z : SpatialPoint) :
    Fin 8 → Fin 3 → ℝ :=
  ![rowCW A Phi v z 0 1 + rowBW A Phi v z 2 3, rowCW A Phi v z 0 2 - rowBW A Phi v z 1 3,
    rowCW A Phi v z 0 3 + rowBW A Phi v z 1 2, rowCW A Phi v z 1 2 + rowBW A Phi v z 0 3,
    rowCW A Phi v z 1 3 - rowBW A Phi v z 0 2, rowCW A Phi v z 2 3 + rowBW A Phi v z 0 1,
    rowGW A Phi v z, rowSW A Phi v z]

/-- **Anchor.** At the corpus background the parametric rows are the corpus rows. -/
theorem rowsWith_anchor : rowsWith spatialA spatialPhi = origRows := rfl

/-- Frozen boundary coefficients: `A = 0`, `Φ = (e₁, e₂, e₃, 0)/y` (verify_linear_energy.py `tangent_triple`,
the equator limit of `y·spatialPhi`). -/
def frozenA : SpatialPoint → Fin 4 → Fin 3 → ℝ := fun _ => 0
def frozenPhi : SpatialPoint → Fin 4 → Fin 3 → ℝ :=
  fun z => ![![1 / z 2, 0, 0], ![0, 1 / z 2, 0], ![0, 0, 1 / z 2], ![0, 0, 0]]

/-- `p₀ H_0 v` at `z`: the corpus rows at the frozen boundary coefficients. -/
def H0Rows (v : SliceCorrection) (z : SpatialPoint) : Fin 8 → Fin 3 → ℝ := rowsWith frozenA frozenPhi v z

/-- `|H_0 v|²` (`p₀` is a signed permutation, so this is `|p₀ H_0 v|²`). -/
def H0Density (v : SliceCorrection) (z : SpatialPoint) : ℝ := ∑ r : Fin 8, ∑ k : Fin 3, (H0Rows v z r k) ^ 2

/-- Pointwise `|v|²` on `ℝ^24`. -/
def valueDensity (v : SliceCorrection) (z : SpatialPoint) : ℝ :=
  ∑ i : Fin 4, ∑ k : Fin 3, ((v.1 z i k) ^ 2 + (v.2 z i k) ^ 2)

/-! ## 2. Leaf O statements (card-level, frozen) -/

/-- (O1) `‖f‖²_E3 ≤ 5 ‖H_0 f‖²_2` for every `SliceCore` field (= `C3`). -/
def LeafO1Statement : Prop :=
  ∀ v : SliceCorrection, SliceCore v →
    (∫ z, spatialDensity v z ∂spatialMeasure) ≤ 5 * ∫ z, H0Density v z ∂spatialMeasure

/-- `T_g⁻¹ = I₈ ⊗ R(θ)ᵀ`, `R(θ) = exp(θ ad e₁)` (accepted 081 (c3)): rotation of the Lie index about `e₁`. -/
def rotT (t : ℝ) (u : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 0, Real.cos t * u 1 + Real.sin t * u 2, -Real.sin t * u 1 + Real.cos t * u 2]

def gaugeInv (θ : SpatialPoint → ℝ) (v : SliceCorrection) : SliceCorrection :=
  (fun z i => rotT (θ z) (v.1 z i), fun z i => rotT (θ z) (v.2 z i))

/-- (O2) two-sided gauge transfer in the full E3 norm, `θ` smooth, `|∇θ| ≤ L` on the support (named). -/
def LeafO2Statement : Prop :=
  ∀ (θ : SpatialPoint → ℝ) (L : ℝ), ContDiff ℝ (⊤ : ℕ∞) θ →
    ∀ w : SliceCorrection, SliceCore w →
      (∀ z ∈ tsupport (sliceValue w), ‖fderiv ℝ θ z‖ ≤ L) →
      Real.sqrt (∫ z, spatialDensity w z ∂spatialMeasure)
          ≤ Real.sqrt (∫ z, spatialDensity (gaugeInv θ w) z ∂spatialMeasure)
            + L * Real.sqrt (∫ z, valueDensity w z ∂spatialMeasure) ∧
      Real.sqrt (∫ z, spatialDensity (gaugeInv θ w) z ∂spatialMeasure)
          ≤ Real.sqrt (∫ z, spatialDensity w z ∂spatialMeasure)
            + L * Real.sqrt (∫ z, valueDensity w z ∂spatialMeasure)

end KWLeafO112

set_option pp.all true in
#print KWLeafO112.LeafO1Statement
set_option pp.all true in
#print KWLeafO112.LeafO2Statement
set_option pp.all true in
#check @KWLeafO112.rowsWith_anchor
#print axioms KWLeafO112.rowsWith_anchor
