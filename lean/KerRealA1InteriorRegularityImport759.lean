import AnalyticShapes713

/-! Closed statement of the proposed interior regularity literature import.
No regularity theorem, axiom, or bridge to A1 is asserted here.
The constant-principal form agrees with the 743 candidate; the literal Hpt
fit, including normalization and the actual E3 weak gradients, is documented
separately in IMPORT-CERT-759.md. Source-pin certification status is separate
from elaboration of this definition. -/
set_option autoImplicit false
noncomputable section
namespace KerRealA1InteriorRegularityImport759
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

/-- Proposed import for `P f = Σ A_j ∂_j f + V f = 0` on the open half-space.
The positive RHS is forced by integration by parts. -/
noncomputable def InteriorRegularity : Prop :=
  ∀ (m : ℕ)
    (A : Fin 3 → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)),
    (∀ ξ : SpatialPoint, ξ ≠ 0 → Function.Bijective
      (fun u : EuclideanSpace ℝ (Fin m) => ∑ j : Fin 3, ξ j • A j u)) →
  ∀ (V : SpatialPoint →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))),
    ContDiffOn ℝ (∞ : WithTop ℕ∞) V spatialH →
  ∀ f : SpatialPoint → EuclideanSpace ℝ (Fin m),
    (∀ K : Set SpatialPoint, IsCompact K → K ⊆ spatialH →
      MemLp f 2 (spatialMeasure.restrict K)) →
    (∀ φ : SpatialPoint → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ spatialH →
      (∀ j : Fin 3, Integrable (fun z => spatialCoordDeriv φ z j • A j (f z))
        spatialMeasure) ∧
      Integrable (fun z => φ z • V z (f z)) spatialMeasure ∧
      (∑ j : Fin 3, ∫ z, spatialCoordDeriv φ z j • A j (f z) ∂spatialMeasure) =
        (∫ z, φ z • V z (f z) ∂spatialMeasure)) →
    ∃ g : SpatialPoint → EuclideanSpace ℝ (Fin m),
      ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH ∧ f =ᵐ[spatialMeasure] g

/-- Consistency of the local-L2 domain, not regularity of arbitrary inputs. -/
theorem zero_localLp (m : ℕ) (K : Set SpatialPoint) :
    MemLp (fun _ : SpatialPoint => (0 : EuclideanSpace ℝ (Fin m))) 2
      (spatialMeasure.restrict K) := by simp

/-- Consistency of the displayed weak identity, including integrability. -/
theorem zero_weak (m : ℕ)
    (A : Fin 3 → EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (V : SpatialPoint → (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (φ : SpatialPoint → ℝ) :
    (∀ j : Fin 3, Integrable (fun z => spatialCoordDeriv φ z j •
      A j (0 : EuclideanSpace ℝ (Fin m))) spatialMeasure) ∧
    Integrable (fun z => φ z • V z (0 : EuclideanSpace ℝ (Fin m))) spatialMeasure ∧
    (∑ j : Fin 3, ∫ z, spatialCoordDeriv φ z j •
      A j (0 : EuclideanSpace ℝ (Fin m)) ∂spatialMeasure) =
      (∫ z, φ z • V z (0 : EuclideanSpace ℝ (Fin m)) ∂spatialMeasure) := by simp

/-- Named zero conclusion witness; no universal regularity proof. -/
theorem zero_conclusion (m : ℕ) :
    ∃ g : SpatialPoint → EuclideanSpace ℝ (Fin m),
      ContDiffOn ℝ (∞ : WithTop ℕ∞) g spatialH ∧
      (fun _ : SpatialPoint => (0 : EuclideanSpace ℝ (Fin m))) =ᵐ[spatialMeasure] g :=
  ⟨0, contDiffOn_const, Filter.Eventually.of_forall (fun _ => rfl)⟩

end KerRealA1InteriorRegularityImport759
