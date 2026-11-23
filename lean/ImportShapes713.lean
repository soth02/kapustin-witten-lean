import Typed161
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! Literal Prop interfaces only. No analytic theorem or new axiom is asserted.
The contracts below are the step-3 certification list, not hypotheses added to T. -/
set_option autoImplicit false
noncomputable section
namespace KWSequential713
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open KWE3JetCarrier121 KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

abbrev FieldValue := EuclideanSpace ℝ Slot
abbrev PairValue := EuclideanSpace ℝ (Fin 2)
abbrev CurrentValue := EuclideanSpace ℝ (Fin 3)

noncomputable def value (v : SliceCorrection) (z : SpatialPoint) : FieldValue :=
  (WithLp.equiv 2 _).symm (fun i => sliceCoefficient v z i)

noncomputable def decode (v : SpatialPoint → FieldValue) : SliceCorrection :=
  (fun z i k => v z (0, (i, k)), fun z i k => v z (1, (i, k)))

noncomputable def radius (z : SpatialPoint) : ℝ := Real.sqrt (∑ j : Fin 3, (z j)^2)
noncomputable def heightDivide {n : ℕ} (k : ℕ) (f : SpatialPoint → EuclideanSpace ℝ (Fin n))
    (z : SpatialPoint) : EuclideanSpace ℝ (Fin n) := (z 2 ^ k)⁻¹ • f z
noncomputable def l2sq {n : ℕ} (f : SpatialPoint → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ z, ‖f z‖^2 ∂spatialMeasure
noncomputable def liftHeight (z : SpatialPoint) (s : ℝ) : SpatialPoint := ![z 0, z 1, s]
noncomputable def primitive {n : ℕ} (E : SpatialPoint → EuclideanSpace ℝ (Fin n))
    (z : SpatialPoint) : EuclideanSpace ℝ (Fin n) :=
  ∫ s in (0 : ℝ)..z 2, E (liftHeight z s)

noncomputable def SmoothRepresentative : Prop :=
  ∀ (d : Data), ValidData d → KWMinimumTarget.ScalarData d →
  ∀ (C : ℝ) (hB : BoundOn (Hpt d) C) (X : E3),
    KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
    ∃ v : SliceCorrection,
      ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH ∧
      value v =ᵐ[spatialMeasure] realize X ∧
      (fun z => sliceEnergyJet v z) =ᵐ[spatialMeasure]
        (fun z => (X : SliceJetL2) z) ∧
      Integrable (fun z => KWA3SliceEnergy.spatialDensity v z) spatialMeasure ∧
      (∫ z, KWA3SliceEnergy.spatialDensity v z ∂spatialMeasure) = ‖X‖^2 ∧
      ∀ z ∈ spatialH, Hpt d v z = 0

noncomputable def KernelL2 : Prop :=
  ∀ (d : Data), ValidData d → KWMinimumTarget.ScalarData d →
  ∀ (C : ℝ) (hB : BoundOn (Hpt d) C) (X : E3),
    KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
      MemLp (realize X) 2 spatialMeasure

noncomputable def HardyPrimitive : Prop :=
  ∀ (n : ℕ) (E : SpatialPoint → EuclideanSpace ℝ (Fin n)),
    (MemLp (heightDivide 1 E) 2 spatialMeasure →
      MemLp (heightDivide 2 (primitive E)) 2 spatialMeasure ∧
      l2sq (heightDivide 2 (primitive E)) ≤ (4 / 9 : ℝ) * l2sq (heightDivide 1 E)) ∧
    (MemLp E 2 spatialMeasure →
      MemLp (heightDivide 1 (primitive E)) 2 spatialMeasure ∧
      l2sq (heightDivide 1 (primitive E)) ≤ 4 * l2sq E)

noncomputable def bottomStrip (ε L : ℝ) : Set SpatialPoint :=
  {z | ε ≤ z 2 ∧ z 2 ≤ 2*ε ∧ radius z ≤ 2*L}
noncomputable def outerShell (L : ℝ) : Set SpatialPoint := {z | L ≤ radius z ∧ radius z ≤ 2*L}
noncomputable def strandShell (d : Data) (j : Fin 2) (δ : ℝ) : Set SpatialPoint :=
  {z | let r := Real.sqrt ((z 0-center d j)^2+(z 1)^2+(z 2)^2)
       δ ≤ r ∧ r ≤ 2*δ}
noncomputable def BottomFlux (J : SpatialPoint → CurrentValue) : Prop :=
  ∀ L : ℝ, 0 < L → Tendsto
    (fun ε : ℝ => ε⁻¹ * ∫ z in bottomStrip ε L, |J z 2| ∂spatialMeasure)
    (nhdsWithin 0 (Ioi 0)) (nhds 0)
noncomputable def OuterFlux (J : SpatialPoint → CurrentValue) : Prop :=
  Tendsto (fun L : ℝ => L⁻¹ * ∫ z in outerShell L, ‖J z‖ ∂spatialMeasure)
    atTop (nhds 0)
noncomputable def StrandFlux (d : Data) (J : SpatialPoint → CurrentValue) : Prop :=
  ∀ j : Fin 2, Tendsto
    (fun δ : ℝ => δ⁻¹ * ∫ z in strandShell d j δ, ‖J z‖ ∂spatialMeasure)
    (nhdsWithin 0 (Ioi 0)) (nhds 0)

noncomputable def divergence (J : SpatialPoint → CurrentValue) (z : SpatialPoint) : ℝ :=
  ∑ j : Fin 3, spatialCoordDeriv (fun q => J q j) z j

noncomputable def DivergenceCutoff : Prop :=
  ∀ (J : SpatialPoint → CurrentValue) (W : SpatialPoint → ℝ),
    ContDiffOn ℝ (∞ : WithTop ℕ∞) J spatialH →
    Integrable W spatialMeasure →
    (∀ z ∈ spatialH, divergence J z = W z) →
    BottomFlux J → OuterFlux J →
    (∀ L : ℝ, 0 < L → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ,
      0 < ε → ε < ε₀ → IntegrableOn (fun z => |J z 2|) (bottomStrip ε L) spatialMeasure) →
    (∃ L₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → IntegrableOn (fun z => ‖J z‖) (outerShell L) spatialMeasure) →
    (∫ z, W z ∂spatialMeasure) = 0

noncomputable def BottomTrace : Prop :=
  ∀ v : SliceCorrection,
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH →
    Integrable (fun z => KWA3SliceEnergy.spatialDensity v z) spatialMeasure →
    ∀ K : Set (Fin 2 → ℝ), IsCompact K → Tendsto
      (fun y : ℝ => ∫ q in K, ‖value v ![q 0, q 1, y]‖^2)
      (nhdsWithin 0 (Ioi 0)) (nhds 0)

/-! Zero auxiliary field is a genuine member of the Hardy domains. This is
only a consistency check, not existence of guarded original KW data. -/
theorem zero_memLp_pair : MemLp (fun _ : SpatialPoint => (0 : PairValue)) 2 spatialMeasure :=
  by simp

end KWSequential713
