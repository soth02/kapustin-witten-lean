import ImportShapes713

/-! Additional closed step-3 interfaces. Definitions of Props, not analytic proofs. -/
set_option autoImplicit false
noncomputable section
namespace KWSequential713
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets
open KWE3JetCarrier121 KWE3HExt146 KWRegularityImports KWTargetApproximation
open MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology

noncomputable def WeakJet : Prop :=
  ∀ (X : E3) (i : Slot) (j : Fin 3) (φ : SpatialPoint → ℝ),
    ContDiff ℝ (∞ : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ spatialH →
    (∫ z, realize X z i * spatialCoordDeriv φ z j ∂spatialMeasure) =
      -(∫ z, (X : SliceJetL2) z (j.succ, i) * φ z ∂spatialMeasure)

noncomputable def Projection : Prop :=
  ∀ P : FieldValue →L[ℝ] FieldValue,
    ∃ hcore : ∀ (v : SliceCorrection), SliceCore v →
        SliceCore (decode (fun z => P (value v z))),
    ∃ PE : E3 →L[ℝ] E3,
      (∀ X : E3, realize (PE X) =ᵐ[spatialMeasure] fun z => P (realize X z)) ∧
      (∀ (v : SliceCorrection) (hv : SliceCore v),
        PE (coreElement v hv) = coreElement
          (decode (fun z => P (value v z))) (hcore v hv))

noncomputable def strandRadius (a : ℝ) (z : SpatialPoint) : ℝ :=
  Real.sqrt ((z 0-a)^2+(z 1)^2+(z 2)^2)
noncomputable def WeightBound (a M : ℝ) (weight : SpatialPoint → ℝ) : Prop :=
  0 ≤ M ∧ AEStronglyMeasurable weight spatialMeasure ∧ ∀ z ∈ spatialH,
    Real.exp (-M)*z 2*strandRadius a z*strandRadius (-a) z ≤ weight z ∧
    weight z ≤ Real.exp M*z 2*strandRadius a z*strandRadius (-a) z
noncomputable def weightedLo (weight : SpatialPoint → ℝ) (E : SpatialPoint → PairValue)
    (z : SpatialPoint) : PairValue :=
  (weight z)⁻¹ • (∫ s in (0 : ℝ)..z 2, weight (liftHeight z s) • E (liftHeight z s))
noncomputable def weightedHi (weight : SpatialPoint → ℝ) (E : SpatialPoint → PairValue)
    (z : SpatialPoint) : PairValue :=
  weight z • (∫ s in Ici (z 2), (weight (liftHeight z s))⁻¹ • E (liftHeight z s))

noncomputable def WeightedHardy : Prop :=
  ∀ (a M : ℝ) (weight : SpatialPoint → ℝ), WeightBound a M weight →
  ∀ E : SpatialPoint → PairValue, MemLp E 2 spatialMeasure →
    MemLp (heightDivide 1 (weightedLo weight E)) 2 spatialMeasure ∧
    l2sq (heightDivide 1 (weightedLo weight E)) ≤ (4/9 : ℝ)*Real.exp (4*M)*l2sq E ∧
    MemLp (heightDivide 1 (weightedHi weight E)) 2 spatialMeasure ∧
    l2sq (heightDivide 1 (weightedHi weight E)) ≤ 4*Real.exp (4*M)*l2sq E

noncomputable def polyP (d : Data) (z : SpatialPoint) : ℝ := (z 0)^2-(z 1)^2-d.a^2
noncomputable def polyQ (z : SpatialPoint) : ℝ := 2*z 0*z 1
noncomputable def conjugateProduct (d : Data) (m : PairValue) (z : SpatialPoint) : PairValue :=
  (WithLp.equiv 2 _).symm ![polyP d z*m 0+polyQ z*m 1, polyP d z*m 1-polyQ z*m 0]
noncomputable def pairDerivative (f : SpatialPoint → PairValue) (j : Fin 3)
    (z : SpatialPoint) : PairValue :=
  (WithLp.equiv 2 _).symm (fun k => spatialCoordDeriv (fun q => f q k) z j)
noncomputable def PairSmooth (f : SpatialPoint → PairValue) : Prop :=
  ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH
noncomputable def muQuotient (d : Data) (b : SpatialPoint → PairValue)
    (z : SpatialPoint) : PairValue :=
  (WithLp.equiv 2 _).symm
    ![(polyP d z*b z 0-polyQ z*b z 1)/(Real.sqrt 2*((polyP d z)^2+(polyQ z)^2)),
      (polyP d z*b z 1+polyQ z*b z 0)/(Real.sqrt 2*((polyP d z)^2+(polyQ z)^2))]

noncomputable def UpperAnchor : Prop :=
  ∀ (d : Data) (M : ℝ) (weight : SpatialPoint → ℝ), WeightBound d.a M weight →
  ∀ b m K : SpatialPoint → PairValue,
    PairSmooth m → MemLp b 2 spatialMeasure → MemLp K 2 spatialMeasure →
    (∀ z ∈ spatialH, b z = Real.sqrt 2 • conjugateProduct d (m z) z) →
    (∀ z ∈ spatialH, pairDerivative m 2 z = (weight z)⁻¹ • K z) →
    m =ᵐ[spatialMeasure] (fun z =>
      -(∫ s in Ici (z 2), (weight (liftHeight z s))⁻¹ • K (liftHeight z s)))

noncomputable def MuRelations (weight : SpatialPoint → ℝ)
    (c K m : SpatialPoint → PairValue) (z : SpatialPoint) : Prop :=
  pairDerivative m 2 z = (weight z)⁻¹ • K z ∧
  pairDerivative m 1 z 0-pairDerivative m 0 z 1 = (weight z)⁻¹*c z 0 ∧
  pairDerivative m 0 z 0+pairDerivative m 1 z 1 = (weight z)⁻¹*c z 1

noncomputable def Removable : Prop :=
  ∀ (d : Data), 0 < d.a → ∀ (weight : SpatialPoint → ℝ) (b c K : SpatialPoint → PairValue),
    ContDiffOn ℝ (∞ : WithTop ℕ∞) weight spatialH →
    (∀ z ∈ spatialH, 0 < weight z) → PairSmooth b → PairSmooth c → PairSmooth K →
    (∀ y : ℝ, 0 < y → b ![d.a,0,y] = 0 ∧ b ![-d.a,0,y] = 0) →
    (∀ z ∈ spatialH, (polyP d z)^2+(polyQ z)^2 ≠ 0 →
      MuRelations weight c K (muQuotient d b) z) →
    ∃ m : SpatialPoint → PairValue, PairSmooth m ∧
      (∀ z ∈ spatialH, (polyP d z)^2+(polyQ z)^2 ≠ 0 → m z = muQuotient d b z) ∧
      ∀ z ∈ spatialH, MuRelations weight c K m z

noncomputable def verticalCurrent (F : SpatialPoint → ℝ) (z : SpatialPoint) : CurrentValue :=
  (WithLp.equiv 2 _).symm ![0,0,F z]
noncomputable def FiniteOddBottom : Prop :=
  ∀ (d : Data), 0 < d.a → ∀ (M : ℝ) (weight : SpatialPoint → ℝ), WeightBound d.a M weight →
  ∀ b m K : SpatialPoint → PairValue,
    PairSmooth m → MemLp (heightDivide 1 b) 2 spatialMeasure →
    MemLp (heightDivide 1 K) 2 spatialMeasure →
    (∀ z ∈ spatialH, b z = Real.sqrt 2 • conjugateProduct d (m z) z) →
    (∀ z ∈ spatialH, pairDerivative m 2 z = (weight z)⁻¹ • K z) →
    BottomFlux (verticalCurrent (fun z => weight z * @inner ℝ PairValue _ (m z) (K z)))

noncomputable def FiniteLowerBottom : Prop :=
  ∀ (a M : ℝ) (weight : SpatialPoint → ℝ), WeightBound a M weight →
  ∀ E : SpatialPoint → PairValue, MemLp (heightDivide 1 E) 2 spatialMeasure →
    BottomFlux (verticalCurrent (fun z => @inner ℝ PairValue _ (weightedLo weight E z) (E z)))

noncomputable def PrimitiveFlux : Prop :=
  ∀ (d : Data) (n : ℕ) (E V : SpatialPoint → EuclideanSpace ℝ (Fin n))
      (J : SpatialPoint → CurrentValue),
    MemLp (heightDivide 1 E) 2 spatialMeasure →
    MemLp (heightDivide 1 V) 2 spatialMeasure → AEStronglyMeasurable J spatialMeasure →
    (∀ᵐ z ∂spatialMeasure, ‖J z‖ ≤ ‖primitive E z‖*‖V z‖) →
      BottomFlux J ∧ StrandFlux d J

noncomputable def PotentialShell : Prop :=
  ∀ (n : ℕ) (B V : SpatialPoint → EuclideanSpace ℝ (Fin n))
      (J : SpatialPoint → CurrentValue),
    MemLp (heightDivide 1 B) 2 spatialMeasure → MemLp V 2 spatialMeasure →
    AEStronglyMeasurable J spatialMeasure →
    (∀ᵐ z ∂spatialMeasure, ‖J z‖ ≤ ‖B z‖*‖V z‖) → OuterFlux J

noncomputable def NonnegativeZero : Prop :=
  ∀ W : SpatialPoint → ℝ, Integrable W spatialMeasure →
    (∀ᵐ z ∂spatialMeasure, 0 ≤ W z) →
    (∫ z, W z ∂spatialMeasure) = 0 → W =ᵐ[spatialMeasure] 0

noncomputable def VerticalExclusion : Prop :=
  ∀ (a M : ℝ) (weight : SpatialPoint → ℝ), WeightBound a M weight →
  ∀ (g : SpatialPoint → PairValue) (c : (Fin 2 → ℝ) → PairValue),
    MemLp (heightDivide 1 g) 2 spatialMeasure →
    (∀ᵐ z ∂spatialMeasure, g z = weight z • c ![z 0,z 1]) → g =ᵐ[spatialMeasure] 0

noncomputable def PrimitiveFubini : Prop :=
  ∀ (v : SliceCorrection) (i : Slot),
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (sliceValue v) spatialH →
    Integrable (fun z => KWA3SliceEnergy.spatialDensity v z) spatialMeasure →
    ∀ᵐ q : (Fin 2 → ℝ), ∀ y : ℝ, 0 < y →
      IntervalIntegrable (fun s => sliceCoefficient v ![q 0,q 1,s] i) volume 0 y

noncomputable def ZeroVerticalConstant : Prop :=
  ∀ (n : ℕ) (f : SpatialPoint → EuclideanSpace ℝ (Fin n)),
    ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH →
    (∀ z ∈ spatialH, ∀ k : Fin n, spatialCoordDeriv (fun q => f q k) z 2 = 0) →
    (∀ (k : Fin n) (φ : (Fin 2 → ℝ) → ℝ),
      ContDiff ℝ (∞ : WithTop ℕ∞) φ → HasCompactSupport φ →
      Tendsto (fun y : ℝ => ∫ q, f ![q 0,q 1,y] k * φ q)
        (nhdsWithin 0 (Ioi 0)) (nhds 0)) →
    ∀ z ∈ spatialH, f z = 0

noncomputable def CutoffEnergy : Prop :=
  ∀ X : E3, ∃ η : ℕ → SpatialPoint → ℝ,
    (∀ n : ℕ, ContDiff ℝ (∞ : WithTop ℕ∞) (η n) ∧
      HasCompactSupport (η n) ∧ tsupport (η n) ⊆ spatialH ∧
      ∀ z : SpatialPoint, 0 ≤ η n z ∧ η n z ≤ 1) ∧
    (∀ z ∈ spatialH, Tendsto (fun n : ℕ => η n z) atTop (nhds 1)) ∧
    Tendsto (fun n : ℕ => ∫ z,
      (∑ j : Fin 3, (spatialCoordDeriv (η n) z j)^2) * ‖realize X z‖^2
      ∂spatialMeasure) atTop (nhds 0)

noncomputable def PompeiuZero : Prop :=
  ∀ (d : Data), 0 < d.a → ∀ (M : ℝ) (weight : SpatialPoint → ℝ),
    WeightBound d.a M weight → ∀ b c K : SpatialPoint → PairValue,
    PairSmooth b → PairSmooth c → PairSmooth K →
    MemLp (heightDivide 1 b) 2 spatialMeasure →
    MemLp (heightDivide 1 c) 2 spatialMeasure →
    MemLp (heightDivide 1 K) 2 spatialMeasure →
    (∀ z ∈ spatialH,
      pairDerivative b 2 z = (Real.sqrt 2*(weight z)⁻¹) • conjugateProduct d (K z) z) →
    (∀ z ∈ spatialH,
      pairDerivative b 0 z 0+pairDerivative b 1 z 1 =
        Real.sqrt 2*(weight z)⁻¹*(polyP d z*c z 1-polyQ z*c z 0) ∧
      pairDerivative b 0 z 1-pairDerivative b 1 z 0 =
        -Real.sqrt 2*(weight z)⁻¹*(polyP d z*c z 0+polyQ z*c z 1)) →
    ∀ y : ℝ, 0 < y → b ![d.a,0,y] = 0 ∧ b ![-d.a,0,y] = 0

noncomputable def S2Weight : Prop :=
  ∀ d : Data, KWMinimumTarget.ScalarSmooth d → KWMinimumTarget.S2 d →
    ∃ M : ℝ, WeightBound d.a M (fun z => Real.exp (U d (insertTime 0 z)))

end KWSequential713
