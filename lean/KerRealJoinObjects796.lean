import AnalyticShapes713

/-! Objects for proposed statements only. No row or kernel theorem is proved. -/
set_option autoImplicit false
noncomputable section
namespace KWJoinObjects796
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWCSliceJets KWE3JetCarrier121 KWE3HExt146 KWRegularityImports
open KWTargetApproximation MeasureTheory Filter Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace

abbrev Field := SpatialPoint → FieldValue
noncomputable def e (t : Fin 2) (i : Fin 4) (k : Fin 3) : FieldValue :=
  (WithLp.equiv 2 _).symm (fun s => if s = (t, (i,k)) then 1 else 0)
noncomputable def a (i : Fin 4) (k : Fin 3) : FieldValue := e 0 i k
noncomputable def b (i : Fin 4) (k : Fin 3) : FieldValue := e 1 i k
noncomputable def rt (x y : FieldValue) : FieldValue := (Real.sqrt 2)⁻¹ • (x+y)

/- Sector order: Type I, even2, even6, rotated odd4, rotated odd6.
The lists are the literal orthonormal coordinates of IDENTITY.md §§1–5. -/
noncomputable def sectorBasis (s : Fin 5) : List FieldValue :=
  match s.val with
  | 0 => [a 0 0,a 0 1,a 0 2,b 3 0,b 3 1,b 3 2]
  | 1 => [rt (b 1 1) (-b 2 2),rt (b 1 2) (b 2 1)]
  | 2 => [a 1 0,a 2 0,a 3 0,b 0 0,rt (b 1 1) (b 2 2),rt (b 1 2) (-b 2 1)]
  | 3 => [rt (a 1 1) (-a 2 2),rt (a 1 2) (a 2 1),
          rt (a 3 1) (b 0 2),rt (a 3 2) (-b 0 1)]
  | _ => [b 1 0,b 2 0,rt (a 1 1) (a 2 2),rt (a 1 2) (-a 2 1),
          rt (b 0 1) (a 3 2),rt (b 0 2) (-a 3 1)]
noncomputable def projValue (s : Fin 5) (x : FieldValue) : FieldValue :=
  ((sectorBasis s).map (fun v => (@inner ℝ FieldValue _ x v) • v)).sum
noncomputable def proj (s : Fin 5) (f : Field) : Field := fun z => projValue s (f z)
noncomputable def co (s : Fin 5) (k : ℕ) (f : Field) (z : SpatialPoint) : ℝ :=
  @inner ℝ FieldValue _ (f z) ((sectorBasis s)[k]?.getD 0)
noncomputable def pair (x y : ℝ) : PairValue := (WithLp.equiv 2 _).symm ![x,y]
noncomputable def triple (x y z : ℝ) : CurrentValue := (WithLp.equiv 2 _).symm ![x,y,z]
noncomputable def weight (d : Data) (z : SpatialPoint) : ℝ := Real.exp (U d (insertTime 0 z))
noncomputable def psi (d : Data) (f : Field) (z : SpatialPoint) : PairValue :=
  ∫ s in (0 : ℝ)..z 2,
    weight d (liftHeight z s) • pair (co 3 2 f (liftHeight z s)) (-co 3 3 f (liftHeight z s))
noncomputable def oddB (f : Field) (z : SpatialPoint) : PairValue := pair (co 4 0 f z) (co 4 1 f z)
noncomputable def oddC (f : Field) (z : SpatialPoint) : PairValue := pair (co 4 2 f z) (co 4 3 f z)
noncomputable def oddK (f : Field) (z : SpatialPoint) : PairValue := pair (co 4 4 f z) (co 4 5 f z)
noncomputable def j4 (d : Data) (f : Field) (z : SpatialPoint) : CurrentValue :=
  (weight d z)⁻¹ • triple
    (psi d f z 0*co 3 0 f z-psi d f z 1*co 3 1 f z)
    (psi d f z 0*co 3 1 f z+psi d f z 1*co 3 0 f z)
    (psi d f z 0*co 3 2 f z-psi d f z 1*co 3 3 f z)
/- m is a SEPARATE smooth extension. Never substitute the totalized quotient on its divisor. -/
noncomputable def j6 (d : Data) (f : Field) (m : SpatialPoint → PairValue)
    (z : SpatialPoint) : CurrentValue :=
  weight d z • triple
    (-m z 1*co 4 2 f z+m z 0*co 4 3 f z)
    (m z 0*co 4 2 f z+m z 1*co 4 3 f z)
    (m z 0*co 4 4 f z+m z 1*co 4 5 f z)
noncomputable def phi (f : Field) (z : SpatialPoint) : PairValue :=
  primitive (fun q => pair (co 2 3 f q) (co 2 2 f q)) z
noncomputable def je (f : Field) (z : SpatialPoint) : CurrentValue :=
  triple (phi f z 1*co 2 0 f z-phi f z 0*co 2 1 f z)
    (phi f z 0*co 2 0 f z+phi f z 1*co 2 1 f z)
    (phi f z 0*co 2 3 f z+phi f z 1*co 2 2 f z)
noncomputable def density (s : Fin 5) (f : Field) (z : SpatialPoint) : ℝ := ‖proj s f z‖^2
noncomputable def hnorm (d : Data) (f : Field) (z : SpatialPoint) : ℝ :=
  ‖Hpt d (decode f) z‖^2
noncomputable def tailSquare (r : ℝ) (f : Field) : ℝ :=
  ∫ z in {z : SpatialPoint | r ≤ radius z}, ‖f z‖^2 ∂spatialMeasure
noncomputable def verticalDensityI (f : Field) (z : SpatialPoint) : ℝ :=
  ∑ k : Fin 6, (spatialCoordDeriv (co 0 k.val f) z 2)^2
noncomputable def cutoffError (η : SpatialPoint → ℝ) (f : Field) (z : SpatialPoint) : ℝ :=
  (∑ j : Fin 3, (spatialCoordDeriv η z j)^2)*‖proj 0 f z‖^2
/- modelDatum is only a carrier for the explicit differential expression.
It is not ValidData: its a is zero. Scalar Point is the product (x,w,y). -/
noncomputable def modelDatum (d : Data) : Data :=
  {d with a := 0, scalar := fun p =>
    Real.log (p.2.2*(p.1^2+p.2.1^2+(4/3 : ℝ)*p.2.2^2))}

end KWJoinObjects796
