import A3StaticTimeSplit
import ScalarCoordinateBridge

/-! Literal three-dimensional slices of the actual static operator. All
derivatives are coordinate derivatives of the supplied field itself.
No slice derivative identity, static-field identity, regularity, or
coercivity is assumed. These are expression identities, not graph domains. -/
noncomputable section
namespace KWA3StaticSlices
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra
open KWStaticKWDerivatives (coordDeriv slice reconstructedA reconstructedPhi)
open KWStaticKWReconstruction (gradient connection higgs derivatives)
open KWScalarCoordinateBridge
open KWAlignedAugmentedSource KWPrincipalSymbol KWA1Operator KWA3StaticTimeSplit

abbrev SpatialPoint := Fin 3 → ℝ
abbrev SliceField := SpatialPoint → Fields
abbrev SliceCorrection := SliceField × SliceField

def insertTime (t : ℝ) (z : SpatialPoint) : Point := Fin.cons t z
def spatialPart (p : Point) : SpatialPoint := fun j => p j.succ
def restrictCorrection (u : Correction) (t : ℝ) : SliceCorrection :=
  (fun z => u.1 (insertTime t z),fun z => u.2 (insertTime t z))

@[simp] theorem insertTime_zero (t : ℝ) (z : SpatialPoint) : insertTime t z 0=t := rfl
@[simp] theorem insertTime_succ (t : ℝ) (z : SpatialPoint) (j : Fin 3) :
    insertTime t z j.succ=z j := rfl

theorem spatialPart_insertTime (t : ℝ) (z : SpatialPoint) :
    spatialPart (insertTime t z)=z := rfl

theorem insertTime_spatialPart (p : Point) : insertTime (p 0) (spatialPart p)=p := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem insertTime_update (t : ℝ) (z : SpatialPoint) (axis : Fin 3) (s : ℝ) :
    insertTime t (Function.update z axis s)=
      Function.update (insertTime t z) axis.succ s := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have hz : (0 : Fin 4)≠axis.succ := Ne.symm (Fin.succ_ne_zero axis)
    simp [insertTime,Function.update_apply,hz]
  · simp [insertTime,Function.update_apply]

theorem insertTime_time_update (t s : ℝ) (z : SpatialPoint) :
    insertTime s z=Function.update (insertTime t z) 0 s := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [insertTime,Function.update_apply]

def spatialCoordDeriv (f : SpatialPoint → ℝ) (z : SpatialPoint) (axis : Fin 3) : ℝ :=
  deriv (fun s => f (Function.update z axis s)) (z axis)

/-- Equality of literal slice functions gives equality of total derivatives;
there is no differentiability or supplied derivative-value hypothesis. -/
theorem spatial_derivative_restrict (f : Point → ℝ) (t : ℝ) (z : SpatialPoint)
    (axis : Fin 3) :
    spatialCoordDeriv (fun q => f (insertTime t q)) z axis=
      coordDeriv f (insertTime t z) axis.succ := by
  simp only [spatialCoordDeriv,KWStaticKWDerivatives.coordDeriv,
    KWStaticKWDerivatives.slice,insertTime_update,insertTime_succ]
  rfl

theorem time_derivative_restrict (f : Point → ℝ) (t : ℝ) (z : SpatialPoint) :
    deriv (fun s => f (insertTime s z)) t=coordDeriv f (insertTime t z) 0 := by
  have he : (fun s => f (insertTime s z))=
      (fun s => f (Function.update (insertTime t z) 0 s)) := by
    funext s
    rw [insertTime_time_update t s z]
  rw [he]
  rfl

/-- Three actual spatial derivatives embedded in the existing four-axis
array, with a zero time row. This is a construction from a slice field. -/
def sliceJets (A : SliceField) (z : SpatialPoint) : Jets :=
  fun axis => Fin.cases (fun _ _ => 0)
    (fun j i k => spatialCoordDeriv (fun q => A q i k) z j) axis

theorem sliceJets_restrict (A : Field) (t : ℝ) (z : SpatialPoint) :
    sliceJets (fun q => A (insertTime t q)) z=
      spatialDerivatives A (insertTime t z) := by
  ext axis i k
  refine Fin.cases ?_ (fun j => ?_) axis
  · simp [sliceJets,spatialDerivatives]
  · simpa [sliceJets,spatialDerivatives,derivatives] using
      spatial_derivative_restrict (fun q => A q i k) t z j

theorem scalar_spatialPoint (t : ℝ) (z : SpatialPoint) :
    KWScalarCoordinateBridge.spatialPoint (insertTime t z)=(z 0,z 1,z 2) := rfl

theorem scalar_gradient_time_independent (d : Data) (t s : ℝ) (z : SpatialPoint)
    (j : Fin 3) :
    gradient (U d) j (insertTime t z)=gradient (U d) j (insertTime s z) := by
  fin_cases j <;>
    simp [gradient,U,coordDeriv_x,coordDeriv_w,coordDeriv_y,scalar_spatialPoint] <;> rfl

/-- The literal reconstructed background, including its canonical scalar
gradient and fixed polynomial, is independent of time without a PDE premise. -/
theorem staticBackground_time_independent (d : Data) (t s : ℝ) (z : SpatialPoint) :
    correctionValue (staticBackground d) (insertTime t z)=
      correctionValue (staticBackground d) (insertTime s z) := by
  have hg : (fun j => gradient (U d) j (insertTime t z))=
      (fun j => gradient (U d) j (insertTime s z)) :=
    funext (scalar_gradient_time_independent d t s z)
  have hU : U d (insertTime t z)=U d (insertTime s z) := rfl
  have hPr : Pr d (insertTime t z)=Pr d (insertTime s z) := rfl
  have hPi : Pi d (insertTime t z)=Pi d (insertTime s z) := rfl
  apply Prod.ext <;>
    simp only [correctionValue,staticBackground,connection,higgs,
      reconstructedA,reconstructedPhi]
  · rw [hg]
  · rw [hg,hU,hPr,hPi]

/-- Actual transverse background sampled at time zero; the preceding
theorem proves that this choice has no mathematical effect. -/
def staticSliceBackground (d : Data) : SliceCorrection :=
  restrictCorrection (staticBackground d) 0

/-- The actual three-dimensional transverse expression, retaining all
24 field components and the original eight-row/gauge convention. -/
def transverse (d : Data) (v : SliceCorrection) (z : SpatialPoint) : Value :=
  KWA3StaticTimeSplit.normalize
    (orderedRows ((staticSliceBackground d).1 z) ((staticSliceBackground d).2 z)
      (v.1 z) (v.2 z) (sliceJets v.1 z) (sliceJets v.2 z))

theorem transverseAt_restrict (d : Data) (u : Correction) (t : ℝ) (z : SpatialPoint) :
    transverseAt d u (insertTime t z)=transverse d (restrictCorrection u t) z := by
  have hb := staticBackground_time_independent d t 0 z
  have hA := congrArg Prod.fst hb
  have hP := congrArg Prod.snd hb
  simp only [correctionValue] at hA hP
  simp only [transverseAt,transverse,staticSliceBackground,restrictCorrection]
  rw [sliceJets_restrict,sliceJets_restrict,hA,hP]

/-- The normalized physical static operator is the actual time derivative
plus the actual three-dimensional operator applied to the literal slice. -/
theorem actual_static_slice_split (d : Data) (u : Correction) (t : ℝ) (z : SpatialPoint) :
    KWA3StaticTimeSplit.normalize (staticLinear d u (insertTime t z))=
      timeDerivative u (insertTime t z)+transverse d (restrictCorrection u t) z := by
  rw [actual_static_time_split,transverseAt_restrict]

end KWA3StaticSlices

#print axioms KWA3StaticSlices.spatial_derivative_restrict
#print axioms KWA3StaticSlices.time_derivative_restrict
#print axioms KWA3StaticSlices.sliceJets_restrict
#print axioms KWA3StaticSlices.scalar_gradient_time_independent
#print axioms KWA3StaticSlices.staticBackground_time_independent
#print axioms KWA3StaticSlices.transverseAt_restrict
#print axioms KWA3StaticSlices.actual_static_slice_split
