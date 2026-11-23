import A3GaugeActualFirstJets

/-! The literal ordinary reference is normalized in physical Cartesian
coordinates. The inverse collar derivative is retained in its connection. -/
noncomputable section
namespace KWA4NahmPhysicalConnection
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWSU2Coordinates KWA4NahmTau KWA3RotationPhysical KWA3GaugeRotation
open KWA3GaugeActualFirstJets
open scoped ContDiff

def chartConnection (d : Data) (s : Amplitude) : Field := fun p =>
  ![ordinaryB d s (boundaryPoint p) 0,ordinaryB d s (boundaryPoint p) 1,
    ordinaryB d s (boundaryPoint p) 2,0]

def physicalConnection (d : Data) (s : Amplitude) : Field :=
  oneFormPullback (Function.invFun (collarMap d s)) (chartConnection d s)

def ordinaryReference (d : Data) (s : Amplitude) : Correction :=
  (physicalConnection d s,fun p i => (p 3)⁻¹ • physicalTau d s p i)

def standardReference : Correction :=
  (0,fun p i => (p 3)⁻¹ • standardTriad i)

theorem chartPoint_derivative (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (p v : Point) (j : Fin 3) :
    (fderiv ℝ (chartPoint d s) p v) j =
      (fderiv ℝ (Function.invFun (collarMap d s)) p v) j.castSucc := by
  let L : Point →L[ℝ] BoundaryPoint := ContinuousLinearMap.pi fun k : Fin 3 =>
    (ContinuousLinearMap.proj k.castSucc).comp
      (fderiv ℝ (Function.invFun (collarMap d s)) p)
  have hh : HasFDerivAt (fun z => boundaryPoint (Function.invFun (collarMap d s) z)) L p := by
    apply hasFDerivAt_pi.mpr
    intro k
    have hk := hasFDerivAt_pi'.mp ((hg.2.2.2.1.differentiable (by simp) p).hasFDerivAt) k.castSucc
    fin_cases k <;> simpa [boundaryPoint,Matrix.cons_val_two] using hk
  have he : chartPoint d s = fun z => boundaryPoint (Function.invFun (collarMap d s) z) := by
    funext z
    exact inverseBoundary_at_physical_point d s hg z
  rw [he,hh.fderiv]
  rfl

theorem physical_connection_formula (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (p : Point) (i : Fin 4) :
    physicalConnection d s p i = ∑ j : Fin 3,
      (fderiv ℝ (chartPoint d s) p (coordinateVector i)) j •
        ordinaryB d s (chartPoint d s p) j := by
  simp_rw [chartPoint_derivative d s hg]
  have he := inverseBoundary_at_physical_point d s hg p
  ext k
  simp [physicalConnection,oneFormPullback,chartConnection,chartPoint,he,
    Fin.sum_univ_three,Fin.sum_univ_four,Matrix.cons_val_two,Matrix.cons_val_three]

theorem physical_gauge_rate (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (p : Point) (i : Fin 4) :
    physicalGaugeRate d s p i =
      inverseLinear d s (chartPoint d s p) (physicalConnection d s p i) := by
  rw [physical_connection_formula d s hg]
  rfl

/-- All four physical columns are normalized; no coordinate is rotated.
The assertion on the positive half-space is a restriction of this algebraic
identity, which also holds for the totalized height factor at zero. -/
theorem normalize_ordinary_reference (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (p : Point)
    (hp : boundaryPoint p ∈ physicalOrdinary d s) :
    ((normalizeBackground d s (ordinaryReference d s)).1 p,
      (normalizeBackground d s (ordinaryReference d s)).2 p) =
      (standardReference.1 p,standardReference.2 p) := by
  apply Prod.ext
  · funext i
    simp only [normalizeBackground,ordinaryReference,normalizeField,
      physical_gauge_rate d s hg,sub_self,standardReference,Pi.zero_apply]
  · funext i
    change inverseLinear d s (chartPoint d s p) ((p 3)⁻¹ • physicalTau d s p i) =
      (p 3)⁻¹ • standardTriad i
    rw [map_smul]
    congr 1
    exact congrFun (physical_normalized_tau d hd s hg p hp) i

theorem small_normalize_ordinary_reference (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0<rho ∧ ∀ s : Amplitude, amplitudeSize s<rho →
      ∀ p : Point, p∈halfSpace → boundaryPoint p∈physicalOrdinary d s →
        ((normalizeBackground d s (ordinaryReference d s)).1 p,
          (normalizeBackground d s (ordinaryReference d s)).2 p) =
          (standardReference.1 p,standardReference.2 p) := by
  obtain ⟨rho,hrho,hg⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  exact ⟨rho,hrho,fun s hs p _ hp => normalize_ordinary_reference d hd s (hg s hs).1 p hp⟩

end KWA4NahmPhysicalConnection
