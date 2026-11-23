import FermiCorePullback
import EnergyFunctionals
import Mathlib.MeasureTheory.Function.Jacobian

/-! Actual four-dimensional Jacobian and nonnegative change of variables for
the constructed collar map. The absolute determinant remains in every
transport formula. Integrals may be infinite; no source bound or measure
preservation is assumed. This is spatial volume transport, independent of
the orthogonal rotation of the field's coefficient indices. -/
noncomputable section
namespace KWTargetFermiVolume
open KWTargetApproximation KWTargetPerturbation KWTargetFermiCoreGeometry
open KWTargetFermiCorePullback KWTargetEnergy
open MeasureTheory Set
open scoped ENNReal ContDiff

/-- The determinant is that of the actual full four-dimensional derivative,
including the height coordinate. The matrix is derived from actual columns. -/
theorem collar_determinant (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (p : Point)
    (hp : boundaryPoint p∈core d j) :
    (fderiv ℝ (collarMap d s) p).det=tangentFactor d s j (boundaryPoint p) := by
  have hc := collar_columns d hd s hg j p hp
  have hm : LinearMap.toMatrix' (fderiv ℝ (collarMap d s) p).toLinearMap =
      (![![1-curvature d s j (p 0)*p 2,0,-slope d s j (p 0)/alpha d s j (p 0),0],
        ![0,1,0,0],
        ![(1-curvature d s j (p 0)*p 2)*slope d s j (p 0),0,(alpha d s j (p 0))⁻¹,0],
        ![0,0,0,1]] : Matrix (Fin 4) (Fin 4) ℝ) := by
    ext i k
    rw [LinearMap.toMatrix'_apply]
    have he : (fun l : Fin 4 => if l=k then (1:ℝ) else 0)=coordinateVector k := by
      ext l
      simp [coordinateVector,Pi.single_apply,eq_comm]
    rw [he]
    change (fderiv ℝ (collarMap d s) p (coordinateVector k)) i=_
    rw [congrFun hc k]
    fin_cases i <;> fin_cases k <;>
      simp [coordinateVector,extendPoint,normal,KWTargetFermiCoreGeometry.slope,Pi.single_apply,Pi.smul_apply,
        Matrix.vecHead,Matrix.vecTail,div_eq_mul_inv,mul_comm]
  rw [ContinuousLinearMap.det,←LinearMap.det_toMatrix',hm,Matrix.det_succ_row _ (3:Fin 4)]
  simp [Fin.sum_univ_four,Matrix.det_fin_three,Matrix.submatrix_apply,
    Fin.succAbove,Fin.insertNth,Matrix.vecHead,Matrix.vecTail]
  have ha : alpha d s j (p 0)≠0 := ne_of_gt (KWTargetBentSmoothness.alpha_pos d s j (p 0))
  have hs : (alpha d s j (p 0))^2=1+(slope d s j (p 0))^2 :=
    Real.sq_sqrt (by positivity)
  dsimp [tangentFactor,boundaryPoint]
  field_simp [ha]
  linear_combination -(1-curvature d s j (p 0)*p 2)*hs

/-- The actual image of every measurable region is measurable. -/
theorem collar_image_measurable (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (S : Set Point) (hS : MeasurableSet S) : MeasurableSet (collarMap d s '' S) := by
  apply measurable_image_of_fderivWithin hS
    (fun p _ => (hg.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top) p).hasFDerivAt.hasFDerivWithinAt)
  exact hg.1.injective.injOn

/-- Instantiated nonnegative change of variables on any measurable core
region. Mathlib's lower-integral theorem needs no measurability premise on g
and no finiteness premise; its absolute Jacobian has not been suppressed. -/
theorem lintegral_core_image (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (S : Set Point) (hS : MeasurableSet S)
    (hcore : ∀p∈S, boundaryPoint p∈core d j) (g : Point → ℝ≥0∞) :
    (∫⁻x in collarMap d s '' S, g x ∂volume) =
      ∫⁻p in S, ENNReal.ofReal |tangentFactor d s j (boundaryPoint p)| *
        g (collarMap d s p) ∂volume := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun p _ => (hg.2.2.1.differentiable (WithTop.coe_le_coe.mpr le_top) p).hasFDerivAt.hasFDerivWithinAt)
    hg.1.injective.injOn g]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem hS] with p hp
  rw [collar_determinant d hd s hg j p (hcore p hp)]

/-- The same transport uses the exact half-space measure of the source
functional. Both restricted measures reduce to volume on these regions
because the actual collar map preserves the positive height coordinate. -/
theorem lintegral_halfSpace_core_image (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (S : Set Point) (hS : MeasurableSet S)
    (hcore : ∀p∈S, boundaryPoint p∈core d j) (hh : S⊆halfSpace)
    (g : Point → ℝ≥0∞) :
    (∫⁻x in collarMap d s '' S, g x ∂halfSpaceMeasure) =
      ∫⁻p in S, ENNReal.ofReal |tangentFactor d s j (boundaryPoint p)| *
        g (collarMap d s p) ∂halfSpaceMeasure := by
  have him : collarMap d s '' S⊆halfSpace := by
    rintro _ ⟨p,hp,rfl⟩
    simpa [halfSpace,collarMap,extendPoint] using hh hp
  simp only [halfSpaceMeasure,Measure.restrict_restrict_of_subset him,
    Measure.restrict_restrict_of_subset hh]
  exact lintegral_core_image d hd s hg j S hS hcore g

end KWTargetFermiVolume
