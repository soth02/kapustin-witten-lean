import Input1UpperHeightDerivative1551
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Determinant
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Input1UpperGraphGeometry1547 KWKerRealSourceBindCore717
namespace Input1ConeDifferential1553

noncomputable def planar (q : Space) : E :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q 0, q 1]
noncomputable def coneDomain : Set Space :=
  {q | planar q ∈ B ∧ 0 < q 2 ∧ q 2 < 1}
noncomputable def coneMap (q : Space) : Space := q 2 • graphVec (planar q)

noncomputable def P : Space →L[ℝ] E :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1])

theorem P_apply (q : Space) : P q = planar q := by
  ext i
  fin_cases i <;> simp [P, planar]

noncomputable def H (q : Space) : Space →L[ℝ] ℝ :=
  (-(height (planar q))⁻¹ •
    ((planar q) 0 • (EuclideanSpace.proj 0 : E →L[ℝ] ℝ) +
     (planar q) 1 • (EuclideanSpace.proj 1 : E →L[ℝ] ℝ))).comp P

noncomputable def G (q : Space) : Space →L[ℝ] Space :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, H q])

noncomputable def D (q : Space) : Space →L[ℝ] Space :=
  (EuclideanSpace.proj 2 : Space →L[ℝ] ℝ).smulRight (graphVec (planar q)) + q 2 • G q

theorem cone_hasFDerivAt (q : Space) (hq : q ∈ coneDomain) :
    HasFDerivAt coneMap (D q) q := by
  have hp : HasFDerivAt planar P q := by
    simpa only [show (fun x => P x) = planar from funext P_apply] using (P.hasFDerivAt (x := q))
  have hh := (Input1UpperHeightDerivative1551.height_hasFDerivAt (planar q) hq.1).comp q hp
  have hg : HasFDerivAt (fun x : Space => graphVec (planar x)) (G q) q := by
    have hc : HasFDerivAt (fun x : Space => ![x 0, x 1, height (planar x)])
        (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, H q]) q := by
      apply hasFDerivAt_pi.mpr
      intro i
      fin_cases i
      · exact (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).hasFDerivAt
      · exact (EuclideanSpace.proj 1 : Space →L[ℝ] ℝ).hasFDerivAt
      · exact hh
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp q hc
  simpa only [D, coneMap, add_comm] using
    (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.smul hg

theorem D_det (q : Space) (hq : q ∈ coneDomain) :
    (D q).det = q 2 ^ 2 / height (planar q) := by
  change (D q).toLinearMap.det = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  rw [Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, D, G, H, P, planar, graphVec, coordVec,
    EuclideanSpace.basisFun_toBasis, PiLp.basisFun_apply, PiLp.basisFun_repr]
  have hs := height_sq (planar q) hq.1
  have hn := ne_of_gt (height_pos (planar q) hq.1)
  change height (planar q) ^ 2 = 1 - q 0 ^ 2 - q 1 ^ 2 at hs
  change q 2 * q 2 * height (planar q) +
    q 2 * q 1 * (q 2 * ((height (planar q))⁻¹ * q 1)) +
    q 0 * q 2 * (q 2 * ((height (planar q))⁻¹ * q 0)) =
      q 2 ^ 2 / height (planar q)
  field_simp [hn]
  linear_combination q 2 ^ 2 * hs

theorem cone_differential (q : Space) (hq : q ∈ coneDomain) :
    DifferentiableAt ℝ coneMap q ∧
      (fderiv ℝ coneMap q).det = q 2 ^ 2 / height (planar q) := by
  have h := cone_hasFDerivAt q hq
  exact ⟨h.differentiableAt, by rw [h.fderiv]; exact D_det q hq⟩
end Input1ConeDifferential1553
