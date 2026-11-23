import ScalarNormalizedJets

noncomputable section
namespace KWScalarNormalizedEquation
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWA3ScalarRescaleDefs KWScalarNormalizedValue KWScalarNormalizedPotential
open KWScalarNormalizedJets KWScalarGlobalForcing KWA3EndStaticCoefficient
open KWA3ScalarForcingHolder (scalarBall)

theorem normalizedPotential_actual (d : Data) (p : Point) (z : Spatial) :
    normalizedPotential d p z =
      -((Pr d (transversePoint p (p 3) z))^2+
        (Pi d (transversePoint p (p 3) z))^2)/(distanceProduct d p)^2 := by
  unfold normalizedPotential rootFactor distanceProduct
  rw [mul_pow]
  simp only [Pr,Pi,roots,KWScalarCoordinateBridge.polyRe,KWScalarCoordinateBridge.polyIm,
    KWComplexRootPotential.polynomial,KWComplexRootPotential.factor,List.prod_cons,List.prod_nil,
    Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.one_re,Complex.one_im]
  simp [transversePoint,center,div_mul_div_comm]
  ring

theorem normalizedScalar_equation (d : Data) (hs : ScalarSmooth d) (hS1 : S1 d)
    (p : Point) (hp : p ∈ halfSpace) (z : Spatial) (hz : z ∈ scalarBall) :
    laplacian (normalizedScalar d p) z =
      normalizedPotential d p z * Real.exp (-2*normalizedScalar d p z) := by
  have hq := (KWA3ScalarHeightBalls.transverse_height_bounds p hp z hz).1
  have hD := distanceProduct_pos d p hp
  have hy : 0 < p 3 := hp
  have he : Real.exp (2*Real.log (p 3*distanceProduct d p)) =
      (p 3*distanceProduct d p)^2 := by
    rw [show 2*Real.log (p 3*distanceProduct d p) =
      Real.log (p 3*distanceProduct d p)+Real.log (p 3*distanceProduct d p) by ring,
      Real.exp_add,Real.exp_log (mul_pos hy hD)]
    ring
  have hf : Real.exp (-2*normalizedScalar d p z) =
      Real.exp (-2*U d (transversePoint p (p 3) z))*(p 3*distanceProduct d p)^2 := by
    rw [normalizedScalar,show -2*(U d (transversePoint p (p 3) z)-
      Real.log (p 3*distanceProduct d p)) = -2*U d (transversePoint p (p 3) z)+
      2*Real.log (p 3*distanceProduct d p) by ring,Real.exp_add,he]
  rw [normalizedScalar_laplacian d hs p z hq,actual_laplacian_equation d hS1 _ hq,
    normalizedPotential_actual,hf]
  field_simp [hD.ne']
  ring

end KWScalarNormalizedEquation
