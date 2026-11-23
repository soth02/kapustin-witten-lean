import KerRealIntegratedFaceGreen964
import KerRealNormalizedFaceMoments963
import KerRealDerivativeFaceVanish962
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ContDiff Topology
noncomputable section
namespace KerRealInwardFluxLimit966

abbrev Face := Fin 2 → ℝ
abbrev Z := KerRealE1SymbolBridge924.Z

/-- Literal alignment: the 964 value term is the 963 normalized moment. -/
theorem valueTerm_eq_normalizedMoment (phi : Z → ℝ) (eps : ℝ) (j : Fin 3) (positive : Bool) :
    KerRealIntegratedFaceGreen964.valueTerm phi eps j positive =
      KerRealNormalizedFaceMoments963.normalizedMoment phi eps j positive := rfl

/-- The 962 derivative-face point (offset `sign * eps`) is the 961 face point
(offset `if positive then eps else -eps`) used by 964. -/
theorem facePoint_align (j : Fin 3) (positive : Bool) (eps : ℝ) (w : Face) :
    KerRealDerivativeFaceVanish962.facePoint j positive eps w =
      KerRealWeightedFaceCollapse961.facePoint j positive eps w := by
  unfold KerRealDerivativeFaceVanish962.facePoint KerRealWeightedFaceCollapse961.facePoint
  cases positive <;> simp [KerRealDerivativeFaceVanish962.sign]

/-- The 962 derivative-face radius is the 962 face-Green radius used by 964. -/
theorem rho_align (w : Face) :
    KerRealDerivativeFaceVanish962.rho w = KerRealFaceGreenExpansion962.rho w := rfl

/-- The 964 derivative-face integral is the 962 derivative-face integral. -/
theorem derivIntegral_align (phi : Z → ℝ) (eps : ℝ) (j : Fin 3) (positive : Bool) :
    (∫ w in KerRealCubicalFaceScaling958.faceCube 1,
      KerRealE1SymbolBridge924.coordDeriv phi
        (KerRealWeightedFaceCollapse961.facePoint j positive eps w) j /
        KerRealFaceGreenExpansion962.rho w ∂(volume : Measure Face)) =
    ∫ w in KerRealCubicalFaceScaling958.faceCube 1,
      KerRealE1SymbolBridge924.coordDeriv phi
        (KerRealDerivativeFaceVanish962.facePoint j positive eps w) j /
        KerRealDerivativeFaceVanish962.rho w ∂(volume : Measure Face) := by
  simp only [facePoint_align, rho_align]

/-- Each 964 derivative face term, `(eps * sign / (4 pi))` times the 962 integral,
tends to zero: accepted 962 times the fixed constant `sign / (4 pi)`. -/
theorem derivativeTerm_tendsto_zero (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) (j : Fin 3) (positive : Bool) :
    Tendsto (fun eps : ℝ => KerRealIntegratedFaceGreen964.derivativeTerm phi eps j positive)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h := ((KerRealDerivativeFaceVanish962.derivative_face_vanish
    phi hphi hc j positive).2).const_mul
      (KerRealFaceGreenExpansion962.sign positive / (4 * Real.pi))
  rw [mul_zero] at h
  refine h.congr (fun eps => ?_)
  simp only [KerRealIntegratedFaceGreen964.derivativeTerm, derivIntegral_align]
  ring

/-- The six derivative face terms sum to a quantity tending to zero. -/
theorem derivativeSum_tendsto_zero (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) :
    Tendsto (fun eps : ℝ => ∑ j : Fin 3, ∑ positive : Bool,
      KerRealIntegratedFaceGreen964.derivativeTerm phi eps j positive)
      (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have h := tendsto_finset_sum (Finset.univ : Finset (Fin 3)) (fun j _ =>
    tendsto_finset_sum (Finset.univ : Finset Bool) (fun positive _ =>
      derivativeTerm_tendsto_zero phi hphi hc j positive))
  simp only [Finset.sum_const_zero] at h
  exact h

/-- The six 964 value terms are the six 963 normalized moments, tending to `phi 0`. -/
theorem valueSum_tendsto (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi)
    (hc : HasCompactSupport phi) :
    Tendsto (fun eps : ℝ => ∑ j : Fin 3, ∑ positive : Bool,
      KerRealIntegratedFaceGreen964.valueTerm phi eps j positive)
      (nhdsWithin 0 (Ioi 0)) (nhds (phi 0)) :=
  KerRealNormalizedFaceMoments963.six_normalized_face_moments phi hphi hc

/-- Inward six-face shrinking limit: the inward physical-face flux of the cube
`[-eps, eps]^3` tends to `-phi 0`.  The 964 decomposition is used only on the
eventual set `0 < eps`. -/
theorem inward_six_face_limit
    (phi : KerRealE1SymbolBridge924.Z → ℝ)
    (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi) :
    Tendsto (fun eps : ℝ =>
      -(∑ j : Fin 3, ∑ positive : Bool,
        KerRealIntegratedFaceGreen964.faceFlux phi eps j positive))
      (nhdsWithin 0 (Ioi 0)) (nhds (-phi (0 : KerRealE1SymbolBridge924.Z))) := by
  have hlim := (valueSum_tendsto phi hphi hc).neg.sub (derivativeSum_tendsto_zero phi hphi hc)
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with eps heps
  exact (KerRealIntegratedFaceGreen964.inward_six_face_decomposition phi hphi hc eps heps).symm

end KerRealInwardFluxLimit966
