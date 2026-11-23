import KerRealWeightedFaceCollapse961
import KerRealCubeFaceNormalization960
import KerRealFixedCutoffs934
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped ContDiff Topology
noncomputable section
namespace KerRealNormalizedFaceMoments963
abbrev Face := KerRealWeightedFaceCollapse961.Face
abbrev Z := KerRealWeightedFaceCollapse961.Z
noncomputable def normalizedMoment (phi : Z → ℝ) (eps : ℝ)
    (j : Fin 3) (positive : Bool) : ℝ :=
  (1 / (4 * Real.pi)) * ∫ w in KerRealCubicalFaceScaling958.faceCube 1,
    KerRealWeightedFaceCollapse961.weight w *
      phi (KerRealWeightedFaceCollapse961.facePoint j positive eps w)
      ∂(volume : Measure Face)

/-- Literal definition alignment: the weight of 961 is identical to the weight of 960. -/
theorem weight_eq_norm_weight :
    KerRealWeightedFaceCollapse961.weight = KerRealCubeFaceNormalization960.weight :=
  rfl

/-- Literal definition alignment: the unit square `faceCube 1` of 958 is identical to `square` of 960. -/
theorem faceCube_one_eq_square :
    KerRealCubicalFaceScaling958.faceCube 1 = KerRealCubeFaceNormalization960.square :=
  rfl

/-- Genuine integrability of the weight on the fixed square (from accepted 961). -/
theorem weight_integrableOn :
    IntegrableOn KerRealWeightedFaceCollapse961.weight
      (KerRealCubicalFaceScaling958.faceCube 1) (volume : Measure Face) :=
  KerRealWeightedFaceCollapse961.weight_integrableOn

/-- Genuine integrability of each weighted face sample on the fixed square (from accepted 961). -/
theorem sample_integrableOn
    (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (j : Fin 3) (positive : Bool) (eps : ℝ) (heps : 0 < eps) :
    IntegrableOn
      (fun w => KerRealWeightedFaceCollapse961.weight w *
        phi (KerRealWeightedFaceCollapse961.facePoint j positive eps w))
      (KerRealCubicalFaceScaling958.faceCube 1) (volume : Measure Face) :=
  (KerRealWeightedFaceCollapse961.weighted_face_collapse phi hphi hc j positive).2.1 eps heps

/-- The mass of the 961 weight over `faceCube 1` equals `2 * Real.pi / 3` (by 960). -/
theorem weight_mass_eq :
    (∫ w in KerRealCubicalFaceScaling958.faceCube 1,
      KerRealWeightedFaceCollapse961.weight w ∂(volume : Measure Face)) =
      2 * Real.pi / 3 := by
  simp only [faceCube_one_eq_square, weight_eq_norm_weight]
  exact KerRealCubeFaceNormalization960.cube_face_mass.2

/-- Single-face normalization constant: `(1 / (4 * Real.pi)) * (2 * Real.pi / 3) = 1 / 6`. -/
theorem normalized_mass_coeff :
    (1 / (4 * Real.pi)) *
      (∫ w in KerRealCubicalFaceScaling958.faceCube 1,
        KerRealWeightedFaceCollapse961.weight w ∂(volume : Measure Face)) =
      (1 / 6 : ℝ) := by
  rw [weight_mass_eq]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-- Six-face normalization constant: `6 * (1 / 6) = 1` on the 961/958 objects. -/
theorem six_faces_normalized_eq :
    6 * ((1 / (4 * Real.pi)) *
      (∫ w in KerRealCubicalFaceScaling958.faceCube 1,
        KerRealWeightedFaceCollapse961.weight w ∂(volume : Measure Face))) =
      1 := by
  rw [normalized_mass_coeff]
  norm_num

/-- Finite sum of `(1 / 6) * c` over `Fin 3` and `Bool` equals `c`. -/
theorem six_faces_const_sum (c : ℝ) :
    (∑ _j : Fin 3, ∑ _positive : Bool, (1 / 6 : ℝ) * c) = c := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
  ring

theorem normalized_face_moment
    (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (j : Fin 3) (positive : Bool) :
    Tendsto (fun eps : ℝ => normalizedMoment phi eps j positive)
      (nhdsWithin 0 (Ioi 0)) (nhds ((1 / 6 : ℝ) * phi (0 : Z))) := by
  have hcol :=
    (KerRealWeightedFaceCollapse961.weighted_face_collapse phi hphi hc j positive).2.2
  have hmul :
      Tendsto (fun eps : ℝ => normalizedMoment phi eps j positive)
        (nhdsWithin 0 (Ioi 0))
        (nhds ((1 / (4 * Real.pi)) *
          ((∫ w in KerRealCubicalFaceScaling958.faceCube 1,
            KerRealWeightedFaceCollapse961.weight w ∂(volume : Measure Face)) *
            phi (0 : Z)))) :=
    hcol.const_mul (1 / (4 * Real.pi))
  have htarget :
      (1 / (4 * Real.pi)) *
        ((∫ w in KerRealCubicalFaceScaling958.faceCube 1,
          KerRealWeightedFaceCollapse961.weight w ∂(volume : Measure Face)) *
          phi (0 : Z)) =
        (1 / 6 : ℝ) * phi (0 : Z) := by
    rw [← mul_assoc, normalized_mass_coeff]
  rwa [htarget] at hmul

theorem six_normalized_face_moments
    (phi : Z → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi) :
    Tendsto (fun eps : ℝ => ∑ j : Fin 3, ∑ positive : Bool,
      normalizedMoment phi eps j positive)
      (nhdsWithin 0 (Ioi 0)) (nhds (phi (0 : Z))) := by
  have hsum :
      Tendsto (fun eps : ℝ => ∑ j : Fin 3, ∑ positive : Bool,
        normalizedMoment phi eps j positive)
        (nhdsWithin 0 (Ioi 0))
        (nhds (∑ _j : Fin 3, ∑ _positive : Bool, (1 / 6 : ℝ) * phi (0 : Z))) :=
    tendsto_finset_sum Finset.univ fun j _ =>
      tendsto_finset_sum Finset.univ fun positive _ =>
        normalized_face_moment phi hphi hc j positive
  rwa [six_faces_const_sum] at hsum

end KerRealNormalizedFaceMoments963
