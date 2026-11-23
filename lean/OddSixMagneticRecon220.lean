import KerRealSubharmonicReconstruction1153

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealOddSixMagneticRecon220
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KWTargetApproximation KerRealSubharmonicCalculus1153


-- Product differentiation cancels the negative logarithmic connection.
theorem cov_weight220 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (m : SpatialPoint → PairValue) (hm : PairSmooth m)
    (i : Fin 3) (k : Fin 2) (p : SpatialPoint) (hp : p ∈ spatialH) :
    D i (fun q => weight d q * m q k) p + (-g d i p) * (weight d p * m p k) =
      weight d p * pairDerivative m i p k := by
  have hk := (contDiffOn_piLp 2).mp hm k
  rw [D_mul _ _ (KerRealDefectVerticalConstancy1014.weight_contDiffOn1014 d hs) hk i p hp,
    D_weight d hs i p hp, D_eq _ hk p hp i]
  change weight d p * g d i p * m p k + weight d p * spatialCoordDeriv (fun q => m q k) p i +
    (-g d i p) * (weight d p * m p k) = weight d p * spatialCoordDeriv (fun q => m q k) p i
  ring

theorem odd6_magnetic_recon220 (d : Data) (hs : KWMinimumTarget.ScalarData d) (f : Field)
    (m : SpatialPoint → PairValue) (hm : PairSmooth m)
    (hmu : ∀ z ∈ spatialH, MuRelations (weight d) (oddC f) (oddK f) m z) :
    (∀ p ∈ spatialH, co 4 3 f p =
      (D 0 (fun q => weight d q * m q 0) p + (-g d 0 p) * (weight d p * m p 0)) +
        (D 1 (fun q => weight d q * m q 1) p + (-g d 1 p) * (weight d p * m p 1))) ∧
    (∀ p ∈ spatialH, co 4 2 f p =
      (D 1 (fun q => weight d q * m q 0) p + (-g d 1 p) * (weight d p * m p 0)) -
        (D 0 (fun q => weight d q * m q 1) p + (-g d 0 p) * (weight d p * m p 1))) ∧
    (∀ p ∈ spatialH, co 4 4 f p =
      D 2 (fun q => weight d q * m q 0) p + (-g d 2 p) * (weight d p * m p 0)) ∧
    (∀ p ∈ spatialH, -co 4 5 f p =
      -(D 2 (fun q => weight d q * m q 1) p + (-g d 2 p) * (weight d p * m p 1))) := by
  have hc := cov_weight220 d hs m hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [hc 0 0 p hp, hc 1 1 p hp]
    have h := (hmu p hp).2.2
    have hw := mul_inv_cancel₀ (KerRealOddFourCurrent902.weight_pos d p).ne'
    change pairDerivative m 0 p 0 + pairDerivative m 1 p 1 = (weight d p)⁻¹ * co 4 3 f p at h
    calc
      co 4 3 f p = weight d p * ((weight d p)⁻¹ * co 4 3 f p) := by rw [← mul_assoc, hw, one_mul]
      _ = _ := by rw [← h]; ring
  · intro p hp
    rw [hc 1 0 p hp, hc 0 1 p hp]
    have h := (hmu p hp).2.1
    have hw := mul_inv_cancel₀ (KerRealOddFourCurrent902.weight_pos d p).ne'
    change pairDerivative m 1 p 0 - pairDerivative m 0 p 1 = (weight d p)⁻¹ * co 4 2 f p at h
    calc
      co 4 2 f p = weight d p * ((weight d p)⁻¹ * co 4 2 f p) := by rw [← mul_assoc, hw, one_mul]
      _ = _ := by rw [← h]; ring
  · intro p hp
    rw [hc 2 0 p hp]
    have h := congrArg (fun v : PairValue => v 0) (hmu p hp).1
    change pairDerivative m 2 p 0 = (weight d p)⁻¹ * co 4 4 f p at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ (KerRealOddFourCurrent902.weight_pos d p).ne', one_mul]
  · intro p hp
    rw [hc 2 1 p hp]
    have h := congrArg (fun v : PairValue => v 1) (hmu p hp).1
    change pairDerivative m 2 p 1 = (weight d p)⁻¹ * co 4 5 f p at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ (KerRealOddFourCurrent902.weight_pos d p).ne', one_mul]

end KerRealOddSixMagneticRecon220
