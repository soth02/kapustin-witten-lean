import KerRealSubharmonicCore1153

set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealMagneticSourceSubharmonic214
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KerRealSubharmonicCalculus1153 KerRealMagneticSubharmonicJetAlgebra1151
set_option maxHeartbeats 800000

theorem magnetic_source_subharmonic214
    (F G b c e A B C E S : SpatialPoint → ℝ)
    (hF : KerRealSubharmonicCalculus1153.Smooth F)
    (hG : KerRealSubharmonicCalculus1153.Smooth G)
    (hb : KerRealSubharmonicCalculus1153.Smooth b)
    (hc : KerRealSubharmonicCalculus1153.Smooth c)
    (he : KerRealSubharmonicCalculus1153.Smooth e)
    (hA : ∀ p ∈ spatialH, A p =
      (KerRealSubharmonicCalculus1153.D 0 F p + b p * F p) +
        (KerRealSubharmonicCalculus1153.D 1 G p + c p * G p))
    (hB : ∀ p ∈ spatialH, B p =
      (KerRealSubharmonicCalculus1153.D 1 F p + c p * F p) -
        (KerRealSubharmonicCalculus1153.D 0 G p + b p * G p))
    (hC : ∀ p ∈ spatialH, C p = KerRealSubharmonicCalculus1153.D 2 F p + e p * F p)
    (hE : ∀ p ∈ spatialH, E p = -(KerRealSubharmonicCalculus1153.D 2 G p + e p * G p))
    (hcomm : ∀ p ∈ spatialH,
      KerRealSubharmonicCalculus1153.D 0 c p = KerRealSubharmonicCalculus1153.D 1 b p)
    (z : SpatialPoint) (hz : z ∈ spatialH)
    (hR0 : KerRealSubharmonicCalculus1153.D 0 A z + KerRealSubharmonicCalculus1153.D 1 B z +
      KerRealSubharmonicCalculus1153.D 2 C z - b z * A z - c z * B z - e z * C z = S z * F z)
    (hR1 : KerRealSubharmonicCalculus1153.D 1 A z - KerRealSubharmonicCalculus1153.D 0 B z -
      KerRealSubharmonicCalculus1153.D 2 E z - c z * A z + b z * B z + e z * E z = S z * G z)
    (hS : KerRealSubharmonicCalculus1153.D 0 b z + KerRealSubharmonicCalculus1153.D 1 c z +
      KerRealSubharmonicCalculus1153.D 2 e z ≤ S z) :
    0 ≤ KWCoordinateLaplacian.laplacian
      (fun p => (F ![p.1, p.2.1, p.2.2])^2 + (G ![p.1, p.2.1, p.2.2])^2) (z 0, z 1, z 2) := by
  have hA0 := D_recon_add1153 A F G b c hF hG hb hc 0 1 0 z hz hA
  have hA1 := D_recon_add1153 A F G b c hF hG hb hc 0 1 1 z hz hA
  have hB0 := D_recon_sub1153 B F G c b hF hG hc hb 1 0 0 z hz hB
  have hB1 := D_recon_sub1153 B F G c b hF hG hc hb 1 0 1 z hz hB
  have hC2 : D 2 C z = D 2 (D 2 F) z + D 2 e z * F z + e z * D 2 F z := by
    rw [D_congr _ _ hC 2 z hz, D_cov1153 F e hF he 2 2 z hz]
  have hE2 : D 2 E z = -(D 2 (D 2 G) z + D 2 e z * G z + e z * D 2 G z) := by
    rw [D_congr _ _ hE 2 z hz, D_neg, D_cov1153 G e hG he 2 2 z hz]
  have hm := magnetic_completion_of_squares1151
    (F z) (G z)
    (D 0 F z) (D 1 F z) (D 2 F z) (D 0 G z) (D 1 G z) (D 2 G z)
    (D 0 (D 0 F) z) (D 0 (D 1 F) z) (D 1 (D 0 F) z) (D 1 (D 1 F) z) (D 2 (D 2 F) z)
    (D 0 (D 0 G) z) (D 0 (D 1 G) z) (D 1 (D 0 G) z) (D 1 (D 1 G) z) (D 2 (D 2 G) z)
    (b z) (c z) (e z)
    (D 0 b z) (D 0 c z) (D 1 b z) (D 1 c z) (D 2 e z)
    (A z) (B z) (C z) (E z)
    (D 0 A z) (D 1 A z) (D 0 B z) (D 1 B z) (D 2 C z) (D 2 E z)
    (S z * F z) (S z * G z) 0
    (D_comm F hF 0 1 z hz) (D_comm G hG 0 1 z hz) (hcomm z hz)
    (hA z hz) (hB z hz) (hC z hz) (hE z hz)
    hA0 hA1 hB0 hB1 hC2 hE2 hR0.symm hR1.symm
  have hid := hm.1
  have hp : 0 ≤ (S z - (D 0 b z + D 1 c z + D 2 e z)) * ((F z)^2 + (G z)^2) :=
    mul_nonneg (sub_nonneg.mpr hS) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hepos : 0 ≤ (e z)^2 * ((F z)^2 + (G z)^2) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [laplacian_D1153 _ ((hF.pow 2).add (hG.pow 2)) z hz,
    second_sum_squares1153 F G hF hG 0 z hz,
    second_sum_squares1153 F G hF hG 1 z hz,
    second_sum_squares1153 F G hF hG 2 z hz]
  nlinarith only [hid, hp, hepos,
    sq_nonneg (D 0 F z + c z * G z), sq_nonneg (D 0 G z - c z * F z),
    sq_nonneg (D 1 F z - b z * G z), sq_nonneg (D 1 G z + b z * F z),
    sq_nonneg (D 2 F z), sq_nonneg (D 2 G z)]

end KerRealMagneticSourceSubharmonic214
