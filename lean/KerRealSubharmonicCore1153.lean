import KerRealSubharmonicDifferential1153
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
namespace KerRealSubharmonicCalculus1153
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KerRealOddFourCurrent902 KerRealMagneticSubharmonicJetAlgebra1151
open scoped ContDiff ENNReal Topology

theorem D_cov1153 (F G : SpatialPoint → ℝ) (hF : Smooth F) (hG : Smooth G)
    (i j : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH) :
    D i (fun p => D j F p + G p * F p) z =
      D i (D j F) z + D i G z * F z + G z * D i F z := by
  rw [D_add _ _ (D_smooth F hF j) (hG.mul hF) i z hz,
    D_mul _ _ hG hF i z hz]
  ring

theorem D_recon_add1153 (A F G b c : SpatialPoint → ℝ)
    (hF : Smooth F) (hG : Smooth G) (hb : Smooth b) (hc : Smooth c)
    (j k i : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH)
    (hA : ∀ p ∈ spatialH, A p = (D j F p + b p * F p) + (D k G p + c p * G p)) :
    D i A z = (D i (D j F) z + D i b z * F z + b z * D i F z) +
      (D i (D k G) z + D i c z * G z + c z * D i G z) := by
  rw [D_congr _ _ hA i z hz,
    D_add _ _ ((D_smooth F hF j).add (hb.mul hF))
      ((D_smooth G hG k).add (hc.mul hG)) i z hz,
    D_cov1153 F b hF hb i j z hz, D_cov1153 G c hG hc i k z hz]

theorem D_recon_sub1153 (A F G b c : SpatialPoint → ℝ)
    (hF : Smooth F) (hG : Smooth G) (hb : Smooth b) (hc : Smooth c)
    (j k i : Fin 3) (z : SpatialPoint) (hz : z ∈ spatialH)
    (hA : ∀ p ∈ spatialH, A p = (D j F p + b p * F p) - (D k G p + c p * G p)) :
    D i A z = (D i (D j F) z + D i b z * F z + b z * D i F z) -
      (D i (D k G) z + D i c z * G z + c z * D i G z) := by
  rw [D_congr _ _ hA i z hz,
    D_sub _ _ ((D_smooth F hF j).add (hb.mul hF))
      ((D_smooth G hG k).add (hc.mul hG)) i z hz,
    D_cov1153 F b hF hb i j z hz, D_cov1153 G c hG hc i k z hz]

theorem differential_application1153
    (F G b c e A B C E V : SpatialPoint → ℝ)
    (hF : Smooth F) (hG : Smooth G) (hb : Smooth b) (hc : Smooth c) (he : Smooth e)
    (hA : ∀ p ∈ spatialH, A p = (D 0 F p + b p * F p) + (D 1 G p + c p * G p))
    (hB : ∀ p ∈ spatialH, B p = (D 1 F p + c p * F p) - (D 0 G p + b p * G p))
    (hC : ∀ p ∈ spatialH, C p = D 2 F p + e p * F p)
    (hE : ∀ p ∈ spatialH, E p = -(D 2 G p + e p * G p))
    (hcomm : ∀ p ∈ spatialH, D 0 c p = D 1 b p)
    (hR0 : ∀ p ∈ spatialH, D 0 A p + D 1 B p + D 2 C p - b p*A p - c p*B p - e p*C p = 0)
    (hR1 : ∀ p ∈ spatialH, D 1 A p - D 0 B p - D 2 E p - c p*A p + b p*B p + e p*E p = 0)
    (hV : ∀ p ∈ spatialH, (D 0 b p + D 1 c p + D 2 e p) + V p = 0)
    (hVp : ∀ p ∈ spatialH, 0 ≤ V p)
    (z : SpatialPoint) (hz : z ∈ spatialH) :
    0 ≤ KWCoordinateLaplacian.laplacian
      (fun p => (F ![p.1,p.2.1,p.2.2])^2 + (G ![p.1,p.2.1,p.2.2])^2) (z 0,z 1,z 2) := by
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
    0 0 (V z)
    (D_comm F hF 0 1 z hz) (D_comm G hG 0 1 z hz) (hcomm z hz)
    (hA z hz) (hB z hz) (hC z hz) (hE z hz)
    hA0 hA1 hB0 hB1 hC2 hE2 (hR0 z hz).symm (hR1 z hz).symm
  have hn := hm.2 rfl rfl (hV z hz) (hVp z hz)
  rw [laplacian_D1153 _ ((hF.pow 2).add (hG.pow 2)) z hz,
    second_sum_squares1153 F G hF hG 0 z hz,
    second_sum_squares1153 F G hF hG 1 z hz,
    second_sum_squares1153 F G hF hG 2 z hz]
  convert hn using 1 <;> ring

end KerRealSubharmonicCalculus1153
