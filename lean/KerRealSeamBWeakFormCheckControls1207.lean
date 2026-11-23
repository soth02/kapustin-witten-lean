import KerRealSeamBWeakFormLimit1204
import KerRealSeamBPortContract1183
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace KerRealSeamBWeakFormCheck1204
open MeasureTheory Set Filter
open scoped Topology
open KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KerRealSeamBWeakFormLimit1204
open KerRealSeamBSectionPair1189 (primR primI Fibre1172ii)
open KerRealSeamBTruncatedPrimitives1192 (truncR truncI)
open KerRealSeamAFibreFromBound1191 (Bound1172i)
open KerRealSeamAHardyFromEnergy1191 (Hardy1172)

theorem contract_match1204 : U1eStmt1204 ↔ KerRealSeamBPort1183.U1e_stmt := Iff.rfl
theorem weakAt_match1204 : WeakAt = KerRealSeamBPort1183.WeakAt := rfl
theorem dW_match1204 : dW = KerRealSeamBPort1183.dW := rfl
theorem dX_match1204 : dX = KerRealSeamBPort1183.dX := rfl
theorem contract_holds1204 : KerRealSeamBPort1183.U1e_stmt := seamB_weakFormLimit1204

theorem positive_application1204 (f : Field) (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH)
    (hB : Bound1172i f) (hF : Fibre1172ii f) (hH : Hardy1172 f)
    (heps : ∀ ε y : ℝ, 0 < ε → ε ≤ y → ∀ φ : (Fin 2 → ℝ) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      WeakAt (truncR f ε y) (truncI f ε y)
        (fun q => co 2 0 f (![q 0, q 1, y] : SpatialPoint) - co 2 0 f (![q 0, q 1, ε] : SpatialPoint))
        (fun q => co 2 1 f (![q 0, q 1, y] : SpatialPoint) - co 2 1 f (![q 0, q 1, ε] : SpatialPoint)) φ)
    (y : ℝ) (hy : 0 < y) (φ : (Fin 2 → ℝ) → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφs : HasCompactSupport φ) :
      WeakAt (primR f y) (primI f y)
        (fun q => co 2 0 f (![q 0, q 1, y] : SpatialPoint))
        (fun q => co 2 1 f (![q 0, q 1, y] : SpatialPoint)) φ := by
  exact @seamB_weakFormLimit1204 f hf hB hF hH heps y hy φ hφ hφs

theorem zero_joint1204 :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (0 : Field) spatialH ∧
      Bound1172i (0 : Field) ∧ Fibre1172ii (0 : Field) ∧ Hardy1172 (0 : Field) :=
  ⟨contDiffOn_const, KerRealSeamBPort1183.bound1172i_zero,
    KerRealSeamBPort1183.fibre1172ii_zero, KerRealSeamBPort1183.hardy1172_zero⟩

theorem zero_epsilonForm1204 :
    ∀ ε y : ℝ, 0 < ε → ε ≤ y → ∀ φ : (Fin 2 → ℝ) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      WeakAt (truncR (0 : Field) ε y) (truncI (0 : Field) ε y)
        (fun q => co 2 0 (0 : Field) (![q 0, q 1, y] : SpatialPoint) - co 2 0 (0 : Field) (![q 0, q 1, ε] : SpatialPoint))
        (fun q => co 2 1 (0 : Field) (![q 0, q 1, y] : SpatialPoint) - co 2 1 (0 : Field) (![q 0, q 1, ε] : SpatialPoint)) φ := by
  intro ε y _ _ φ _ _
  simp [WeakAt, truncR, truncI, co]

theorem zero_consumer1204 (y : ℝ) (hy : 0 < y) (φ : (Fin 2 → ℝ) → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφs : HasCompactSupport φ) :
    WeakAt (primR (0 : Field) y) (primI (0 : Field) y)
      (fun q => co 2 0 (0 : Field) (![q 0, q 1, y] : SpatialPoint))
      (fun q => co 2 1 (0 : Field) (![q 0, q 1, y] : SpatialPoint)) φ :=
  @seamB_weakFormLimit1204 0 zero_joint1204.1 zero_joint1204.2.1
    zero_joint1204.2.2.1 zero_joint1204.2.2.2 zero_epsilonForm1204 y hy φ hφ hφs

theorem upper_endpoint1204 (f : Field) (y : ℝ) (q : Fin 2 → ℝ) :
    truncR f y y q = 0 ∧ truncI f y y q = 0 := by
  simp [truncR, truncI]
theorem bottom_excluded1204 : ¬ (0 : ℝ) < 0 := by norm_num
theorem first_coordinate1204 (q : Fin 2 → ℝ) :
    dX (fun p => p 0) q = 1 ∧ dW (fun p => p 0) q = 0 := by
  have hd : fderiv ℝ (fun p : Fin 2 → ℝ => p 0) q =
      (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ).fderiv
  simp only [dX, dW, hd]
  constructor <;> rfl
theorem second_coordinate1204 (q : Fin 2 → ℝ) :
    dX (fun p => p 1) q = 0 ∧ dW (fun p => p 1) q = 1 := by
  have hd : fderiv ℝ (fun p : Fin 2 → ℝ => p 1) q =
      (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).fderiv
  simp only [dX, dW, hd]
  constructor <;> rfl
theorem majorant_member1204 : ∀ q : Fin 2 → ℝ, |(0 : ℝ)| ≤ 0 ∧ |(0 : ℝ)| ≤ 0 := by
  intro q; norm_num
theorem majorant_nonmember1204 : ¬ (∀ q : Fin 2 → ℝ, |(1 : ℝ)| ≤ 0 ∧ |(0 : ℝ)| ≤ 0) := by
  intro h
  have := (h 0).1
  norm_num at this
end KerRealSeamBWeakFormCheck1204
