/-
Packet 077 parent assembly.

`ActualRotation076` left exactly two open hypotheses in
`conditional_rotated_density076_final`: the two `W` rotation laws.  This module
discharges them from three proved suppliers -- the literal `M` covariance (lane a),
the literal `R042` covariance (lane b) and the actual two-field tangential rotation
(lane c) -- together with the accepted actual value rotation and the operator /
`UH076` linearity proved below.  The result is the frozen primary target: the
every-longitude actual physical density identity, with no supplier assumption left.
-/
import ActualRotation076
import RotatedChain076
import RowsInterface074
import SingularRotation077
import RegularRotation077
import TangentialRotation077

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWActualRot077

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWSingular035B KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWPole066 KWGlobal067
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

open KWDeriv075 KWAssembly075 KWLaneA075 KWLaneB075 KWLaneC075 KWRot076 KWModeRot076 KWActualRot076

/-! ## 1. Linearity of the two potential blocks in the value argument -/

theorem M_add077 (n : E3) (x y : ValueVec) : M n (x + y) = M n x + M n y := by
  simp only [KWSingular035B.M_affine, KWSingular035.Mc, KWSingular035.M0, KWSingular035.M1,
    KWAngularOperator.lieAct_add, KWAngularOperator.formAct_add, smul_add]
  abel

theorem M_smul077 (n : E3) (c : ℝ) (x : ValueVec) : M n (c • x) = c • M n x := by
  simp only [KWSingular035B.M_affine, KWSingular035.Mc, KWSingular035.M0, KWSingular035.M1,
    KWAngularOperator.lieAct_smul, KWAngularOperator.formAct_smul, smul_add]
  rw [smul_comm (n 0) c (formAct (N 1) (lieAct ![0, 1, 0] x)),
    smul_comm (n 0) c (formAct (N 2) (lieAct ![0, 0, 1] x)),
    smul_comm (n 1) c (formAct (N 1) (lieAct ![0, 0, 1] x)),
    smul_comm (n 1) c (formAct (N 2) (lieAct ![0, -1, 0] x))]

theorem R042_add077 (n : E3) (x y : ValueVec) : R042 n (x + y) = R042 n x + R042 n y := by
  simp only [KWFull042.R042_expand, KWFull042.L042,
    KWAngularOperator.lieAct_add, KWAngularOperator.formAct_add, smul_add]
  abel

theorem R042_smul077 (n : E3) (c : ℝ) (x : ValueVec) : R042 n (c • x) = c • R042 n x := by
  simp only [KWFull042.R042_expand, KWFull042.L042,
    KWAngularOperator.lieAct_smul, KWAngularOperator.formAct_smul, smul_add, smul_sub]
  rw [smul_comm (n 1) c (formAct (K 0) (lieAct ![1, 0, 0] x)),
    smul_comm (n 0) c (formAct (K 1) (lieAct ![1, 0, 0] x)),
    smul_comm (n 2) c (formAct (N 0) (lieAct ![1, 0, 0] x))]

/-! ## 2. The literal physical vector at the two points -/

theorem W075_at_w076 (v : SliceCorrection) (r : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    W075 v r (w076 hh0 hh1 φ)
      = tangentialTerm (angularOutput v r (w076 hh0 hh1 φ))
        + h⁻¹ • M (nrot076 h φ) (valueOutput v r (w076 hh0 hh1 φ))
        + R042 (nrot076 h φ) (valueOutput v r (w076 hh0 hh1 φ)) := by
  simp only [W075, KWSingular035.S]
  rw [w076_two, w076_coe]

theorem W075_at_omega075 (v : SliceCorrection) (r : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    W075 v r (omega075 hh0 hh1)
      = tangentialTerm (angularOutput v r (omega075 hh0 hh1))
        + h⁻¹ • M (n073 h (s075 h)) (valueOutput v r (omega075 hh0 hh1))
        + R042 (n073 h (s075 h)) (valueOutput v r (omega075 hh0 hh1)) := by
  simp only [W075, KWSingular035.S]
  rw [omega075_two, omega075_coe]

/-! ## 3. The actual values at the meridian point -/

theorem valueR_omega075 (vR vI : SliceCorrection) (r : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    valueOutput vR r (omega075 hh0 hh1) = lift073 (u067 (traceProfile070 vR vI r) h) := by
  rw [actual_value075 vR r hh0 hh1]
  exact lift073_ext (fun j => (u067_eq075 vR vI r h j).symm)

theorem valueI_omega075 (vR vI : SliceCorrection) (r : ℝ) {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    valueOutput vI r (omega075 hh0 hh1) = lift073 (v067 (traceProfile070 vR vI r) h) := by
  rw [actual_value075 vI r hh0 hh1]
  exact lift073_ext (fun j => (v067_eq075 vR vI r h j).symm)

/-- The actual value rotation law, written on the two MERIDIAN values. -/
theorem valueR_cov077 (vR vI : SliceCorrection) (r : ℝ) (hm : ModeOneTrace070 vR vI r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    valueOutput vR r (w076 hh0 hh1 φ)
      = UH076 φ (Real.cos φ • valueOutput vR r (omega075 hh0 hh1)
          + (-Real.sin φ) • valueOutput vI r (omega075 hh0 hh1)) := by
  rw [valueR_omega075 vR vI r hh0 hh1, valueI_omega075 vR vI r hh0 hh1,
    UH076_pair_uPhi076]
  exact rotated_value076_R vR vI r hm hh0 hh1 φ

theorem valueI_cov077 (vR vI : SliceCorrection) (r : ℝ) (hm : ModeOneTrace070 vR vI r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    valueOutput vI r (w076 hh0 hh1 φ)
      = UH076 φ (Real.sin φ • valueOutput vR r (omega075 hh0 hh1)
          + Real.cos φ • valueOutput vI r (omega075 hh0 hh1)) := by
  rw [valueR_omega075 vR vI r hh0 hh1, valueI_omega075 vR vI r hh0 hh1,
    UH076_pair_vPhi076]
  exact rotated_value076_I vR vI r hm hh0 hh1 φ


/-! ## 4. The two `W` rotation laws, from the three lane suppliers -/

section Suppliers

variable {h : ℝ}

theorem W_cov077_R (vR vI : SliceCorrection) (r : ℝ) (hm : ModeOneTrace070 vR vI r)
    (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ)
    (hMcov : ∀ x : ValueVec, M (nrot076 h φ) (UH076 φ x) = UH076 φ (M (n073 h (s075 h)) x))
    (hRcov : ∀ x : ValueVec, R042 (nrot076 h φ) (UH076 φ x) = UH076 φ (R042 (n073 h (s075 h)) x))
    (hT : tangentialTerm (angularOutput vR r (w076 hh0 hh1 φ))
        = UH076 φ (Real.cos φ • tangentialTerm (angularOutput vR r (omega075 hh0 hh1))
            + (-Real.sin φ) • tangentialTerm (angularOutput vI r (omega075 hh0 hh1)))) :
    W075 vR r (w076 hh0 hh1 φ)
      = UH076 φ (Real.cos φ • W075 vR r (omega075 hh0 hh1)
          + (-Real.sin φ) • W075 vI r (omega075 hh0 hh1)) := by
  rw [W075_at_w076, hT, valueR_cov077 vR vI r hm hh0 hh1 φ, hMcov, hRcov,
    W075_at_omega075 vR r hh0 hh1, W075_at_omega075 vI r hh0 hh1]
  simp only [KWLaneA076.UH076_add, KWLaneA076.UH076_smul, M_add077, M_smul077,
    R042_add077, R042_smul077, smul_add, smul_smul, mul_comm]
  abel

theorem W_cov077_I (vR vI : SliceCorrection) (r : ℝ) (hm : ModeOneTrace070 vR vI r)
    (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ)
    (hMcov : ∀ x : ValueVec, M (nrot076 h φ) (UH076 φ x) = UH076 φ (M (n073 h (s075 h)) x))
    (hRcov : ∀ x : ValueVec, R042 (nrot076 h φ) (UH076 φ x) = UH076 φ (R042 (n073 h (s075 h)) x))
    (hT : tangentialTerm (angularOutput vI r (w076 hh0 hh1 φ))
        = UH076 φ (Real.sin φ • tangentialTerm (angularOutput vR r (omega075 hh0 hh1))
            + Real.cos φ • tangentialTerm (angularOutput vI r (omega075 hh0 hh1)))) :
    W075 vI r (w076 hh0 hh1 φ)
      = UH076 φ (Real.sin φ • W075 vR r (omega075 hh0 hh1)
          + Real.cos φ • W075 vI r (omega075 hh0 hh1)) := by
  rw [W075_at_w076, hT, valueI_cov077 vR vI r hm hh0 hh1 φ, hMcov, hRcov,
    W075_at_omega075 vR r hh0 hh1, W075_at_omega075 vI r hh0 hh1]
  simp only [KWLaneA076.UH076_add, KWLaneA076.UH076_smul, M_add077, M_smul077,
    R042_add077, R042_smul077, smul_add, smul_smul, mul_comm]
  abel

/-! ## 5. The two meridian vectors are the accepted 073 vectors -/

theorem W075_omega_eq_WR073 (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (r : ℝ) (hm : ModeOneTrace070 vR vI r) (hh0 : 0 < h) (hh1 : h < 1) :
    W075 vR r (omega075 hh0 hh1)
      = WR073 h (s075 h) (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h)
          (ud067 (traceProfile070 vR vI r) h) := by
  have hB := mode_derivative075 vR vI r hm hh0 hh1
  refine W075_eq_WR073 vR r hh0 hh1 _ _ _ ?_ ?_ ?_ (valueR_omega075 vR vI r hh0 hh1)
  · intro j
    rw [(meridian_angularDeriv075 (KWActualMeridian075.smooth_coeff075 vR hR j) hh0 hh1 r).1,
      ud067_eq075 vR vI r h j]
  · intro j
    rw [azimuth_angularDeriv075 (KWActualMeridian075.smooth_coeff075 vR hR j) hh0 hh1 r]
    congr 1
    exact (hB.1 j).deriv
  · intro j
    rw [(meridian_angularDeriv075 (KWActualMeridian075.smooth_coeff075 vR hR j) hh0 hh1 r).2,
      ud067_eq075 vR vI r h j]

theorem W075_omega_eq_WI073 (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (r : ℝ) (hm : ModeOneTrace070 vR vI r) (hh0 : 0 < h) (hh1 : h < 1) :
    W075 vI r (omega075 hh0 hh1)
      = WI073 h (s075 h) (u067 (traceProfile070 vR vI r) h) (v067 (traceProfile070 vR vI r) h)
          (vd067 (traceProfile070 vR vI r) h) := by
  have hB := mode_derivative075 vR vI r hm hh0 hh1
  refine W075_eq_WI073 vI r hh0 hh1 _ _ _ ?_ ?_ ?_ (valueI_omega075 vR vI r hh0 hh1)
  · intro j
    rw [(meridian_angularDeriv075 (KWActualMeridian075.smooth_coeff075 vI hI j) hh0 hh1 r).1,
      vd067_eq075 vR vI r h j]
  · intro j
    rw [azimuth_angularDeriv075 (KWActualMeridian075.smooth_coeff075 vI hI j) hh0 hh1 r]
    congr 1
    exact (hB.2 j).deriv
  · intro j
    rw [(meridian_angularDeriv075 (KWActualMeridian075.smooth_coeff075 vI hI j) hh0 hh1 r).2,
      vd067_eq075 vR vI r h j]

/-! ## 6. The conditional every-longitude identity on the ACTUAL fields -/

theorem conditional_actual_rotated_density077
    (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (r : ℝ) (hm : ModeOneTrace070 vR vI r) (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ)
    (hMcov : ∀ x : ValueVec, M (nrot076 h φ) (UH076 φ x) = UH076 φ (M (n073 h (s075 h)) x))
    (hRcov : ∀ x : ValueVec, R042 (nrot076 h φ) (UH076 φ x) = UH076 φ (R042 (n073 h (s075 h)) x))
    (hTR : tangentialTerm (angularOutput vR r (w076 hh0 hh1 φ))
        = UH076 φ (Real.cos φ • tangentialTerm (angularOutput vR r (omega075 hh0 hh1))
            + (-Real.sin φ) • tangentialTerm (angularOutput vI r (omega075 hh0 hh1))))
    (hTI : tangentialTerm (angularOutput vI r (w076 hh0 hh1 φ))
        = UH076 φ (Real.sin φ • tangentialTerm (angularOutput vR r (omega075 hh0 hh1))
            + Real.cos φ • tangentialTerm (angularOutput vI r (omega075 hh0 hh1)))) :
    E075 vR r (w076 hh0 hh1 φ) + E075 vI r (w076 hh0 hh1 φ)
      = KWGlobal067.density067 (traceProfile070 vR vI r) h := by
  have hWR := W_cov077_R vR vI r hm hh0 hh1 φ hMcov hRcov hTR
  have hWI := W_cov077_I vR vI r hm hh0 hh1 φ hMcov hRcov hTI
  rw [W075_omega_eq_WR073 vR vI hR hI r hm hh0 hh1,
    W075_omega_eq_WI073 vR vI hR hI r hm hh0 hh1] at hWR hWI
  rw [conditional_rotated_density076_final vR vI r hm hh0 hh1 φ _ _ hWR hWI]
  exact (density067_eq_meridian073 vR vI r hh0 hh1).symm

/-! ## 7. The frozen primary target

Every supplier hypothesis is discharged: lane a's literal `M` covariance, lane b's
literal `R042` covariance and lane c's actual two-field tangential rotation.  No
covariance, tangent, derivative, isometry, density or sign assumption remains. -/

/-- **Packet 077 primary target.**  For two actual core slices sampled at one common
positive radius whose complexified angular trace obeys the disclosed positive charge-one
rotation law, the SUM of the two literal physical Hilbert densities at the rotated sphere
point `w076 hh0 hh1 φ` -- ANY interior height `0 < h < 1` and ANY longitude `φ` -- equals
the accepted profile density `density067` of the actual trace profile at `h`. -/
theorem actual_rotated_meridian_density077
    (vR vI : SliceCorrection) (hR : SliceCore vR) (hI : SliceCore vI)
    (r : ℝ) (hr : 0 < r) (hm : ModeOneTrace070 vR vI r)
    (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    E075 vR r (w076 hh0 hh1 φ) + E075 vI r (w076 hh0 hh1 φ)
      = KWGlobal067.density067 (traceProfile070 vR vI r) h :=
  conditional_actual_rotated_density077 vR vI hR hI r hm hh0 hh1 φ
    (fun x => KWLaneA077.M_cov077 h φ x)
    (fun x => KWLaneB077.R042_cov077 h φ x)
    (KWLaneC077.T_cov077_R vR vI hR hI r hm hh0 hh1 φ)
    (KWLaneC077.T_cov077_I vR vI hR hI r hm hh0 hh1 φ)

end Suppliers

end KWActualRot077
