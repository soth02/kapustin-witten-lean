/-
Packet 085 lane A: integer-winding ACTUAL covariance.
Generalises the packet 077 mode-one value / W rotation laws from the charge-one
trace law `ModeOneTrace070` to the integer-winding law `KWInteger084.Mode084 m p r`.
The phase angle inside `UH076` stays the ORIGINAL longitude `φ`; the winding index
sits only in the scalar phase `cos (m φ) , sin (m φ)`.
-/
import ActualRotation077
import IntegerData084

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWIntPhys085

open KWRegularityImports KWValueCarrier KWAngularOperator KWSingular035 KWSingular035B KWFull042
open KWDensity055 KWPole065 KWActual070 KWInterface073 KWPhysDeriv
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWPhysPolar KWAngularCarrier
open KWPole066 KWGlobal067
open Metric Set Finset
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical
open KWDeriv075 KWAssembly075 KWRot076 KWModeRot076 KWActualRot076
open KWActualRot077
open KWInteger084

/-! ## 0. The two meridian real coefficient vectors of an actual pair -/

/-- The 24 real coefficients of the FIRST field of the pair at the meridian point. -/
def uMer085 (p : Pair084) (r h : ℝ) : Fin 24 → ℝ := re066 (X070 p.1 p.2 r (meridian070 h))

/-- The 24 real coefficients of the SECOND field of the pair at the meridian point. -/
def vMer085 (p : Pair084) (r h : ℝ) : Fin 24 → ℝ := im066 (X070 p.1 p.2 r (meridian070 h))

/-! ## 1. A generic real phase pair under `UH076` -/

theorem UH076_pairC085 (φ c s : ℝ) (u v : Fin 24 → ℝ) :
    UH076 φ (c • lift073 u + (-s) • lift073 v)
      = lift073 (fun j => c * U065 φ u j - s * U065 φ v j) := by
  rw [KWLaneA076.UH076_add, KWLaneA076.UH076_smul, KWLaneA076.UH076_smul,
    UH076_lift073, UH076_lift073, ← lift073_smul, ← lift073_smul, ← lift073_add]
  refine lift073_ext (fun j => ?_)
  ring

theorem UH076_pairD085 (φ c s : ℝ) (u v : Fin 24 → ℝ) :
    UH076 φ (s • lift073 u + c • lift073 v)
      = lift073 (fun j => s * U065 φ u j + c * U065 φ v j) := by
  rw [KWLaneA076.UH076_add, KWLaneA076.UH076_smul, KWLaneA076.UH076_smul,
    UH076_lift073, UH076_lift073, ← lift073_smul, ← lift073_smul, ← lift073_add]

/-! ## 2. The rotated real coefficients at integer winding -/

theorem coeff085_R (p : Pair084) (r : ℝ) (m : ℤ) (hm : Mode084 m p r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (j : Fin 24) :
    sliceCoefficient p.1 (fun i => r * rot070 φ (meridian070 h) i) (slot070 j)
      = Real.cos ((m : ℝ) * φ) * U065 φ (uMer085 p r h) j
        - Real.sin ((m : ℝ) * φ) * U065 φ (vMer085 p r h) j := by
  have hEq : X070 p.1 p.2 r (rot070 φ (meridian070 h)) j
      = Xi084 m φ (X070 p.1 p.2 r (meridian070 h)) j :=
    congrFun (hm (meridian070 h) (KWDeriv075.meridian_unit hh0 hh1) (by simpa using hh0) φ) j
  have hre : (X070 p.1 p.2 r (rot070 φ (meridian070 h)) j).re
      = sliceCoefficient p.1 (fun i => r * rot070 φ (meridian070 h) i) (slot070 j) := by
    rw [X070_apply]; simp
  rw [← hre, hEq]
  simp only [Xi084, uMer085, vMer085, Uc066, complexify066, Phase066_eq066,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

theorem coeff085_I (p : Pair084) (r : ℝ) (m : ℤ) (hm : Mode084 m p r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) (j : Fin 24) :
    sliceCoefficient p.2 (fun i => r * rot070 φ (meridian070 h) i) (slot070 j)
      = Real.sin ((m : ℝ) * φ) * U065 φ (uMer085 p r h) j
        + Real.cos ((m : ℝ) * φ) * U065 φ (vMer085 p r h) j := by
  have hEq : X070 p.1 p.2 r (rot070 φ (meridian070 h)) j
      = Xi084 m φ (X070 p.1 p.2 r (meridian070 h)) j :=
    congrFun (hm (meridian070 h) (KWDeriv075.meridian_unit hh0 hh1) (by simpa using hh0) φ) j
  have him : (X070 p.1 p.2 r (rot070 φ (meridian070 h)) j).im
      = sliceCoefficient p.2 (fun i => r * rot070 φ (meridian070 h) i) (slot070 j) := by
    rw [X070_apply]; simp
  rw [← him, hEq]
  simp only [Xi084, uMer085, vMer085, Uc066, complexify066, Phase066_eq066,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-! ## 3. The two ACTUAL meridian values -/

theorem valueR_omega085 (p : Pair084) (r : ℝ) (m : ℤ) (hm : Mode084 m p r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    valueOutput p.1 r (omega075 hh0 hh1) = lift073 (uMer085 p r h) := by
  rw [← w076_at_zero hh0 hh1, actual_value076 p.1 r hh0 hh1 0]
  refine lift073_ext (fun j => ?_)
  rw [coeff085_R p r m hm hh0 hh1 0 j]
  simp [U065]

theorem valueI_omega085 (p : Pair084) (r : ℝ) (m : ℤ) (hm : Mode084 m p r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) :
    valueOutput p.2 r (omega075 hh0 hh1) = lift073 (vMer085 p r h) := by
  rw [← w076_at_zero hh0 hh1, actual_value076 p.2 r hh0 hh1 0]
  refine lift073_ext (fun j => ?_)
  rw [coeff085_I p r m hm hh0 hh1 0 j]
  simp [U065]

/-! ## 4. TARGET 1/2 : the ACTUAL value covariance at integer winding -/

/-- **Integer-winding actual value law, first field.** -/
theorem valueR_cov085 (p : Pair084) (r : ℝ) (m : ℤ) (hm : Mode084 m p r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    valueOutput p.1 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.cos ((m : ℝ) * φ) • valueOutput p.1 r (omega075 hh0 hh1)
          + (-Real.sin ((m : ℝ) * φ)) • valueOutput p.2 r (omega075 hh0 hh1)) := by
  rw [valueR_omega085 p r m hm hh0 hh1, valueI_omega085 p r m hm hh0 hh1,
    UH076_pairC085, actual_value076 p.1 r hh0 hh1 φ]
  exact lift073_ext (fun j => coeff085_R p r m hm hh0 hh1 φ j)

/-- **Integer-winding actual value law, second field.** -/
theorem valueI_cov085 (p : Pair084) (r : ℝ) (m : ℤ) (hm : Mode084 m p r)
    {h : ℝ} (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ) :
    valueOutput p.2 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.sin ((m : ℝ) * φ) • valueOutput p.1 r (omega075 hh0 hh1)
          + Real.cos ((m : ℝ) * φ) • valueOutput p.2 r (omega075 hh0 hh1)) := by
  rw [valueR_omega085 p r m hm hh0 hh1, valueI_omega085 p r m hm hh0 hh1,
    UH076_pairD085, actual_value076 p.2 r hh0 hh1 φ]
  exact lift073_ext (fun j => coeff085_I p r m hm hh0 hh1 φ j)

/-! ## 5. TARGET 3/4 : the ACTUAL `W075` covariance at integer winding,
conditional on the winding-`m` tangential rotation law only. -/

section WLaw

variable {h : ℝ}

/-- **Integer-winding actual `W075` law, first field**, conditional on the tangential
rotation law at winding `m`.  The `M` and `R042` covariances are discharged from the
accepted 077 lanes (they carry no winding index). -/
theorem W_cov085_R (p : Pair084) (r : ℝ) (m : ℤ) (hm : Mode084 m p r)
    (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ)
    (hT : tangentialTerm (angularOutput p.1 r (w076 hh0 hh1 φ))
        = UH076 φ (Real.cos ((m : ℝ) * φ)
              • tangentialTerm (angularOutput p.1 r (omega075 hh0 hh1))
            + (-Real.sin ((m : ℝ) * φ))
              • tangentialTerm (angularOutput p.2 r (omega075 hh0 hh1)))) :
    W075 p.1 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.cos ((m : ℝ) * φ) • W075 p.1 r (omega075 hh0 hh1)
          + (-Real.sin ((m : ℝ) * φ)) • W075 p.2 r (omega075 hh0 hh1)) := by
  rw [W075_at_w076, hT, valueR_cov085 p r m hm hh0 hh1 φ,
    KWLaneA077.M_cov077 h φ, KWLaneB077.R042_cov077 h φ,
    W075_at_omega075 p.1 r hh0 hh1, W075_at_omega075 p.2 r hh0 hh1]
  simp only [KWLaneA076.UH076_add, KWLaneA076.UH076_smul, M_add077, M_smul077,
    R042_add077, R042_smul077, smul_add, smul_smul, mul_comm]
  abel

/-- **Integer-winding actual `W075` law, second field**, conditional on the tangential
rotation law at winding `m`. -/
theorem W_cov085_I (p : Pair084) (r : ℝ) (m : ℤ) (hm : Mode084 m p r)
    (hh0 : 0 < h) (hh1 : h < 1) (φ : ℝ)
    (hT : tangentialTerm (angularOutput p.2 r (w076 hh0 hh1 φ))
        = UH076 φ (Real.sin ((m : ℝ) * φ)
              • tangentialTerm (angularOutput p.1 r (omega075 hh0 hh1))
            + Real.cos ((m : ℝ) * φ)
              • tangentialTerm (angularOutput p.2 r (omega075 hh0 hh1)))) :
    W075 p.2 r (w076 hh0 hh1 φ)
      = UH076 φ (Real.sin ((m : ℝ) * φ) • W075 p.1 r (omega075 hh0 hh1)
          + Real.cos ((m : ℝ) * φ) • W075 p.2 r (omega075 hh0 hh1)) := by
  rw [W075_at_w076, hT, valueI_cov085 p r m hm hh0 hh1 φ,
    KWLaneA077.M_cov077 h φ, KWLaneB077.R042_cov077 h φ,
    W075_at_omega075 p.1 r hh0 hh1, W075_at_omega075 p.2 r hh0 hh1]
  simp only [KWLaneA076.UH076_add, KWLaneA076.UH076_smul, M_add077, M_smul077,
    R042_add077, R042_smul077, smul_add, smul_smul, mul_comm]
  abel

end WLaw

end KWIntPhys085
