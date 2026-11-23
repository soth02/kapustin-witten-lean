import LeibSmul359
import Algebra349
import E3HExt146

set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace KWLeibAction364
open KWSeamm280 KWSzaHtail258 KWPairPrincipal314 KWPairPotential330
open KWStaticKWAlgebra KWA3StaticSlices KWA3StaticTimeSplit KWPrincipalSymbol

theorem reSlots_smul_real (c : ℝ) (z : CValue) :
    reSlots ((c : ℂ) • z) = c • reSlots z := by
  funext r k
  simp [reSlots, PiLp.smul_apply, smul_eq_mul, Complex.mul_re]

theorem imSlots_smul_real (c : ℝ) (z : CValue) :
    imSlots ((c : ℂ) • z) = c • imSlots z := by
  funext r k
  simp [imSlots, PiLp.smul_apply, smul_eq_mul, Complex.mul_im]

theorem complexify_smul_real (c : ℝ) (a b : Fin 8 → Vec) :
    complexify (c • a) (c • b) = (c : ℂ) • complexify a b := by
  apply PiLp.ext
  intro rk
  simp [complexify, PiLp.smul_apply, smul_eq_mul, mul_add, mul_left_comm]

theorem valA_smul (c : ℝ) (a : Fin 8 → Vec) :
    valA (c • a) = c • valA a := rfl

theorem valB_smul (c : ℝ) (a : Fin 8 → Vec) :
    valB (c • a) = c • valB a := rfl

theorem potential_smul_real (d : KWTargetApproximation.Data) (x : X3)
    (c : ℝ) (z : CValue) :
    potential d x ((c : ℂ) • z) = (c : ℂ) • potential d x z := by
  rw [literal_formula, literal_formula, reSlots_smul_real, imSlots_smul_real,
    valA_smul, valB_smul, valA_smul, valB_smul]
  have hrows (a b : Fields) :
      orderedRows ((staticSliceBackground d).1 x) ((staticSliceBackground d).2 x)
        (c • a) (c • b) 0 0 =
      c • orderedRows ((staticSliceBackground d).1 x) ((staticSliceBackground d).2 x)
        a b 0 0 := by
    simpa only [smul_zero] using KWE3HExt146.orderedRows_smul
      ((staticSliceBackground d).1 x) ((staticSliceBackground d).2 x) a b 0 0 c
  rw [hrows, hrows, KWE3HExt146.normalize_smul, KWE3HExt146.normalize_smul,
    complexify_smul_real]

theorem action_smul_real (d : KWTargetApproximation.Data) (χ : X3 → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (v : KWHx612.testSpace) (x : X3) :
    KWHx608.action603 d (fun y => (χ y : ℂ) • v.val y) x =
      (χ x : ℂ) • KWHx608.action603 d v.val x +
      ∑ j : Fin 3, (fderiv ℝ χ x (Pi.single j 1) : ℂ) • principal j (v.val x) := by
  rw [KWCorePairing349.action_decomposition, KWCorePairing349.action_decomposition,
    potential_smul_real]
  simp only [KWLeibSmul359.delta_smul_real _ χ hχ v x,
    KWLeibSmul359.principal_add, KWLeibSmul359.principal_smul,
    Finset.sum_add_distrib, Finset.smul_sum, smul_add]
  abel

end KWLeibAction364
