import Definitions608R277
import Seamm272

set_option autoImplicit false
noncomputable section

namespace KWPTestStatic359
open KWTargetPerturbation KWTargetApproximation
open KWStaticKWDerivatives (slice coordDeriv)
open KWStaticKWReconstruction (derivatives gradient)
open KWA3StaticTimeSplit

/-! The hypotheses below concern the actual fields, never independent jet arrays.
All equalities are on the ambient Fin 4 -> R, including the face p 3 = 0.
No differentiability is needed for the slice-function identities. -/

theorem coordDeriv_time_zero (f : Point → ℝ)
    (h : ∀ p q : Point, (∀ j : Fin 3, p j.succ = q j.succ) → f p = f q)
    (p : Point) : coordDeriv f p 0 = 0 := by
  have hs : slice f p 0 = fun _ : ℝ => f p := by
    funext s
    apply h
    intro j
    simp only [Function.update_of_ne (Fin.succ_ne_zero j)]
  unfold coordDeriv
  rw [hs]
  exact deriv_const _ _

theorem coordDeriv_spatial_eq (f : Point → ℝ)
    (h : ∀ p q : Point, (∀ j : Fin 3, p j.succ = q j.succ) → f p = f q)
    (p q : Point) (hpq : ∀ j : Fin 3, p j.succ = q j.succ) (j : Fin 3) :
    coordDeriv f p j.succ = coordDeriv f q j.succ := by
  have hs : slice f p j.succ = slice f q j.succ := by
    funext s
    apply h
    intro l
    simp only [Function.update_apply]
    split_ifs
    · rfl
    · exact hpq l
  unfold coordDeriv
  rw [hs, hpq j]

theorem spatialDerivatives_eq (A : Field)
    (h : ∀ p q : Point, (∀ j : Fin 3, p j.succ = q j.succ) → A p = A q)
    (p q : Point) (hpq : ∀ j : Fin 3, p j.succ = q j.succ) :
    spatialDerivatives A p = spatialDerivatives A q := by
  funext axis i k
  refine Fin.cases ?_ (fun j => ?_) axis
  · rfl
  · simp only [spatialDerivatives, Fin.succ_ne_zero, if_false, derivatives]
    exact coordDeriv_spatial_eq (fun z => A z i k)
      (fun z z' hz => congrFun (congrFun (h z z' hz) i) k) p q hpq j

/-- First discriminator: the time derivative of a globally static correction vanishes. -/
theorem timeDerivative_zero (w : Correction)
    (h : ∀ p q : Point, (∀ j : Fin 3, p j.succ = q j.succ) →
      w.1 p = w.1 q ∧ w.2 p = w.2 q) (p : Point) : timeDerivative w p = 0 := by
  have ha : derivatives w.1 p 0 = 0 := by
    funext i k
    exact coordDeriv_time_zero (fun z => w.1 z i k)
      (fun z z' hz => congrFun (congrFun (h z z' hz).1 i) k) p
  have hb : derivatives w.2 p 0 = 0 := by
    funext i k
    exact coordDeriv_time_zero (fun z => w.2 z i k)
      (fun z z' hz => congrFun (congrFun (h z z' hz).2 i) k) p
  simp [timeDerivative, ha, hb]

/-- Literal datum coefficients are static for every Data, with no ScalarData supplier. -/
theorem background_eq (d : Data) (p q : Point)
    (hpq : ∀ j : Fin 3, p j.succ = q j.succ) :
    (staticBackground d).1 p = (staticBackground d).1 q ∧
      (staticBackground d).2 p = (staticBackground d).2 q := by
  have hU : ∀ z z' : Point, (∀ j : Fin 3, z j.succ = z' j.succ) → U d z = U d z' := by
    intro z z' hz
    have h1 : z 1 = z' 1 := hz 0
    have h2 : z 2 = z' 2 := hz 1
    have h3 : z 3 = z' 3 := hz 2
    simp only [U, KWScalarCoordinateBridge.liftSpatial, KWScalarCoordinateBridge.spatialPoint,
      h1, h2, h3]
  have hg : (fun j : Fin 3 => gradient (U d) j p) =
      (fun j : Fin 3 => gradient (U d) j q) := by
    funext j
    exact coordDeriv_spatial_eq (U d) hU p q hpq j
  have hr : Pr d p = Pr d q := by
    have h1 : p 1 = q 1 := hpq 0
    have h2 : p 2 = q 2 := hpq 1
    simp only [Pr, KWScalarCoordinateBridge.polyRe, h1, h2]
  have hi : KWTargetApproximation.Pi d p = KWTargetApproximation.Pi d q := by
    have h1 : p 1 = q 1 := hpq 0
    have h2 : p 2 = q 2 := hpq 1
    simp only [KWTargetApproximation.Pi, KWScalarCoordinateBridge.polyIm, h1, h2]
  constructor
  · change KWStaticKWAlgebra.staticA (fun j => gradient (U d) j p) =
      KWStaticKWAlgebra.staticA (fun j => gradient (U d) j q)
    rw [hg]
  · change KWStaticKWAlgebra.staticPhi (Real.exp (-U d p)) (Pr d p)
      (KWTargetApproximation.Pi d p) (fun j => gradient (U d) j p) =
      KWStaticKWAlgebra.staticPhi (Real.exp (-U d q)) (Pr d q)
      (KWTargetApproximation.Pi d q) (fun j => gradient (U d) j q)
    rw [hU p q hpq, hr, hi, hg]

theorem transverseAt_eq (d : Data) (w : Correction)
    (h : ∀ p q : Point, (∀ j : Fin 3, p j.succ = q j.succ) →
      w.1 p = w.1 q ∧ w.2 p = w.2 q)
    (p q : Point) (hpq : ∀ j : Fin 3, p j.succ = q j.succ) :
    transverseAt d w p = transverseAt d w q := by
  have hb := background_eq d p q hpq
  have hw := h p q hpq
  have ha := spatialDerivatives_eq w.1 (fun z z' hz => (h z z' hz).1) p q hpq
  have hd := spatialDerivatives_eq w.2 (fun z z' hz => (h z z' hz).2) p q hpq
  unfold transverseAt
  rw [hb.1, hb.2, hw.1, hw.2, ha, hd]

/-- The frozen general consumer, including its component differentiability binders.
The stronger slice theorem shows these two binders are redundant for this conclusion. -/
theorem staticCorrection (d : Data) (w : Correction)
    (h : ∀ p q : Point, (∀ j : Fin 3, p j.succ = q j.succ) →
      w.1 p = w.1 q ∧ w.2 p = w.2 q)
    (_ha : ∀ (i : Fin 4) (k : Fin 3), Differentiable ℝ (fun p : Point => w.1 p i k))
    (_hb : ∀ (i : Fin 4) (k : Fin 3), Differentiable ℝ (fun p : Point => w.2 p i k)) :
    (∀ p : Point, timeDerivative w p = 0) ∧
      (∀ p q : Point, (∀ j : Fin 3, p j.succ = q j.succ) →
        transverseAt d w p = transverseAt d w q) :=
  ⟨timeDerivative_zero w h, transverseAt_eq d w h⟩

theorem liftReal_static (v : KWSeamm280.X3 → KWSzaHtail258.CValue) :
    ∀ p q : Point, (∀ j : Fin 3, p j.succ = q j.succ) →
      (KWHx608.liftReal603 v).1 p = (KWHx608.liftReal603 v).1 q ∧
      (KWHx608.liftReal603 v).2 p = (KWHx608.liftReal603 v).2 q := by
  intro p q hpq
  have hx : (fun j : Fin 3 => p j.succ) = (fun j : Fin 3 => q j.succ) := funext hpq
  constructor <;> simp only [KWHx608.liftReal603, hx]

theorem liftImag_static (v : KWSeamm280.X3 → KWSzaHtail258.CValue) :
    ∀ p q : Point, (∀ j : Fin 3, p j.succ = q j.succ) →
      (KWHx608.liftImag603 v).1 p = (KWHx608.liftImag603 v).1 q ∧
      (KWHx608.liftImag603 v).2 p = (KWHx608.liftImag603 v).2 q := by
  intro p q hpq
  have hx : (fun j : Fin 3 => p j.succ) = (fun j : Fin 3 => q j.succ) := funext hpq
  constructor <;> simp only [KWHx608.liftImag603, hx]

theorem eT_spatial (t : ℝ) (x : KWSeamm280.X3) (j : Fin 3) :
    (KWSeamm280.eT.symm (t, x)) j.succ = x j := by
  simp [KWSeamm280.eT, MeasurableEquiv.piFinSuccAbove_symm_apply]

theorem liftReal_transverse (d : Data) (v : KWSeamm280.X3 → KWSzaHtail258.CValue)
    (t : ℝ) (x : KWSeamm280.X3) :
    transverseAt d (KWHx608.liftReal603 v) (KWSeamm280.eT.symm (t, x)) =
      transverseAt d (KWHx608.liftReal603 v) (KWSeamm280.eT.symm (0, x)) := by
  apply transverseAt_eq d _ (liftReal_static v)
  intro j
  rw [eT_spatial, eT_spatial]

theorem liftImag_transverse (d : Data) (v : KWSeamm280.X3 → KWSzaHtail258.CValue)
    (t : ℝ) (x : KWSeamm280.X3) :
    transverseAt d (KWHx608.liftImag603 v) (KWSeamm280.eT.symm (t, x)) =
      transverseAt d (KWHx608.liftImag603 v) (KWSeamm280.eT.symm (0, x)) := by
  apply transverseAt_eq d _ (liftImag_static v)
  intro j
  rw [eT_spatial, eT_spatial]

/-- Exact real and imaginary product-test consumer; Test603 is preserved verbatim. -/
theorem test603_transverse (d : Data) (v : KWSeamm280.X3 → KWSzaHtail258.CValue)
    (_hv : KWHx608.Test603 v) (t : ℝ) (x : KWSeamm280.X3) :
    (transverseAt d (KWHx608.liftReal603 v) (KWSeamm280.eT.symm (t, x)) =
      transverseAt d (KWHx608.liftReal603 v) (KWSeamm280.eT.symm (0, x))) ∧
    (transverseAt d (KWHx608.liftImag603 v) (KWSeamm280.eT.symm (t, x)) =
      transverseAt d (KWHx608.liftImag603 v) (KWSeamm280.eT.symm (0, x))) :=
  ⟨liftReal_transverse d v t x, liftImag_transverse d v t x⟩

end KWPTestStatic359
