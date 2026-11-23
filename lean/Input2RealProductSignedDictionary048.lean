import Adapter644R277
import JPrime345R277
import Input2RealProductStaticOrth024
import Mathlib.Analysis.InnerProductSpace.LinearMap

set_option autoImplicit false
noncomputable section
namespace Input2RealProductSignedDictionary048
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget
open KWA3OutputL2 KWA3StaticTimeSplit KWAlignedAugmentedSource
open KWHx608 KWSeamm280 KWSzaHtail258 KWSzaHxJ2282
open MeasureTheory
open scoped ContDiff RealInnerProductSpace InnerProductSpace

theorem liftImag_eq_zero (v : X3 → CValue)
    (hv : ∀ x rk, (v x rk).im = 0) : liftImag603 v = 0 := by
  apply Prod.ext <;> funext p i k <;> simp [liftImag603, hv]

theorem action_real (d : Data) (v : X3 → CValue)
    (hv : ∀ x rk, (v x rk).im = 0) (x : X3) (rk : Fin 8 × Fin 3) :
    action603 d v x rk =
      (transverseAt d (liftReal603 v) (eT.symm (0,x)) rk.1 rk.2 : ℂ) := by
  simp [action603, liftImag_eq_zero v hv, transverse_zero]

theorem real_embedding_inner (F Q : OutputValue) :
    ⟪(WithLp.equiv 2 (Fin 8 × Fin 3 → ℂ)).symm (fun rk => (F rk : ℂ)), (WithLp.equiv 2 (Fin 8 × Fin 3 → ℂ)).symm (fun rk => (Q rk : ℂ))⟫_ℂ =
      (⟪F,Q⟫_ℝ : ℂ) := by
  simp [PiLp.inner_apply, RCLike.inner_apply, Complex.ofReal_sum]

theorem frame_pairing (F : OutputValue) (z : Value) :
    ⟪piTCLM F, (WithLp.equiv 2 (Fin 8 × Fin 3 → ℂ)).symm (fun rk => (z rk.1 rk.2 : ℂ))⟫_ℂ =
      (⟪F, pack (Input2RealProductStaticOrth024.inverseNormalize z)⟫_ℝ : ℂ) := by
  let Q := pack (Input2RealProductStaticOrth024.inverseNormalize z)
  have hN : nCLM Q = pack z := by
    ext ⟨r,k⟩
    change KWA3StaticTimeSplit.normalize
      (Input2RealProductStaticOrth024.inverseNormalize z) r k = z r k
    fin_cases r <;>
      simp [KWA3StaticTimeSplit.normalize,
        Input2RealProductStaticOrth024.inverseNormalize, piTeps, piTsigma]
  have hpi : piTCLM F = (WithLp.equiv 2 (Fin 8 × Fin 3 → ℂ)).symm (fun rk => (nCLM F rk : ℂ)) := by
    ext rk
    exact piTCLM_apply F rk
  have hinner : ⟪nCLM F, nCLM Q⟫_ℝ = ⟪F,Q⟫_ℝ :=
    (show OutputValue →ₗᵢ[ℝ] OutputValue from
      { toLinearMap := nCLM.toLinearMap, norm_map' := nCLM_norm }).inner_map_map F Q
  rw [hpi]
  change ⟪(WithLp.equiv 2 (Fin 8 × Fin 3 → ℂ)).symm (fun rk => (nCLM F rk : ℂ)),
    (WithLp.equiv 2 (Fin 8 × Fin 3 → ℂ)).symm (fun rk => (pack z rk : ℂ))⟫_ℂ = (⟪F,Q⟫_ℝ : ℂ)
  rw [← hN, real_embedding_inner, hinner]

theorem W_real (v : X3 → CValue) (p : Point) (rk : Fin 8 × Fin 3) :
    Input2RealProductStaticOrth024.W v p rk.1 rk.2 =
      (v (Input2RealProductStaticOrth024.spatial p) rk).re := by
  obtain ⟨r,k⟩ := rk
  fin_cases r <;> simp [Input2RealProductStaticOrth024.W,
    Input2RealProductStaticOrth024.spatial, liftReal603] <;> rfl

/-- Written433 (2.2)--(3.2), at the original telescope; no orthogonality guard. -/
theorem pointwise_dictionary (d : Data) (hs : ScalarSmooth d) (f : OutputL2)
    (phi : ℝ → ℝ) (hphi : ContDiff ℝ ∞ phi) (hc : HasCompactSupport phi)
    (w : KWHx612.testSpace) (hw : ∀ x rk, (w.val x rk).im = 0) :
    let E := Carrier muX
    let a : E := (KWHx644.testEquiv w : E)
    let b : E := KWHx644.T_d d hs (KWHx644.testEquiv w)
    let g : Lp E 2 (volume : Measure ℝ) := repOf muX KWJPrime345.Jp f
    let G : ℝ → E := g
    let Y : ℝ → E := fun t => ((deriv phi t : ℝ) : ℂ) • a + (phi t : ℂ) • b
    let H : ℝ × X3 → CValue := fun tx => piTCLM ((f : Point → OutputValue) (eT.symm tx))
    let Z : ℝ × X3 → CValue := fun tx =>
      ((deriv phi tx.1 : ℝ) : ℂ) • w.val tx.2 + (phi tx.1 : ℂ) • action603 d w.val tx.2
    let K : ℝ × X3 → ℂ := fun tx => ⟪H tx, Z tx⟫_ℂ
    let L : ℝ → ℂ := fun t => ⟪G t,Y t⟫_ℂ
    let u := KWPTestProduct369.prodCorr phi (liftReal603 w.val)
    let r : Point → ℝ := fun p => ⟪(f : Point → OutputValue) p,
      pack (KWA1Operator.staticLinear d u p)⟫_ℝ
    ∀ tx, K tx = (r (eT.symm tx) : ℂ) := by
  dsimp only
  intro tx
  let p := eT.symm tx
  have ht : p 0 = tx.1 := by
    simp [p, eT, MeasurableEquiv.piFinSuccAbove_symm_apply]
  have hx : Input2RealProductStaticOrth024.spatial p = tx.2 := by
    funext j
    exact KWPTestStatic359.eT_spatial tx.1 tx.2 j
  let z : Value := deriv phi tx.1 • Input2RealProductStaticOrth024.W w.val p +
    phi tx.1 • transverseAt d (liftReal603 w.val) (eT.symm (0,tx.2))
  have hZ : ((deriv phi tx.1 : ℝ) : ℂ) • w.val tx.2 +
      (phi tx.1 : ℂ) • action603 d w.val tx.2 =
      (WithLp.equiv 2 (Fin 8 × Fin 3 → ℂ)).symm (fun rk => (z rk.1 rk.2 : ℂ)) := by
    ext rk
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, action_real d w.val hw]
    have hv : ((w.val tx.2 rk).re : ℂ) = w.val tx.2 rk := by
      apply Complex.ext <;> simp [hw]
    simp [z, W_real, hx, hv, Complex.ofReal_add, Complex.ofReal_mul]
  rw [hZ, frame_pairing]
  congr 1
  congr 1
  exact congrArg pack (by
    simpa only [ht, hx] using
      (Input2RealProductStaticOrth024.actual_product_expansion d phi hphi w.val w.property p).symm)

end Input2RealProductSignedDictionary048
