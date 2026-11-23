import Continuity637R277
set_option autoImplicit false
noncomputable section
namespace KWHx637
open KWHx608 KWHx612 KWSzaHtail258 KWSeamm280
open KWStaticKWDerivatives KWStaticKWAlgebra KWStaticKWReconstruction
open KWOperatorConjugation KWPrincipalSymbol KWA3StaticTimeSplit
open KWTargetApproximation KWTargetPerturbation
open scoped ContDiff

theorem spatial_add (u w : KWTargetPerturbation.Field)
    (hu : ∀ i k, ContDiff ℝ ∞ (fun p => u p i k))
    (hw : ∀ i k, ContDiff ℝ ∞ (fun p => w p i k)) (p : KWTargetPerturbation.Point) :
    spatialDerivatives (u+w) p = spatialDerivatives u p + spatialDerivatives w p := by
  funext a i k
  dsimp [spatialDerivatives, derivatives]
  split_ifs
  · simp
  · have h1 := (hu i k).differentiable (by simp) p
    have h2 := (hw i k).differentiable (by simp) p
    change coordDeriv (fun q => u q i k + w q i k) p a = _
    rw [coord_eq_fderiv _ _ a (h1.add h2), coord_eq_fderiv _ _ a h1,
      coord_eq_fderiv _ _ a h2, fderiv_add h1 h2]
    rfl

theorem spatial_smul (c : ℝ) (u : KWTargetPerturbation.Field) (p : KWTargetPerturbation.Point) :
    spatialDerivatives (c • u) p = c • spatialDerivatives u p := by
  funext a i k
  dsimp [spatialDerivatives, derivatives, coordDeriv, slice]
  split_ifs
  · exact (mul_zero c).symm
  · exact deriv_const_mul_field c

theorem transverse_add (d : Data) (u w : Correction)
    (hu : ∀ b : Bool, ∀ i k, ContDiff ℝ ∞ (fun p => (if b then u.1 else u.2) p i k))
    (hw : ∀ b : Bool, ∀ i k, ContDiff ℝ ∞ (fun p => (if b then w.1 else w.2) p i k))
    (p : KWTargetPerturbation.Point) : transverseAt d (u+w) p = transverseAt d u p + transverseAt d w p := by
  simp only [transverseAt, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  rw [spatial_add u.1 w.1 (hu true) (hw true) p, spatial_add u.2 w.2 (hu false) (hw false) p,
    KWE3HExt146.orderedRows_add, KWE3HExt146.normalize_add]

theorem transverse_smul (d : Data) (c : ℝ) (u : Correction) (p : KWTargetPerturbation.Point) :
    transverseAt d (c • u) p = c • transverseAt d u p := by
  simp only [transverseAt, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
  rw [spatial_smul, spatial_smul, KWE3HExt146.orderedRows_smul, KWE3HExt146.normalize_smul]

theorem liftReal_add (v w : X3 → CValue) : liftReal603 (v+w) = liftReal603 v + liftReal603 w := by
  apply Prod.ext <;> funext p i k <;> simp [liftReal603]
theorem liftImag_add (v w : X3 → CValue) : liftImag603 (v+w) = liftImag603 v + liftImag603 w := by
  apply Prod.ext <;> funext p i k <;> simp [liftImag603]

theorem action_add (d : Data) (v w : X3 → CValue) (hv : Test603 v) (hw : Test603 w) :
    action603 d (v+w) = action603 d v + action603 d w := by
  funext x
  apply PiLp.ext
  intro rk
  dsimp [action603]
  rw [liftReal_add, liftImag_add,
    transverse_add d _ _ (liftReal_smooth v hv) (liftReal_smooth w hw),
    transverse_add d _ _ (liftImag_smooth v hv) (liftImag_smooth w hw)]
  simp only [Pi.add_apply, Complex.ofReal_add]
  ring

theorem liftReal_smul (c : ℂ) (v : X3 → CValue) :
    liftReal603 (c • v) = c.re • liftReal603 v + (-c.im) • liftImag603 v := by
  apply Prod.ext <;> funext p i k <;> simp [liftReal603, liftImag603, Complex.mul_re] <;> ring
theorem liftImag_smul (c : ℂ) (v : X3 → CValue) :
    liftImag603 (c • v) = c.im • liftReal603 v + c.re • liftImag603 v := by
  apply Prod.ext <;> funext p i k <;> simp [liftReal603, liftImag603, Complex.mul_im] <;> ring

theorem correction_smul_smooth (c : ℝ) (u : Correction)
    (hu : ∀ b : Bool, ∀ i k, ContDiff ℝ ∞ (fun p => (if b then u.1 else u.2) p i k)) :
    ∀ b : Bool, ∀ i k, ContDiff ℝ ∞ (fun p => (if b then (c • u).1 else (c • u).2) p i k) := by
  intro b i k
  cases b
  · exact (hu false i k).const_smul c
  · exact (hu true i k).const_smul c

theorem action_smul (d : Data) (c : ℂ) (v : X3 → CValue) (hv : Test603 v) :
    action603 d (c • v) = c • action603 d v := by
  funext x
  apply PiLp.ext
  intro rk
  dsimp [action603]
  rw [liftReal_smul, liftImag_smul,
    transverse_add d _ _ (correction_smul_smooth _ _ (liftReal_smooth v hv))
      (correction_smul_smooth _ _ (liftImag_smooth v hv)),
    transverse_add d _ _ (correction_smul_smooth _ _ (liftReal_smooth v hv))
      (correction_smul_smooth _ _ (liftImag_smooth v hv))]
  simp only [transverse_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
  apply Complex.ext <;> simp <;> ring

noncomputable def T_d (d : Data) (hs : KWMinimumTarget.ScalarSmooth d) : testSpace →ₗ[ℂ] Carrier muX where
  toFun := actionLpUncond d hs
  map_add' v w := by
    apply MeasureTheory.Lp.ext
    filter_upwards [actionLpUncond_rep d hs (v+w), actionLpUncond_rep d hs v,
      actionLpUncond_rep d hs w, MeasureTheory.Lp.coeFn_add (actionLpUncond d hs v)
        (actionLpUncond d hs w)] with x hsum hv hw hadd
    rw [hsum, hadd, Pi.add_apply, hv, hw]
    exact congrFun (action_add d v w v.property w.property) x
  map_smul' c v := by
    change actionLpUncond d hs (c • v) = c • actionLpUncond d hs v
    apply MeasureTheory.Lp.ext
    filter_upwards [actionLpUncond_rep d hs (c • v), actionLpUncond_rep d hs v,
      MeasureTheory.Lp.coeFn_smul c (actionLpUncond d hs v)] with x hsmul hv hcoe
    rw [hsmul, hcoe, Pi.smul_apply, hv]
    exact congrFun (action_smul d c v v.property) x
end KWHx637
