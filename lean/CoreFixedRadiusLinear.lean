import CCoreLinearInterface

/-! # Packet 010, helper B: zero / addition / scalar closure at a fixed sampling radius

For the actual `SliceCore` predicate and the accepted value and angular representatives at one
fixed real radius `r`, the zero field, sums and arbitrary real multiples (including `0` and
negative scalars) are again cores whose representatives are the corresponding `Lp` combinations.
The derivative slots use the actual smoothness of the slot coefficients (`sliceCoefficient_core`);
totalized `fderiv` is not linear on arbitrary functions.  Every `Lp` identity goes through the
a.e. representative lemmas and `Lp.ext`; no pointwise use of `Lp` equality.  Nothing here rescales
a radius or asserts linearity of the `CorePair` relation itself. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularCoreLinear

open MeasureTheory Measure Set Metric Filter
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets
open KWAngularCarrier KWValueCarrier KWAngularCoreUnique KWRegularityImports
open scoped ContDiff

/-! ## 1. The slice value and the slot coefficients are linear in the correction -/

theorem sliceValue_add (v w : SliceCorrection) :
    sliceValue (v + w) = sliceValue v + sliceValue w := rfl

theorem sliceValue_smul (c : ℝ) (v : SliceCorrection) :
    sliceValue (c • v) = c • sliceValue v := rfl

theorem sliceValue_zero : sliceValue (0 : SliceCorrection) = 0 := rfl

theorem sliceCoefficient_add (v w : SliceCorrection) (q : SpatialPoint) (s : Slot) :
    sliceCoefficient (v + w) q s = sliceCoefficient v q s + sliceCoefficient w q s := by
  simp only [sliceCoefficient]; split <;> rfl

theorem sliceCoefficient_smul (c : ℝ) (v : SliceCorrection) (q : SpatialPoint) (s : Slot) :
    sliceCoefficient (c • v) q s = c * sliceCoefficient v q s := by
  simp only [sliceCoefficient]; split <;> rfl

theorem sliceCoefficient_zero (q : SpatialPoint) (s : Slot) :
    sliceCoefficient (0 : SliceCorrection) q s = 0 := by
  simp only [sliceCoefficient]; split <;> rfl

/-! ## 2. The core predicate is closed under zero, addition and real scalars -/

theorem sliceCore_zero : SliceCore (0 : SliceCorrection) := by
  unfold SliceCore
  rw [sliceValue_zero, Pi.zero_def]
  refine ⟨contDiff_const, ?_, ?_⟩
  · simp [HasCompactSupport, tsupport]
  · simp [tsupport]

theorem sliceCore_add {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) :
    SliceCore (v + w) := by
  unfold SliceCore
  rw [sliceValue_add]
  have ht : tsupport (sliceValue v + sliceValue w) ⊆
      tsupport (sliceValue v) ∪ tsupport (sliceValue w) := tsupport_add
  refine ⟨hv.1.add hw.1, ?_, ht.trans (union_subset hv.2.2 hw.2.2)⟩
  exact (hv.2.1.union hw.2.1).of_isClosed_subset (isClosed_tsupport _) ht

theorem sliceCore_smul (c : ℝ) {v : SliceCorrection} (hv : SliceCore v) :
    SliceCore (c • v) := by
  unfold SliceCore
  rw [sliceValue_smul]
  have ht : tsupport (c • sliceValue v) ⊆ tsupport (sliceValue v) := by
    apply closure_mono
    intro z hz hzero
    apply hz
    change c • sliceValue v z = 0
    rw [hzero, smul_zero]
  exact ⟨hv.1.const_smul c, hv.2.1.of_isClosed_subset (isClosed_tsupport _) ht,
    ht.trans hv.2.2⟩

/-! ## 3. Pointwise value profiles -/

theorem valueOutput_zero (r : ℝ) (u : sphere (0 : E3) 1) :
    valueOutput (0 : SliceCorrection) r u = 0 := by
  refine PiLp.ext (fun s => ?_)
  simp only [valueOutput_apply, sliceCoefficient_zero, PiLp.zero_apply]

theorem valueOutput_add (v w : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    valueOutput (v + w) r u = valueOutput v r u + valueOutput w r u := by
  refine PiLp.ext (fun s => ?_)
  simp only [valueOutput_apply, sliceCoefficient_add, PiLp.add_apply]

theorem valueOutput_smul (c : ℝ) (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    valueOutput (c • v) r u = c • valueOutput v r u := by
  refine PiLp.ext (fun s => ?_)
  simp only [valueOutput_apply, sliceCoefficient_smul, PiLp.smul_apply, smul_eq_mul]

/-! ## 4. The angular derivative is linear on smooth coefficients -/

theorem angularDeriv_add {f g : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (u : sphere (0 : E3) 1) (r : ℝ) (j : Fin 3) :
    angularDeriv (fun q => f q + g q) u r j = angularDeriv f u r j + angularDeriv g u r j := by
  unfold angularDeriv
  rw [fderiv_add (hf.differentiable (by simp) _) (hg.differentiable (by simp) _)]
  rfl

theorem angularDeriv_smul (c : ℝ) {f : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (u : sphere (0 : E3) 1) (r : ℝ) (j : Fin 3) :
    angularDeriv (fun q => c * f q) u r j = c * angularDeriv f u r j := by
  unfold angularDeriv
  have h := fderiv_const_smul (hf.differentiable (by simp) (polarR r u)) c
  simp only [smul_eq_mul] at h
  rw [h]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem angularDeriv_zero (u : sphere (0 : E3) 1) (r : ℝ) (j : Fin 3) :
    angularDeriv (fun _ : SpatialPoint => (0 : ℝ)) u r j = 0 := by
  simp [angularDeriv]

/-! ## 5. Pointwise angular outputs (derivative slots need the actual smoothness) -/

theorem angularOutput_zero (r : ℝ) (u : sphere (0 : E3) 1) :
    angularOutput (0 : SliceCorrection) r u = 0 := by
  refine PiLp.ext (fun i => ?_)
  rcases i with ⟨s, j⟩ | s
  · rw [PiLp.zero_apply, angularOutput_inl]
    have h : (fun q => sliceCoefficient (0 : SliceCorrection) q s) = fun _ => (0 : ℝ) :=
      funext (fun q => sliceCoefficient_zero q s)
    rw [h]
    exact angularDeriv_zero u r j
  · rw [PiLp.zero_apply, angularOutput_inr, sliceCoefficient_zero, zero_div]

theorem angularOutput_add {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (r : ℝ) (u : sphere (0 : E3) 1) :
    angularOutput (v + w) r u = angularOutput v r u + angularOutput w r u := by
  refine PiLp.ext (fun i => ?_)
  rcases i with ⟨s, j⟩ | s
  · rw [PiLp.add_apply, angularOutput_inl, angularOutput_inl, angularOutput_inl]
    have h : (fun q => sliceCoefficient (v + w) q s)
        = fun q => sliceCoefficient v q s + sliceCoefficient w q s :=
      funext (fun q => sliceCoefficient_add v w q s)
    rw [h]
    exact angularDeriv_add (sliceCoefficient_core v hv s).1 (sliceCoefficient_core w hw s).1 u r j
  · rw [PiLp.add_apply, angularOutput_inr, angularOutput_inr, angularOutput_inr,
      sliceCoefficient_add, add_div]

theorem angularOutput_smul (c : ℝ) {v : SliceCorrection} (hv : SliceCore v)
    (r : ℝ) (u : sphere (0 : E3) 1) :
    angularOutput (c • v) r u = c • angularOutput v r u := by
  refine PiLp.ext (fun i => ?_)
  rcases i with ⟨s, j⟩ | s
  · rw [PiLp.smul_apply, angularOutput_inl, angularOutput_inl, smul_eq_mul]
    have h : (fun q => sliceCoefficient (c • v) q s) = fun q => c * sliceCoefficient v q s :=
      funext (fun q => sliceCoefficient_smul c v q s)
    rw [h]
    exact angularDeriv_smul c (sliceCoefficient_core v hv s).1 u r j
  · rw [PiLp.smul_apply, angularOutput_inr, angularOutput_inr, sliceCoefficient_smul,
      smul_eq_mul, mul_div_assoc]

/-! ## 6. The representatives in the actual carriers -/

theorem valueRep_zero (r : ℝ) : valueRep sliceCore_zero r = 0 := by
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ((valueRep_represents sliceCore_zero r).trans ?_)
  exact Eventually.of_forall (fun u => valueOutput_zero r u)

theorem valueRep_add {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) (r : ℝ) :
    valueRep (sliceCore_add hv hw) r = valueRep hv r + valueRep hw r := by
  refine Lp.ext ((valueRep_represents (sliceCore_add hv hw) r).trans ?_)
  have h4 : valueOutput (v + w) r = fun u => valueOutput v r u + valueOutput w r u :=
    funext (valueOutput_add v w r)
  rw [h4]
  have h2 := (valueRep_represents hv r).add (valueRep_represents hw r)
  exact h2.symm.trans (Lp.coeFn_add (valueRep hv r) (valueRep hw r)).symm

theorem valueRep_smul (c : ℝ) {v : SliceCorrection} (hv : SliceCore v) (r : ℝ) :
    valueRep (sliceCore_smul c hv) r = c • valueRep hv r := by
  refine Lp.ext ((valueRep_represents (sliceCore_smul c hv) r).trans ?_)
  have h4 : valueOutput (c • v) r = fun u => c • valueOutput v r u :=
    funext (valueOutput_smul c v r)
  rw [h4]
  have h2 : (fun u => c • valueRep hv r u) =ᵐ[σplus] fun u => c • valueOutput v r u :=
    (valueRep_represents hv r).mono (fun u hu => by simp only [hu])
  exact h2.symm.trans (Lp.coeFn_smul c (valueRep hv r)).symm

theorem angularRep_zero (r : ℝ) : angularRep sliceCore_zero r = 0 := by
  refine Lp.eq_zero_iff_ae_eq_zero.mpr ((angularRep_represents sliceCore_zero r).trans ?_)
  exact Eventually.of_forall (fun u => angularOutput_zero r u)

theorem angularRep_add {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w) (r : ℝ) :
    angularRep (sliceCore_add hv hw) r = angularRep hv r + angularRep hw r := by
  refine Lp.ext ((angularRep_represents (sliceCore_add hv hw) r).trans ?_)
  have h4 : angularOutput (v + w) r = fun u => angularOutput v r u + angularOutput w r u :=
    funext (angularOutput_add hv hw r)
  rw [h4]
  have h2 := (angularRep_represents hv r).add (angularRep_represents hw r)
  exact h2.symm.trans (Lp.coeFn_add (angularRep hv r) (angularRep hw r)).symm

theorem angularRep_smul (c : ℝ) {v : SliceCorrection} (hv : SliceCore v) (r : ℝ) :
    angularRep (sliceCore_smul c hv) r = c • angularRep hv r := by
  refine Lp.ext ((angularRep_represents (sliceCore_smul c hv) r).trans ?_)
  have h4 : angularOutput (c • v) r = fun u => c • angularOutput v r u :=
    funext (angularOutput_smul c hv r)
  rw [h4]
  have h2 : (fun u => c • angularRep hv r u) =ᵐ[σplus] fun u => c • angularOutput v r u :=
    (angularRep_represents hv r).mono (fun u hu => by simp only [hu])
  exact h2.symm.trans (Lp.coeFn_smul c (angularRep hv r)).symm

end KWAngularCoreLinear

#print axioms KWAngularCoreLinear.sliceCore_zero
#print axioms KWAngularCoreLinear.sliceCore_add
#print axioms KWAngularCoreLinear.sliceCore_smul
#print axioms KWAngularCoreLinear.valueRep_zero
#print axioms KWAngularCoreLinear.valueRep_add
#print axioms KWAngularCoreLinear.valueRep_smul
#print axioms KWAngularCoreLinear.angularRep_zero
#print axioms KWAngularCoreLinear.angularRep_add
#print axioms KWAngularCoreLinear.angularRep_smul
