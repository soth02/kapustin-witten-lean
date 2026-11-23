import ActualPrincipalConsumer348
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
noncomputable section

namespace KWPintPrincipal
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open MeasureTheory Set Filter Topology
open scoped ContDiff RealInnerProductSpace

/-- The literal principal output, normalized exactly once and packed with the Euclidean norm. -/
noncomputable def Pv (v : SliceCorrection) (z : SpatialPoint) : KWA3OutputL2.OutputValue :=
  KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize
    (KWPrincipalSymbol.orderedRows 0 0 0 0 (sliceJets v.1 z) (sliceJets v.2 z)))

/-- The literal gradient density, in the frozen axis/field/Lie-coordinate order. -/
noncomputable def Gv (v : SliceCorrection) (z : SpatialPoint) : ℝ :=
  ∑ j : Fin 3, ∑ i : Fin 4, ∑ k : Fin 3,
    ((spatialCoordDeriv (fun q => v.1 q i k) z j)^2 +
     (spatialCoordDeriv (fun q => v.2 q i k) z j)^2)

/-- The coordinate-line derivative is evaluation of the Frechet derivative on the coordinate vector. -/
theorem spatial_deriv_eq (f : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 3)
    (hf : DifferentiableAt ℝ f z) :
    spatialCoordDeriv f z j = fderiv ℝ f z (Pi.single j 1) := by
  have hd : HasFDerivAt f (fderiv ℝ f z) (Function.update z j (z j)) := by
    simpa only [Function.update_eq_self] using hf.hasFDerivAt
  exact (hd.comp_hasDerivAt (z j) (hasDerivAt_update z j (z j))).deriv

theorem spatial_deriv_continuous (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (j : Fin 3) :
    Continuous (fun z => spatialCoordDeriv f z j) := by
  have he : (fun z => spatialCoordDeriv f z j) =
      (fun z => fderiv ℝ f z (Pi.single j 1)) :=
    funext fun z => spatial_deriv_eq f z j (hf.differentiable (by simp) z)
  rw [he]
  exact (hf.continuous_fderiv_apply (by simp)).comp
    (continuous_id.prodMk continuous_const)

theorem component_deriv_continuous (v : SliceCorrection) (hv : SliceCore v)
    (i : Fin 4) (k j : Fin 3) :
    Continuous (fun z => spatialCoordDeriv (fun q => v.1 q i k) z j) ∧
    Continuous (fun z => spatialCoordDeriv (fun q => v.2 q i k) z j) := by
  exact ⟨spatial_deriv_continuous _
      ((contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ (Fin 3 → ℝ) i).comp hv.1.fst)) j,
    spatial_deriv_continuous _
      ((contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ (Fin 3 → ℝ) i).comp hv.1.snd)) j⟩

theorem gradient_continuous (v : SliceCorrection) (hv : SliceCore v) : Continuous (Gv v) := by
  unfold Gv
  exact continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun i _ =>
    continuous_finset_sum _ fun k _ =>
      ((component_deriv_continuous v hv i k j).1.pow 2).add
        ((component_deriv_continuous v hv i k j).2.pow 2)

theorem gradient_off_support (v : SliceCorrection) (z : SpatialPoint)
    (hz : z ∉ tsupport (sliceValue v)) : Gv v z = 0 := by
  simp [Gv, (KWActualPrincipal348.deriv_off_support v z hz _ _ _).1,
    (KWActualPrincipal348.deriv_off_support v z hz _ _ _).2]

theorem gradient_compact (v : SliceCorrection) (hv : SliceCore v) :
    HasCompactSupport (Gv v) := by
  apply hv.2.1.of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  exact hz (gradient_off_support v z hn)

/-- First discriminator: integrability is proved separately from the accepted integral equality. -/
theorem gradient_integrable (v : SliceCorrection) (hv : SliceCore v) :
    Integrable (Gv v) spatialMeasure := by
  have h : Integrable (Gv v) (volume : Measure SpatialPoint) :=
    (gradient_continuous v hv).integrable_of_hasCompactSupport (gradient_compact v hv)
  exact h.restrict

theorem raw_component_continuous (v : SliceCorrection) (hv : SliceCore v)
    (r : Fin 8) (k : Fin 3) : Continuous (fun z => KWActualPrincipal348.rawRows v z r k) := by
  have hc (j : Fin 3) (c : Fin 8) :
      Continuous (fun z => KWActualPrincipal348.jetSlots (sliceJets v.1 z) (sliceJets v.2 z) j k c) := by
    fin_cases c <;>
      simp only [KWActualPrincipal348.jetSlots, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Matrix.head_cons, KWActualPrincipal348.sliceJets_succ] <;>
      first
      | exact (component_deriv_continuous v hv _ k j).1
      | exact (component_deriv_continuous v hv _ k j).2
  have he : (fun z => KWActualPrincipal348.rawRows v z r k) =
      (fun z => ∑ j : Fin 3, ∑ c : Fin 8, KWPrincipalSymbol.symbol j.succ r c *
        KWActualPrincipal348.jetSlots (sliceJets v.1 z) (sliceJets v.2 z) j k c) :=
    funext fun z => KWActualPrincipal348.rows_slots _ _
      (KWActualPrincipal348.sliceJets_time _ _) (KWActualPrincipal348.sliceJets_time _ _) r k
  rw [he]
  exact continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun c _ =>
    continuous_const.mul (hc j c)

theorem principal_continuous (v : SliceCorrection) (hv : SliceCore v) : Continuous (Pv v) := by
  have hn : Continuous (fun z => KWA3StaticTimeSplit.normalize (KWActualPrincipal348.rawRows v z)) := by
    apply continuous_pi
    intro r
    apply continuous_pi
    intro k
    fin_cases r
    · simpa [KWA3StaticTimeSplit.normalize] using raw_component_continuous v hv 7 k
    · simpa [KWA3StaticTimeSplit.normalize] using raw_component_continuous v hv 0 k
    · simpa [KWA3StaticTimeSplit.normalize] using raw_component_continuous v hv 1 k
    · simpa [KWA3StaticTimeSplit.normalize] using raw_component_continuous v hv 2 k
    · simpa [KWA3StaticTimeSplit.normalize] using (raw_component_continuous v hv 6 k).neg
    · simpa [KWA3StaticTimeSplit.normalize] using raw_component_continuous v hv 5 k
    · simpa [KWA3StaticTimeSplit.normalize] using (raw_component_continuous v hv 4 k).neg
    · simpa [KWA3StaticTimeSplit.normalize] using raw_component_continuous v hv 3 k
  exact KWA3OutputL2.packMap.continuous.comp hn

theorem principal_off_support (v : SliceCorrection) (z : SpatialPoint)
    (hz : z ∉ tsupport (sliceValue v)) : Pv v z = 0 := by
  obtain ⟨ha, hb⟩ := KWActualPrincipal348.sliceJets_off_support v z hz
  have hr : KWPrincipalSymbol.orderedRows 0 0 0 0 (sliceJets v.1 z) (sliceJets v.2 z) = 0 := by
    funext r k
    rw [ha, hb, KWActualPrincipal348.rows_slots 0 0 rfl rfl]
    simp only [KWActualPrincipal348.jetSlots_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hn : KWA3StaticTimeSplit.normalize (0 : KWAlignedAugmentedSource.Value) = 0 := by
    funext r k
    fin_cases r <;> simp [KWA3StaticTimeSplit.normalize]
  unfold Pv
  rw [hr, hn]
  exact KWA3OutputL2.packMap.map_zero

theorem principal_compact (v : SliceCorrection) (hv : SliceCore v) :
    HasCompactSupport (Pv v) := by
  apply hv.2.1.of_isClosed_subset isClosed_closure
  apply closure_minimal _ (isClosed_tsupport _)
  intro z hz
  by_contra hn
  exact hz (principal_off_support v z hn)

theorem principal_memLp (v : SliceCorrection) (hv : SliceCore v) :
    MemLp (Pv v) 2 spatialMeasure := by
  have h : MemLp (Pv v) 2 (volume : Measure SpatialPoint) :=
    (principal_continuous v hv).memLp_of_hasCompactSupport (principal_compact v hv)
  exact h.restrict spatialH

theorem principal_norm_sq (v : SliceCorrection) (hv : SliceCore v) :
    ‖(principal_memLp v hv).toLp (Pv v)‖ ^ 2 = ∫ z, Gv v z ∂spatialMeasure := by
  calc
    _ = ∫ z, ‖Pv v z‖ ^ 2 ∂spatialMeasure := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [(principal_memLp v hv).coeFn_toLp] with z hz
      rw [hz, real_inner_self_eq_norm_sq]
    _ = _ := KWActualPrincipalConsumer348.actual_slice_principal_energy v hv

theorem principal_norm (v : SliceCorrection) (hv : SliceCore v) :
    ‖(principal_memLp v hv).toLp (Pv v)‖ = Real.sqrt (∫ z, Gv v z ∂spatialMeasure) := by
  rw [← principal_norm_sq v hv, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

end KWPintPrincipal
