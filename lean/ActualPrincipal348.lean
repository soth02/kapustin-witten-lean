import CoefficientsConsumer343

set_option autoImplicit false
noncomputable section
namespace KWActualPrincipal348
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPrincipalEnergy339
open MeasureTheory Matrix Filter Topology
open scoped ContDiff

/-- The frozen literal raw rows and their signed normalization. -/
noncomputable def rawRows (v : SliceCorrection) (z : SpatialPoint) : Fin 8 → KWStaticKWAlgebra.Vec :=
  KWPrincipalSymbol.orderedRows 0 0 0 0 (sliceJets v.1 z) (sliceJets v.2 z)

/-- The literal right-hand density of the frozen residual. -/
noncomputable def gradientDensity (v : SliceCorrection) (z : SpatialPoint) : ℝ :=
  ∑ j : Fin 3, ∑ i : Fin 4, ∑ k : Fin 3,
    ((spatialCoordDeriv (fun q => v.1 q i k) z j)^2 +
     (spatialCoordDeriv (fun q => v.2 q i k) z j)^2)

/-- Input slots a_t..a_y, b_t..b_y of a jet pair at a spatial axis and Lie coordinate. -/
noncomputable def jetSlots (da db : KWStaticKWAlgebra.Jets) (j : Fin 3) (k : Fin 3) : Fin 8 → ℝ :=
  ![da j.succ 0 k, da j.succ 1 k, da j.succ 2 k, da j.succ 3 k,
    db j.succ 0 k, db j.succ 1 k, db j.succ 2 k, db j.succ 3 k]

private theorem bracket_zero_left (w : KWStaticKWAlgebra.Vec) :
    KWStaticKWAlgebra.bracket 0 w = 0 := by
  ext k; fin_cases k <;> simp [KWStaticKWAlgebra.bracket]

private theorem bracket_zero_right (w : KWStaticKWAlgebra.Vec) :
    KWStaticKWAlgebra.bracket w 0 = 0 := by
  ext k; fin_cases k <;> simp [KWStaticKWAlgebra.bracket]

/-- Pointwise algebra: derivative-only rows with zero time jets are the sum over the
three spatial axes of the literal symbol matrices acting on the jet slots. -/
theorem rows_slots (da db : KWStaticKWAlgebra.Jets) (ha : da 0 = 0) (hb : db 0 = 0)
    (r : Fin 8) (k : Fin 3) :
    KWPrincipalSymbol.orderedRows 0 0 0 0 da db r k =
      ∑ j : Fin 3, ∑ c : Fin 8, KWPrincipalSymbol.symbol j.succ r c * jetSlots da db j k c := by
  have ha' : ∀ i k, da 0 i k = 0 := fun i k => by simp [ha]
  have hb' : ∀ i k, db 0 i k = 0 := fun i k => by simp [hb]
  fin_cases r <;>
    simp [KWPrincipalSymbol.symbol, KWPrincipalSymbol.symbolInt, Matrix.map_apply,
      Fin.sum_univ_succ, jetSlots, KWPrincipalSymbol.orderedRows,
      KWOperatorConjugation.linearQ, KWOperatorConjugation.linearC,
      KWOperatorConjugation.linearB, KWOperatorConjugation.cov,
      KWOperatorConjugation.linearG, KWOperatorConjugation.gaugeS,
      KWStaticKWAlgebra.hodge, bracket_zero_left, bracket_zero_right, ha', hb'] <;>
    ring

/-- Each scalar component of an actual core correction is differentiable. -/
theorem component_differentiable (v : SliceCorrection) (hv : SliceCore v) (i : Fin 4) (k : Fin 3) :
    Differentiable ℝ (fun q => v.1 q i k) ∧ Differentiable ℝ (fun q => v.2 q i k) := by
  have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => v.1 q i k) :=
    (contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ (Fin 3 → ℝ) i).comp hv.1.fst)
  have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => v.2 q i k) :=
    (contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ (Fin 3 → ℝ) i).comp hv.1.snd)
  exact ⟨h1.differentiable (by simp), h2.differentiable (by simp)⟩

/-- Coordinate transport of the accepted coefficient derivatives to the actual jets. -/
theorem pd_eq (v : SliceCorrection) (hv : SliceCore v) (k j : Fin 3)
    (y : EuclideanSpace ℝ (Fin 3)) :
    KWL0EstRep.pd (actualCoefficients v k) j y =
      jetSlots (sliceJets v.1 (coord y)) (sliceJets v.2 (coord y)) j k := by
  funext c
  fin_cases c <;>
    simp [KWL0EstRep.pd, actualCoefficients, slotsAt, sliceValue, jetSlots, sliceJets] <;>
    first
    | exact coordinate_derivative _ y j ((component_differentiable v hv _ k).1 _)
    | exact coordinate_derivative _ y j ((component_differentiable v hv _ k).2 _)

theorem jetSlots_zero (j k : Fin 3) : jetSlots 0 0 j k = 0 := by
  funext c; fin_cases c <;> rfl

theorem jetSlots_dot (da db : KWStaticKWAlgebra.Jets) (j k : Fin 3) :
    jetSlots da db j k ⬝ᵥ jetSlots da db j k =
      ∑ i : Fin 4, (da j.succ i k ^ 2 + db j.succ i k ^ 2) := by
  simp only [dotProduct, jetSlots, Fin.sum_univ_eight, Fin.sum_univ_four]
  simp
  ring

theorem sliceJets_succ (A : SliceField) (z : SpatialPoint) (j : Fin 3) (i : Fin 4) (k : Fin 3) :
    sliceJets A z j.succ i k = spatialCoordDeriv (fun q => A q i k) z j := rfl

theorem sum_reorder (g : Fin 3 → Fin 4 → Fin 3 → ℝ) :
    ∑ j : Fin 3, ∑ i : Fin 4, ∑ k : Fin 3, g j i k = ∑ k : Fin 3, ∑ j : Fin 3, ∑ i : Fin 4, g j i k := by
  simp only [Fin.sum_univ_three, Fin.sum_univ_four]
  ring

theorem sliceJets_time (A : SliceField) (z : SpatialPoint) : sliceJets A z 0 = 0 := by
  funext i k; simp [sliceJets]

/-- The actual row bridge (A): actual rows at `coord y` are the accepted Dop at every k. -/
theorem row_bridge (v : SliceCorrection) (hv : SliceCore v) (y : EuclideanSpace ℝ (Fin 3))
    (r : Fin 8) (k : Fin 3) :
    rawRows v (coord y) r k =
      KWL0EstRep.Dop (fun j => KWPrincipalSymbol.symbol j.succ) (actualCoefficients v k) y r := by
  rw [rawRows, rows_slots _ _ (sliceJets_time _ _) (sliceJets_time _ _)]
  simp only [KWL0EstRep.Dop, Finset.sum_apply, Matrix.mulVec, dotProduct, pd_eq v hv]

/-- Off the topological support every actual coordinate derivative vanishes. -/
theorem deriv_off_support (v : SliceCorrection) (z : SpatialPoint)
    (hz : z ∉ tsupport (sliceValue v)) (i : Fin 4) (k j : Fin 3) :
    spatialCoordDeriv (fun q => v.1 q i k) z j = 0 ∧
      spatialCoordDeriv (fun q => v.2 q i k) z j = 0 := by
  have he : sliceValue v =ᶠ[𝓝 z] 0 := not_mem_tsupport_iff_eventuallyEq.mp hz
  have ht : Tendsto (fun s : ℝ => Function.update z j s) (𝓝 (z j)) (𝓝 z) := by
    have hc : Continuous (fun s : ℝ => Function.update z j s) :=
      continuous_const.update j continuous_id
    simpa only [Function.update_eq_self] using hc.tendsto (z j)
  have he' := he.comp_tendsto ht
  constructor
  · have h0 : (fun s => v.1 (Function.update z j s) i k) =ᶠ[𝓝 (z j)] fun _ => (0 : ℝ) :=
      he'.mono fun s hs => by
        have := congrArg (fun p => p.1 i k) hs
        simpa [sliceValue] using this
    simp only [spatialCoordDeriv]
    rw [h0.deriv_eq, deriv_const]
  · have h0 : (fun s => v.2 (Function.update z j s) i k) =ᶠ[𝓝 (z j)] fun _ => (0 : ℝ) :=
      he'.mono fun s hs => by
        have := congrArg (fun p => p.2 i k) hs
        simpa [sliceValue] using this
    simp only [spatialCoordDeriv]
    rw [h0.deriv_eq, deriv_const]

theorem sliceJets_off_support (v : SliceCorrection) (z : SpatialPoint)
    (hz : z ∉ tsupport (sliceValue v)) : sliceJets v.1 z = 0 ∧ sliceJets v.2 z = 0 := by
  constructor <;>
  · funext a i k
    refine Fin.cases ?_ (fun j => ?_) a
    · simp [sliceJets]
    · simp [sliceJets, (deriv_off_support v z hz i k j).1, (deriv_off_support v z hz i k j).2]

/-- Below/on the height face both integrands vanish (pointwise, face included). -/
theorem lhs_off_H (v : SliceCorrection) (hv : SliceCore v) (z : SpatialPoint)
    (hz : z ∉ spatialH) :
    ‖KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize (rawRows v z))‖ ^ 2 = 0 := by
  have hs : z ∉ tsupport (sliceValue v) := fun h => hz (hv.2.2 h)
  obtain ⟨h1, h2⟩ := sliceJets_off_support v z hs
  rw [KWA3OutputL2.pack_norm_sq, KWA3StaticTimeSplit.normalize_density]
  simp [KWAlignedAugmentedSource.density, rawRows, h1, h2,
    rows_slots 0 0 rfl rfl, jetSlots_zero]

theorem rhs_off_H (v : SliceCorrection) (hv : SliceCore v) (z : SpatialPoint)
    (hz : z ∉ spatialH) : gradientDensity v z = 0 := by
  have hs : z ∉ tsupport (sliceValue v) := fun h => hz (hv.2.2 h)
  simp [gradientDensity, (deriv_off_support v z hs _ _ _).1, (deriv_off_support v z hs _ _ _).2]

/-- Pointwise (F): the packed normalized density is the Lie sum of Dop dot squares. -/
theorem lhs_coord (v : SliceCorrection) (hv : SliceCore v) (y : EuclideanSpace ℝ (Fin 3)) :
    ‖KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize (rawRows v (coord y)))‖ ^ 2 =
      ∑ k : Fin 3,
        KWL0EstRep.Dop (fun j => KWPrincipalSymbol.symbol j.succ) (actualCoefficients v k) y ⬝ᵥ
          KWL0EstRep.Dop (fun j => KWPrincipalSymbol.symbol j.succ) (actualCoefficients v k) y := by
  rw [KWA3OutputL2.pack_norm_sq, KWA3StaticTimeSplit.normalize_density]
  simp only [KWAlignedAugmentedSource.density, dotProduct]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r _ => ?_
  rw [row_bridge v hv y r k, sq]

/-- Pointwise (G): the literal gradient density is the Lie/axis sum of pd dot squares. -/
theorem rhs_coord (v : SliceCorrection) (hv : SliceCore v) (y : EuclideanSpace ℝ (Fin 3)) :
    gradientDensity v (coord y) =
      ∑ k : Fin 3, ∑ j : Fin 3,
        KWL0EstRep.pd (actualCoefficients v k) j y ⬝ᵥ KWL0EstRep.pd (actualCoefficients v k) j y := by
  simp only [pd_eq v hv, jetSlots_dot, sliceJets_succ, gradientDensity]
  exact sum_reorder (fun j i k => spatialCoordDeriv (fun q => v.1 q i k) (coord y) j ^ 2 +
    spatialCoordDeriv (fun q => v.2 q i k) (coord y) j ^ 2)

theorem dop_integrable (v : SliceCorrection) (hv : SliceCore v) (k : Fin 3) :
    Integrable (fun y =>
      KWL0EstRep.Dop (fun j => KWPrincipalSymbol.symbol j.succ) (actualCoefficients v k) y ⬝ᵥ
        KWL0EstRep.Dop (fun j => KWPrincipalSymbol.symbol j.succ) (actualCoefficients v k) y) := by
  simp only [KWL0RegT1.dop_sq_expand]
  exact integrable_finset_sum _ fun a _ => integrable_finset_sum _ fun b _ =>
    KWL0RegT1.pairing_integrable _ _ (actualCoefficients_smooth v hv k)
      (actualCoefficients_compact v hv k) a b

theorem pd_integrable (v : SliceCorrection) (hv : SliceCore v) (k j : Fin 3) :
    Integrable (fun y =>
      KWL0EstRep.pd (actualCoefficients v k) j y ⬝ᵥ KWL0EstRep.pd (actualCoefficients v k) j y) := by
  simpa only [Matrix.one_mulVec] using
    KWL0RegT1.pairing_integrable (1 : Matrix (Fin 8) (Fin 8) ℝ) _
      (actualCoefficients_smooth v hv k) (actualCoefficients_compact v hv k) j j

/-- The frozen residual: actual slice principal energy identity on spatialMeasure. -/
theorem actual_principal_energy (v : SliceCorrection) (hv : SliceCore v) :
    (∫ z, ‖KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize
        (KWPrincipalSymbol.orderedRows 0 0 0 0 (sliceJets v.1 z) (sliceJets v.2 z)))‖ ^ 2
        ∂spatialMeasure) =
      ∫ z, ∑ j : Fin 3, ∑ i : Fin 4, ∑ k : Fin 3,
        ((spatialCoordDeriv (fun q => v.1 q i k) z j)^2 +
         (spatialCoordDeriv (fun q => v.2 q i k) z j)^2) ∂spatialMeasure := by
  change (∫ z, ‖KWA3OutputL2.pack (KWA3StaticTimeSplit.normalize (rawRows v z))‖ ^ 2
      ∂spatialMeasure) = ∫ z, gradientDensity v z ∂spatialMeasure
  have hemb := coord.toHomeomorph.measurableEmbedding
  unfold spatialMeasure
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (lhs_off_H v hv),
    setIntegral_eq_integral_of_forall_compl_eq_zero (rhs_off_H v hv),
    ← coord_volume.integral_comp hemb, ← coord_volume.integral_comp hemb]
  simp only [lhs_coord v hv, rhs_coord v hv]
  rw [integral_finset_sum _ fun k _ => dop_integrable v hv k,
    integral_finset_sum _ fun k _ => integrable_finset_sum _ fun j _ => pd_integrable v hv k j]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(KWPrincipalCoefficients343.coefficient_energy v hv k).2.2,
    integral_finset_sum _ fun j _ => pd_integrable v hv k j]

end KWActualPrincipal348
