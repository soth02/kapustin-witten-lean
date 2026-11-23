import CAngularCoreShellDeriv
import CAngularCoreShellBridge
import CAngularNullLimit

/-! # Ninth batch, parent interface: scalar slots, direction multiplier, a.e. derivative decomposition

Bounded coordinate projections of the actual finite-dimensional Hilbert-valued carriers
(`valSlot s : ValueL2 → Lp ℝ 2 σplus`, `derivSlot s j : AngularL2 → Lp ℝ 2 σplus`), their
convergence and their a.e. identification with the actual `coreProfile`/`angularOutput` of a core;
multiplication by the bounded direction coordinate `u_j`; the volume-a.e. decomposition of the
coordinate derivative of the smooth core shell into the radial `η₀'` lift and the `η₀/ρ` derivative
lift (positive height: accepted `spatialCoordDeriv_coreShell`; negative height: local vanishing; the
equator `{q 2 = 0}` is assumed null here and instantiated in the closed module); inner products of
real `L²` elements as integrals of products.  No integration by parts, no limit, no separation here. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularNullLimit

open MeasureTheory Measure Set Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWAngularCarrier KWValueCarrier KWAngularShellLift KWAngularCoreShell
open KWAngularCoreUnique KWRegularityImports
open scoped ENNReal ContDiff Classical

variable {v : SliceCorrection}

/-! ## 1. Scalar slot projections (bounded coordinate projections of the actual carriers) -/

/-- The scalar slot-`s` projection of a value-carrier element. -/
noncomputable def valSlot (s : Slot) (f : ValueL2) : Lp ℝ 2 σplus :=
  (EuclideanSpace.proj s : ValueVec →L[ℝ] ℝ).compLp f

/-- The scalar derivative-slot `(s, j)` projection of an angular-carrier element. -/
noncomputable def derivSlot (s : Slot) (j : Fin 3) (a : AngularL2) : Lp ℝ 2 σplus :=
  (EuclideanSpace.proj (Sum.inl (s, j)) : AngularValue →L[ℝ] ℝ).compLp a

theorem valSlot_ae_eq (s : Slot) (f : ValueL2) :
    (valSlot s f : sphere (0 : E3) 1 → ℝ) =ᵐ[σplus] fun u => f u s :=
  (EuclideanSpace.proj s : ValueVec →L[ℝ] ℝ).coeFn_compLp' f

theorem derivSlot_ae_eq (s : Slot) (j : Fin 3) (a : AngularL2) :
    (derivSlot s j a : sphere (0 : E3) 1 → ℝ) =ᵐ[σplus] fun u => a u (Sum.inl (s, j)) :=
  (EuclideanSpace.proj (Sum.inl (s, j)) : AngularValue →L[ℝ] ℝ).coeFn_compLp' a

theorem tendsto_valSlot (s : Slot) {f : ℕ → ValueL2} {g : ValueL2} (h : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => valSlot s (f n)) atTop (𝓝 (valSlot s g)) := by
  have hc := ((EuclideanSpace.proj s : ValueVec →L[ℝ] ℝ).compLpL 2 σplus).continuous
  exact (hc.tendsto g).comp h

theorem tendsto_derivSlot (s : Slot) (j : Fin 3) {a : ℕ → AngularL2} {b : AngularL2}
    (h : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun n => derivSlot s j (a n)) atTop (𝓝 (derivSlot s j b)) := by
  have hc := ((EuclideanSpace.proj (Sum.inl (s, j)) : AngularValue →L[ℝ] ℝ).compLpL 2 σplus).continuous
  exact (hc.tendsto b).comp h

theorem valSlot_zero (s : Slot) : valSlot s (0 : ValueL2) = 0 := by
  show ((EuclideanSpace.proj s : ValueVec →L[ℝ] ℝ).compLpL 2 σplus) 0 = 0
  exact map_zero _

/-- The slot projection of the actual value representative is the actual `coreProfileLp`. -/
theorem valSlot_valueRep (hv : SliceCore v) (R : ℝ) (s : Slot) :
    valSlot s (valueRep hv R) = coreProfileLp hv R s := by
  apply Lp.ext
  filter_upwards [valSlot_ae_eq s (valueRep hv R), valueRep_represents hv R,
    coreProfileLp_ae_eq hv R s] with u h1 h2 h3
  rw [h1, h3]
  have h2' : valueRep hv R u = valueOutput v R u := h2
  show valueRep hv R u s = coreProfile v R s u
  rw [h2']; rfl

/-- The derivative-slot projection of the actual angular representative is a.e. the actual
`angularOutput` derivative slot. -/
theorem derivSlot_angularRep_ae (hv : SliceCore v) (R : ℝ) (s : Slot) (j : Fin 3) :
    (derivSlot s j (angularRep hv R) : sphere (0 : E3) 1 → ℝ)
      =ᵐ[σplus] fun u => angularOutput v R u (Sum.inl (s, j)) := by
  filter_upwards [derivSlot_ae_eq s j (angularRep hv R), angularRep_represents hv R] with u h1 h2
  rw [h1]
  have h2' : angularRep hv R u = angularOutput v R u := h2
  show angularRep hv R u (Sum.inl (s, j)) = _
  rw [h2']

/-! ## 2. Multiplication by the bounded direction coordinate -/

theorem dir_coord_abs_le_one (u : sphere (0 : E3) 1) (j : Fin 3) : |(u : E3) j| ≤ 1 := by
  have h1 : ‖(u : E3) j‖ ≤ ‖(u : E3)‖ := PiLp.norm_apply_le (u : E3) j
  have h2 : ‖(u : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 u.2
  rw [Real.norm_eq_abs] at h1
  linarith

theorem dirCoord_continuous (j : Fin 3) : Continuous (fun u : sphere (0 : E3) 1 => (u : E3) j) :=
  (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp continuous_subtype_val

theorem memLp_dirMul (j : Fin 3) (φ : Lp ℝ 2 σplus) :
    MemLp (fun u : sphere (0 : E3) 1 => (u : E3) j * φ u) 2 σplus := by
  refine (Lp.memLp φ).of_le ((dirCoord_continuous j).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable φ)) (Eventually.of_forall fun u => ?_)
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (dir_coord_abs_le_one u j)

/-- `u ↦ u_j · φ(u)` as an actual `Lp ℝ 2 σplus` element. -/
noncomputable def dirMulLp (j : Fin 3) (φ : Lp ℝ 2 σplus) : Lp ℝ 2 σplus :=
  (memLp_dirMul j φ).toLp _

theorem dirMulLp_ae_eq (j : Fin 3) (φ : Lp ℝ 2 σplus) :
    (dirMulLp j φ : sphere (0 : E3) 1 → ℝ) =ᵐ[σplus] fun u : sphere (0 : E3) 1 => (u : E3) j * φ u :=
  MemLp.coeFn_toLp _

theorem norm_dirMulLp_le (j : Fin 3) (φ : Lp ℝ 2 σplus) : ‖dirMulLp j φ‖ ≤ ‖φ‖ := by
  rw [dirMulLp, Lp.norm_toLp, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top φ) (eLpNorm_mono_ae (Eventually.of_forall fun u => ?_))
  simp only [norm_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (dir_coord_abs_le_one u j)

theorem tendsto_dirMulLp_zero (j : Fin 3) {φ : ℕ → Lp ℝ 2 σplus} (h : Tendsto φ atTop (𝓝 0)) :
    Tendsto (fun n => dirMulLp j (φ n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at h ⊢
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => norm_dirMulLp_le j (φ n)) h

/-! ## 3. The two angular profiles of the derivative and the volume-a.e. decomposition -/

/-- Angular profile of the radial (`η₀'`) term: `u ↦ u_j · coreProfile v R s u`. -/
noncomputable def radialProfile (v : SliceCorrection) (R : ℝ) (s : Slot) (j : Fin 3) :
    sphere (0 : E3) 1 → ℝ := fun u => (u : E3) j * coreProfile v R s u

/-- Angular profile of the `η₀/ρ` term: the actual derivative slot of `angularOutput`. -/
noncomputable def derivProfile (v : SliceCorrection) (R : ℝ) (s : Slot) (j : Fin 3) :
    sphere (0 : E3) 1 → ℝ := fun u => angularOutput v R u (Sum.inl (s, j))

theorem radialProfile_measurable (hv : SliceCore v) (R : ℝ) (s : Slot) (j : Fin 3) :
    Measurable (radialProfile v R s j) :=
  ((dirCoord_continuous j).mul (coreProfile_continuous hv R s)).measurable

theorem derivProfile_measurable (hv : SliceCore v) (R : ℝ) (s : Slot) (j : Fin 3) :
    Measurable (derivProfile v R s j) :=
  (EuclideanSpace.proj (Sum.inl (s, j)) : AngularValue →L[ℝ] ℝ).continuous.measurable.comp
    (angularOutput_measurable_dir hv R)

/-- Positive height: the accepted derivative identity, read as the sum of the two lifts. -/
theorem spatialCoordDeriv_coreShell_eq_of_pos (hv : SliceCore v) {R : ℝ} (s : Slot) {q : SpatialPoint}
    (hq : 0 < q 2) (j : Fin 3) :
    spatialCoordDeriv (coreShell v R s) q j
      = liftGen (deriv η₀) (radialProfile v R s j) q + liftD η₀ (derivProfile v R s j) q := by
  rw [spatialCoordDeriv_coreShell hv s q hq j, liftD_apply]
  unfold liftGen radialProfile derivProfile
  rw [dif_pos (show q ∈ spatialH from hq), dif_pos (show q ∈ spatialH from hq)]
  show _ = deriv η₀ (rad q) * ((dirOf q hq : E3) j * valueOutput v R (dirOf q hq) s) + _
  ring

theorem eventually_update_height_neg (q : SpatialPoint) (hq : q 2 < 0) (j : Fin 3) :
    ∀ᶠ t in 𝓝 (q j), Function.update q j t 2 < 0 := by
  by_cases hj : j = 2
  · subst hj
    simp only [Function.update_self]
    exact eventually_lt_nhds hq
  · simp only [Function.update_of_ne (Ne.symm hj)]
    exact Eventually.of_forall (fun _ => hq)

/-- Negative height: the shell vanishes on a neighbourhood of the coordinate line, so the
coordinate derivative is zero. -/
theorem spatialCoordDeriv_coreShell_eq_zero_of_neg (R : ℝ) (s : Slot) {q : SpatialPoint}
    (hq : q 2 < 0) (j : Fin 3) : spatialCoordDeriv (coreShell v R s) q j = 0 := by
  have hfe : (fun t : ℝ => coreShell v R s (Function.update q j t)) =ᶠ[𝓝 (q j)] fun _ => (0:ℝ) :=
    (eventually_update_height_neg q hq j).mono
      (fun t ht => coreShell_eq_zero_of_not_pos (not_lt.2 ht.le))
  unfold spatialCoordDeriv
  rw [hfe.deriv_eq]
  exact deriv_const _ _

/-- **Volume-a.e. decomposition of the coordinate derivative of the smooth core shell.**  The
equator `{q 2 = 0}` is taken null as an explicit hypothesis (instantiated in the closed module). -/
theorem spatialCoordDeriv_coreShell_ae_eq (hv : SliceCore v) (R : ℝ) (s : Slot) (j : Fin 3)
    (hnull : (volume : Measure SpatialPoint) {q | q 2 = 0} = 0) :
    (fun q => spatialCoordDeriv (coreShell v R s) q j) =ᵐ[(volume : Measure SpatialPoint)]
      fun q => liftGen (deriv η₀) (radialProfile v R s j) q + liftD η₀ (derivProfile v R s j) q := by
  have h : ∀ᵐ q ∂(volume : Measure SpatialPoint), q 2 ≠ 0 := by
    rw [ae_iff]
    simpa using hnull
  filter_upwards [h] with q hq
  rcases lt_or_gt_of_ne hq with hneg | hpos
  · rw [spatialCoordDeriv_coreShell_eq_zero_of_neg R s hneg j]
    have hn : q ∉ spatialH := not_lt.2 hneg.le
    rw [liftGen_eq_zero_of_not_mem _ _ hn, liftD, liftGen_eq_zero_of_not_mem _ _ hn, add_zero]
  · exact spatialCoordDeriv_coreShell_eq_of_pos hv s hpos j

/-- Both lifts vanish off `spatialH`, so their sum against any `ψ` integrates the same over the full
volume and over `spatialMeasure`. -/
theorem integral_liftPair_mul (g₁ g₂ : ℝ → ℝ) (φ₁ φ₂ : sphere (0 : E3) 1 → ℝ) (ψ : SpatialPoint → ℝ) :
    ∫ z, (liftGen g₁ φ₁ z + liftGen g₂ φ₂ z) * ψ z ∂(volume : Measure SpatialPoint)
      = ∫ z, (liftGen g₁ φ₁ z + liftGen g₂ φ₂ z) * ψ z ∂KWA3SliceMeasure.spatialMeasure := by
  rw [spatialMeasure_eq]
  symm
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun z hz => by rw [liftGen_eq_zero_of_not_mem g₁ φ₁ hz, liftGen_eq_zero_of_not_mem g₂ φ₂ hz,
      add_zero, zero_mul])

/-! ## 4. The actual `L²(spatialMeasure)` elements of the two derivative terms -/

/-- The radial `η₀'` term as the accepted generic lift of `dirMulLp j (coreProfileLp)`. -/
theorem liftGenLp_dirMul_coreProfile_ae_eq (hg : Measurable (deriv η₀)) (hfin : cVE (deriv η₀) < (⊤ : ℝ≥0∞))
    (hv : SliceCore v) (R : ℝ) (s : Slot) (j : Fin 3) :
    (liftGenLp hg hfin (dirMulLp j (coreProfileLp hv R s)) : SpatialPoint → ℝ)
      =ᵐ[KWA3SliceMeasure.spatialMeasure] liftGen (deriv η₀) (radialProfile v R s j) := by
  have h1 : (liftGenLp hg hfin (dirMulLp j (coreProfileLp hv R s)) : SpatialPoint → ℝ)
      =ᵐ[KWA3SliceMeasure.spatialMeasure] liftGen (deriv η₀) (rep (dirMulLp j (coreProfileLp hv R s))) :=
    MemLp.coeFn_toLp _
  have h2 : rep (dirMulLp j (coreProfileLp hv R s)) =ᵐ[σplus] radialProfile v R s j := by
    filter_upwards [rep_ae_eq (dirMulLp j (coreProfileLp hv R s)),
      dirMulLp_ae_eq j (coreProfileLp hv R s), coreProfileLp_ae_eq hv R s] with u e1 e2 e3
    rw [← e1, e2]
    show (u : E3) j * (coreProfileLp hv R s) u = (u : E3) j * coreProfile v R s u
    rw [e3]
  exact h1.trans (liftGen_ae_eq_of_ae_eq hg (rep_measurable _) (radialProfile_measurable hv R s j) h2)

/-- The `η₀/ρ` term as the accepted derivative lift of `derivSlot s j (angularRep hv R)`. -/
theorem liftD₀_derivSlot_angularRep_ae_eq (hv : SliceCore v) (R : ℝ) (s : Slot) (j : Fin 3) :
    (liftD₀ (derivSlot s j (angularRep hv R)) : SpatialPoint → ℝ)
      =ᵐ[KWA3SliceMeasure.spatialMeasure] liftD η₀ (derivProfile v R s j) := by
  have h1 := liftDLp_ae_eq η₀_admissible (derivSlot s j (angularRep hv R))
  have h2 : rep (derivSlot s j (angularRep hv R)) =ᵐ[σplus] derivProfile v R s j :=
    (rep_ae_eq _).symm.trans (derivSlot_angularRep_ae hv R s j)
  exact h1.trans (liftGen_ae_eq_of_ae_eq η₀_admissible.measurable_div (rep_measurable _)
    (derivProfile_measurable hv R s j) h2)

/-! ## 5. Real `L²` inner products as integrals of products -/

theorem inner_eq_integral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} (X Y : Lp ℝ 2 μ) :
    @inner ℝ _ _ X Y = ∫ x, X x * Y x ∂μ := by
  rw [L2.inner_def]
  congr 1
  funext x
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem integrable_mul_of_Lp {α : Type*} [MeasurableSpace α] {μ : Measure α} (X Y : Lp ℝ 2 μ) :
    Integrable (fun x => X x * Y x) μ := by
  have := L2.integrable_inner (𝕜 := ℝ) X Y
  refine this.congr (Eventually.of_forall fun x => ?_)
  simp only [RCLike.inner_apply, conj_trivial]
  ring

end KWAngularNullLimit

#print axioms KWAngularNullLimit.valSlot_valueRep
#print axioms KWAngularNullLimit.derivSlot_angularRep_ae
#print axioms KWAngularNullLimit.norm_dirMulLp_le
#print axioms KWAngularNullLimit.spatialCoordDeriv_coreShell_ae_eq
#print axioms KWAngularNullLimit.liftGenLp_dirMul_coreProfile_ae_eq
#print axioms KWAngularNullLimit.liftD₀_derivSlot_angularRep_ae_eq
#print axioms KWAngularNullLimit.inner_eq_integral_mul
