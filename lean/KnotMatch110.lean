/-
KnotMatch110 — exported theorems of KNOT-MODEL-MATCH-Lean (job knot-model-match-lean-110).
See `KnotModel110` for the definitions and STATEMENT.md for the frozen statement.
-/
import KnotModel110

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace KWKnotModel110

open MeasureTheory Set Finset
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWStaticKWAlgebra KWAngularOperator
open KWRegularityImports KWCSliceJets
open scoped ContDiff

/-! ## 5. Gauge algebra -/

theorem knotGauge_sq (a p : ℝ) (ha : 0 < a) (hp : p = a ∨ p = -a) (k : Fin 3) :
    knotGauge a p k ^ 2 = 1 := by
  rw [sq]; exact knotGauge_mul_self a p ha hp k

theorem gaugeVec_gaugeVec (a p : ℝ) (ha : 0 < a) (hp : p = a ∨ p = -a) (v : Vec) :
    gaugeVec a p (gaugeVec a p v) = v := by
  funext k; simp only [gaugeVec]; rw [← mul_assoc, knotGauge_mul_self a p ha hp k, one_mul]

theorem spatialA_eq (a p : ℝ) (ha : 0 < a) (hp : p = a ∨ p = -a) (z : SpatialPoint) (i : Fin 4) :
    spatialA (tauInv p z) i = gaugeVec a p (knotA p z i) := by
  rw [knotA_eq a p ha hp, gaugeVec_gaugeVec a p ha hp]

theorem spatialPhi_eq (a p : ℝ) (ha : 0 < a) (hp : p = a ∨ p = -a) (z : SpatialPoint) (i : Fin 4) :
    spatialPhi (tauInv p z) i = gaugeVec a p (knotPhi p z i) := by
  rw [knotPhi_eq a p ha hp, gaugeVec_gaugeVec a p ha hp]

/-! ## 6. Row equivariance -/

section rows
variable (a p : ℝ) (ha : 0 < a) (hp : p = a ∨ p = -a) (u : SliceCorrection) (z : SpatialPoint)

theorem gauge_add (x y : Vec) : gaugeVec a p x + gaugeVec a p y = gaugeVec a p (x + y) := by
  funext k; simp only [gaugeVec, Pi.add_apply]; ring

theorem gauge_sub (x y : Vec) : gaugeVec a p x - gaugeVec a p y = gaugeVec a p (x - y) := by
  funext k; simp only [gaugeVec, Pi.sub_apply]; ring

include ha hp in
/-- g_p ∈ SO(3) commutes with the cross-product bracket. -/
theorem bracket_gauge (x y : Vec) :
    bracket (gaugeVec a p x) (gaugeVec a p y) = gaugeVec a p (bracket x y) := by
  have he : p / a * (p / a) = 1 := by
    simpa [knotGauge] using knotGauge_mul_self a p ha hp 1
  funext k
  fin_cases k <;> simp [bracket, gaugeVec, knotGauge]
  all_goals first | linear_combination (x 1 * y 2 - x 2 * y 1) * he | ring

include ha hp in
theorem covA_pull (i l : Fin 4) :
    covA (knotPull a p u) (tauInv p z) i l = gaugeVec a p (covAW (knotA p) u z i l) := by
  rw [covA, covAW, partialA_pull, aAt_pull, tau_tauInv, spatialA_eq a p ha hp,
    bracket_gauge a p ha hp, gauge_add]

include ha hp in
theorem covB_pull (i l : Fin 4) :
    covB (knotPull a p u) (tauInv p z) i l = gaugeVec a p (covBW (knotA p) u z i l) := by
  rw [covB, covBW, partialB_pull, bAt_pull, tau_tauInv, spatialA_eq a p ha hp,
    bracket_gauge a p ha hp, gauge_add]

include ha hp in
theorem rowC_pull (i j : Fin 4) :
    rowC (knotPull a p u) (tauInv p z) i j = gaugeVec a p (rowCW (knotA p) (knotPhi p) u z i j) := by
  rw [rowC, rowCW, covA_pull a p ha hp, covA_pull a p ha hp, bAt_pull, bAt_pull, tau_tauInv,
    spatialPhi_eq a p ha hp, spatialPhi_eq a p ha hp, bracket_gauge a p ha hp,
    bracket_gauge a p ha hp, gauge_sub, gauge_sub, gauge_sub]

include ha hp in
theorem rowB_pull (i j : Fin 4) :
    rowB (knotPull a p u) (tauInv p z) i j = gaugeVec a p (rowBW (knotA p) (knotPhi p) u z i j) := by
  rw [rowB, rowBW, covB_pull a p ha hp, covB_pull a p ha hp, aAt_pull, aAt_pull, tau_tauInv,
    spatialPhi_eq a p ha hp, spatialPhi_eq a p ha hp, bracket_gauge a p ha hp,
    bracket_gauge a p ha hp, gauge_sub, gauge_add, gauge_sub]

include ha hp in
theorem rowG_pull :
    rowG (knotPull a p u) (tauInv p z) = gaugeVec a p (rowGW (knotA p) (knotPhi p) u z) := by
  have h2 : ∀ i, bracket (aAt (knotPull a p u) (tauInv p z) i) (spatialPhi (tauInv p z) i)
      = gaugeVec a p (bracket (aAt u z i) (knotPhi p z i)) := fun i => by
    rw [aAt_pull, tau_tauInv, spatialPhi_eq a p ha hp, bracket_gauge a p ha hp]
  funext k
  simp only [rowG, rowGW, covB_pull a p ha hp, h2, gaugeVec]
  simp only [← mul_add, ← Finset.mul_sum]; ring

include ha hp in
theorem rowS_pull :
    rowS (knotPull a p u) (tauInv p z) = gaugeVec a p (rowSW (knotA p) (knotPhi p) u z) := by
  have h2 : ∀ i, bracket (spatialPhi (tauInv p z) i) (bAt (knotPull a p u) (tauInv p z) i)
      = gaugeVec a p (bracket (knotPhi p z i) (bAt u z i)) := fun i => by
    rw [bAt_pull, tau_tauInv, spatialPhi_eq a p ha hp, bracket_gauge a p ha hp]
  funext k
  simp only [rowS, rowSW, covA_pull a p ha hp, h2, gaugeVec]
  simp only [← mul_add, ← Finset.mul_sum]

include ha hp in
theorem origRows_pull (r : Fin 8) (k : Fin 3) :
    origRows (knotPull a p u) (tauInv p z) r k
      = knotGauge a p k * rowsWith (knotA p) (knotPhi p) u z r k := by
  fin_cases r <;>
    simp [origRows, rowsWith, rowC_pull a p ha hp, rowB_pull a p ha hp, rowG_pull a p ha hp,
      rowS_pull a p ha hp, gaugeVec] <;> ring

end rows

/-! ## 7. Pointwise conjugation (first test) -/

/-- **Pointwise conjugation.** `H_{1,p,c_p} u (z) = (id₈ ⊗ g_p) origOutput (T_p^{-1} u) (τ_p^{-1} z)`. -/
theorem knotH_apply_eq (a p : ℝ) (ha : 0 < a) (hp : p = a ∨ p = -a) (u : SliceCorrection)
    (z : SpatialPoint) (q : Fin 8 × Fin 3) :
    knotH p u z q = knotGauge a p q.2 * origOutput (knotPull a p u) (tauInv p z) q := by
  obtain ⟨r, k⟩ := q
  rw [origOutput_apply, origRows_pull a p ha hp, ← mul_assoc, knotGauge_mul_self a p ha hp, one_mul]
  rfl

/-! ## 8. Norms, densities, translation invariance -/

theorem norm_knotH (a p : ℝ) (ha : 0 < a) (hp : p = a ∨ p = -a) (u : SliceCorrection) (z : SpatialPoint) :
    ‖knotH p u z‖ = ‖origOutput (knotPull a p u) (tauInv p z)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [knotH_apply_eq a p ha hp, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, mul_pow,
    knotGauge_sq a p ha hp, one_mul]

theorem fieldSpatialDensity_pull (a p : ℝ) (ha : 0 < a) (hp : p = a ∨ p = -a) (A : SliceField)
    (z : SpatialPoint) :
    KWA3SliceEnergy.fieldSpatialDensity (fun q => gaugeFields a p (A (tau p q))) z
      = KWA3SliceEnergy.fieldSpatialDensity A (tau p z) := by
  unfold KWA3SliceEnergy.fieldSpatialDensity
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
  have hd : ∀ axis : Fin 3, spatialCoordDeriv (fun q => knotGauge a p k * A (tau p q) i k) z axis
      = knotGauge a p k * spatialCoordDeriv (fun q => A q i k) (tau p z) axis := fun axis =>
    spatialCoordDeriv_pull (knotGauge a p k) p (fun q => A q i k) z axis
  simp only [gaugeFields, gaugeVec, hd, mul_pow, knotGauge_sq a p ha hp k, one_mul, mul_div_assoc,
    tau_two]

theorem spatialDensity_pull (a p : ℝ) (ha : 0 < a) (hp : p = a ∨ p = -a) (u : SliceCorrection)
    (z : SpatialPoint) :
    KWA3SliceEnergy.spatialDensity (knotPull a p u) z = KWA3SliceEnergy.spatialDensity u (tau p z) := by
  unfold KWA3SliceEnergy.spatialDensity
  rw [knotPull, fieldSpatialDensity_pull a p ha hp, fieldSpatialDensity_pull a p ha hp]

theorem measurableSet_spatialH : MeasurableSet spatialH :=
  measurableSet_lt measurable_const (measurable_pi_apply 2)

/-- τ_p preserves `spatialMeasure = volume.restrict {0 < y}` (translation in `x` only). -/
theorem integral_tau (p : ℝ) (f : SpatialPoint → ℝ) :
    (∫ z, f (tau p z) ∂spatialMeasure) = ∫ z, f z ∂spatialMeasure := by
  unfold spatialMeasure
  rw [← integral_indicator measurableSet_spatialH, ← integral_indicator measurableSet_spatialH]
  have h : (spatialH.indicator fun z => f (tau p z)) = fun z => spatialH.indicator f (z + knotShift p) := by
    funext z
    have hz : (z ∈ spatialH) ↔ (z + knotShift p ∈ spatialH) := by
      simp only [spatialH, Set.mem_setOf_eq]
      rw [show (z + knotShift p) 2 = z 2 from tau_two p z]
    by_cases hm : z ∈ spatialH
    · rw [indicator_of_mem hm, indicator_of_mem (hz.mp hm)]; rfl
    · rw [indicator_of_not_mem hm, indicator_of_not_mem (fun h => hm (hz.mpr h))]
  rw [h, integral_add_right_eq_self (fun z => spatialH.indicator f z) (knotShift p)]

/-! ## 9. SliceCore preservation -/

theorem sliceCore_pull (a p : ℝ) (u : SliceCorrection) (hu : SliceCore u) :
    SliceCore (knotPull a p u) := by
  have htau : ContDiff ℝ (∞ : WithTop ℕ∞) (tau p) := contDiff_id.add contDiff_const
  have hsupp : Function.support (sliceValue (knotPull a p u)) ⊆
      tau p ⁻¹' Function.support (sliceValue u) := by
    intro z hz
    simp only [Set.mem_preimage, Function.mem_support]
    intro h0
    apply hz
    have h1 : u.1 (tau p z) = 0 := congrArg Prod.fst h0
    have h2 : u.2 (tau p z) = 0 := congrArg Prod.snd h0
    simp only [sliceValue, knotPull, h1, h2]
    ext <;> simp [gaugeFields, gaugeVec]
  have hts : tsupport (sliceValue (knotPull a p u)) ⊆ tau p ⁻¹' tsupport (sliceValue u) :=
    closure_minimal (hsupp.trans (Set.preimage_mono subset_closure))
      (isClosed_closure.preimage (continuous_id.add continuous_const))
  refine ⟨?_, ?_, ?_⟩
  · have hc := hu.1
    have h1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => u.1 (tau p z)) :=
      contDiff_fst.comp (hc.comp htau)
    have h2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => u.2 (tau p z)) :=
      contDiff_snd.comp (hc.comp htau)
    have g1 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => gaugeFields a p (u.1 (tau p z))) :=
      contDiff_pi.2 fun i => contDiff_pi.2 fun k =>
        contDiff_const.mul ((contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ (Fin 3 → ℝ) i).comp h1))
    have g2 : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => gaugeFields a p (u.2 (tau p z))) :=
      contDiff_pi.2 fun i => contDiff_pi.2 fun k =>
        contDiff_const.mul ((contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ (Fin 3 → ℝ) i).comp h2))
    exact g1.prodMk g2
  · refine IsCompact.of_isClosed_subset
      (hu.2.1.image (continuous_id.sub continuous_const : Continuous fun z : SpatialPoint => z - knotShift p))
      isClosed_closure ?_
    intro z hz
    exact ⟨tau p z, hts hz, by simp [tau]⟩
  · intro z hz
    have h := hu.2.2 (hts hz)
    simp only [spatialH, Set.mem_setOf_eq] at h ⊢
    rwa [tau_two] at h

/-! ## 10. Exported theorems -/

/-- **KNOT-MODEL-MATCH-Lean, conditional form.** With the accepted 036 estimate at `CZ` as the named hypothesis
`hPhys`: T_p^{-1} maps SliceCore into SliceCore, both energies transfer exactly, and
‖u‖_E3 ≤ sqrt(1+8CZ) ‖H_{1,p,c_p} u‖₂ (squared and square-root forms). -/
theorem knot_model_match_of_bound110 (a p CZ : ℝ) (ha : 0 < a) (hp : p = a ∨ p = -a)
    (hPhys : ∀ w : SliceCorrection, SliceCore w →
      (∫ z, KWA3SliceEnergy.spatialDensity w z ∂spatialMeasure)
        ≤ (1 + 8 * CZ) * ∫ z, ‖origOutput w z‖ ^ 2 ∂spatialMeasure)
    (u : SliceCorrection) (hu : SliceCore u) :
    SliceCore (knotPull a p u) ∧
    (∫ z, KWA3SliceEnergy.spatialDensity u z ∂spatialMeasure)
        = ∫ z, KWA3SliceEnergy.spatialDensity (knotPull a p u) z ∂spatialMeasure ∧
    (∫ z, ‖knotH p u z‖ ^ 2 ∂spatialMeasure) = ∫ z, ‖origOutput (knotPull a p u) z‖ ^ 2 ∂spatialMeasure ∧
    (∫ z, KWA3SliceEnergy.spatialDensity u z ∂spatialMeasure)
        ≤ (1 + 8 * CZ) * ∫ z, ‖knotH p u z‖ ^ 2 ∂spatialMeasure ∧
    Real.sqrt (∫ z, KWA3SliceEnergy.spatialDensity u z ∂spatialMeasure)
        ≤ Real.sqrt (1 + 8 * CZ) * Real.sqrt (∫ z, ‖knotH p u z‖ ^ 2 ∂spatialMeasure) := by
  have hcore := sliceCore_pull a p u hu
  have hE : (∫ z, KWA3SliceEnergy.spatialDensity u z ∂spatialMeasure)
      = ∫ z, KWA3SliceEnergy.spatialDensity (knotPull a p u) z ∂spatialMeasure := by
    simp only [spatialDensity_pull a p ha hp]
    exact (integral_tau p (KWA3SliceEnergy.spatialDensity u)).symm
  have hH : (∫ z, ‖knotH p u z‖ ^ 2 ∂spatialMeasure)
      = ∫ z, ‖origOutput (knotPull a p u) z‖ ^ 2 ∂spatialMeasure := by
    simp only [norm_knotH a p ha hp, tauInv]
    exact integral_tau (-p) (fun z => ‖origOutput (knotPull a p u) z‖ ^ 2)
  have hB : (∫ z, KWA3SliceEnergy.spatialDensity u z ∂spatialMeasure)
      ≤ (1 + 8 * CZ) * ∫ z, ‖knotH p u z‖ ^ 2 ∂spatialMeasure := by
    rw [hE, hH]; exact hPhys _ hcore
  refine ⟨hcore, hE, hH, hB, ?_⟩
  rw [← Real.sqrt_mul' _ (integral_nonneg (fun z => sq_nonneg ‖knotH p u z‖))]
  exact Real.sqrt_le_sqrt hB

/-- **KNOT-MODEL-MATCH-Lean.** Named hypothesis of exactly the accepted 036 type. -/
theorem knot_model_match110
    (hPhys036 : ∃ CZ : ℝ, 0 ≤ CZ ∧ ∀ w : SliceCorrection, SliceCore w →
      (∫ z, KWA3SliceEnergy.spatialDensity w z ∂spatialMeasure)
        ≤ (1 + 8 * CZ) * ∫ z, ‖origOutput w z‖ ^ 2 ∂spatialMeasure) :
    ∃ CZ : ℝ, 0 ≤ CZ ∧ ∀ a p : ℝ, 0 < a → (p = a ∨ p = -a) → ∀ u : SliceCorrection, SliceCore u →
      SliceCore (knotPull a p u) ∧
      (∫ z, KWA3SliceEnergy.spatialDensity u z ∂spatialMeasure)
          = ∫ z, KWA3SliceEnergy.spatialDensity (knotPull a p u) z ∂spatialMeasure ∧
      (∫ z, ‖knotH p u z‖ ^ 2 ∂spatialMeasure) = ∫ z, ‖origOutput (knotPull a p u) z‖ ^ 2 ∂spatialMeasure ∧
      (∫ z, KWA3SliceEnergy.spatialDensity u z ∂spatialMeasure)
          ≤ (1 + 8 * CZ) * ∫ z, ‖knotH p u z‖ ^ 2 ∂spatialMeasure ∧
      Real.sqrt (∫ z, KWA3SliceEnergy.spatialDensity u z ∂spatialMeasure)
          ≤ Real.sqrt (1 + 8 * CZ) * Real.sqrt (∫ z, ‖knotH p u z‖ ^ 2 ∂spatialMeasure) := by
  obtain ⟨CZ, hCZ, h⟩ := hPhys036
  exact ⟨CZ, hCZ, fun a p ha hp u hu => knot_model_match_of_bound110 a p CZ ha hp h u hu⟩

/-- **KNOT-MODEL-MATCH-Lean, discharged** by the accepted Lean 036 theorem. -/
theorem knot_model_match_actual110 :
    ∃ CZ : ℝ, 0 ≤ CZ ∧ ∀ a p : ℝ, 0 < a → (p = a ∨ p = -a) → ∀ u : SliceCorrection, SliceCore u →
      SliceCore (knotPull a p u) ∧
      (∫ z, KWA3SliceEnergy.spatialDensity u z ∂spatialMeasure)
          = ∫ z, KWA3SliceEnergy.spatialDensity (knotPull a p u) z ∂spatialMeasure ∧
      (∫ z, ‖knotH p u z‖ ^ 2 ∂spatialMeasure) = ∫ z, ‖origOutput (knotPull a p u) z‖ ^ 2 ∂spatialMeasure ∧
      (∫ z, KWA3SliceEnergy.spatialDensity u z ∂spatialMeasure)
          ≤ (1 + 8 * CZ) * ∫ z, ‖knotH p u z‖ ^ 2 ∂spatialMeasure ∧
      Real.sqrt (∫ z, KWA3SliceEnergy.spatialDensity u z ∂spatialMeasure)
          ≤ Real.sqrt (1 + 8 * CZ) * Real.sqrt (∫ z, ‖knotH p u z‖ ^ 2 ∂spatialMeasure) :=
  knot_model_match110 KWPhysEnergy036.actual_physical_estimate036

end KWKnotModel110
