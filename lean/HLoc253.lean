import AOTyped253

/-! Job 253 (late attempt): discharge the named row `HLoc` (first-order locality of `H0Rows`). -/

set_option autoImplicit false
set_option maxHeartbeats 2000000

noncomputable section

namespace KWEnergyStepC3AOTyped253

open Filter Topology

theorem coeff_evZero (w : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint)
    (hz : z ∉ tsupport (KWA3SliceCore.sliceValue w)) (s : KWRegularityImports.Slot) :
    (fun q => KWCSliceJets.sliceCoefficient w q s) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
  have h := (not_mem_tsupport_iff_eventuallyEq).1 hz
  filter_upwards [h] with q hq
  have e1 : w.1 q = 0 := congrArg Prod.fst hq
  have e2 : w.2 q = 0 := congrArg Prod.snd hq
  unfold KWCSliceJets.sliceCoefficient
  split_ifs <;> simp [e1, e2]

theorem deriv_zero_off (w : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint)
    (hz : z ∉ tsupport (KWA3SliceCore.sliceValue w)) (s : KWRegularityImports.Slot) (j : Fin 3) :
    KWA3StaticSlices.spatialCoordDeriv (fun q => KWCSliceJets.sliceCoefficient w q s) z j = 0 := by
  unfold KWA3StaticSlices.spatialCoordDeriv
  have ht : Tendsto (fun t : ℝ => Function.update z j t) (𝓝 (z j)) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => Function.update z j t) := continuous_const.update j continuous_id
    simpa [Function.update_eq_self] using hc.tendsto (z j)
  have hev := (coeff_evZero w z hz s).comp_tendsto ht
  show deriv (fun t => KWCSliceJets.sliceCoefficient w (Function.update z j t) s) (z j) = 0
  have h2 := Filter.EventuallyEq.deriv_eq hev
  simp only [Function.comp_def] at h2
  rw [h2]
  simp

theorem value_zero_off (w : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint)
    (hz : z ∉ tsupport (KWA3SliceCore.sliceValue w)) (s : KWRegularityImports.Slot) :
    KWCSliceJets.sliceCoefficient w z s = 0 :=
  (coeff_evZero w z hz s).self_of_nhds

theorem H0Density_off (w : KWA3StaticSlices.SliceCorrection) (z : KWA3StaticSlices.SpatialPoint)
    (hz : z ∉ tsupport (KWA3SliceCore.sliceValue w)) : KWLeafO112.H0Density w z = 0 := by
  have hd : ∀ (j : Fin 3) (s : KWRegularityImports.Slot), KWAngularOperator.derivAt w z j s = 0 :=
    fun j s => deriv_zero_off w z hz s j
  have hv : ∀ s : KWRegularityImports.Slot, KWAngularOperator.valueAt w z s = 0 :=
    fun s => value_zero_off w z hz s
  have hpA : ∀ l i, KWAngularOperator.partialA w z l i = 0 := by
    intro l i; funext k
    fin_cases i <;> simp [KWAngularOperator.partialA, KWAngularOperator.derivAt, deriv_zero_off w z hz]
  have hpB : ∀ l i, KWAngularOperator.partialB w z l i = 0 := by
    intro l i; funext k
    fin_cases i <;> simp [KWAngularOperator.partialB, KWAngularOperator.derivAt, deriv_zero_off w z hz]
  have ha : ∀ l, KWAngularOperator.aAt w z l = 0 := by
    intro l; funext k; simp [KWAngularOperator.aAt, KWAngularOperator.valueAt, value_zero_off w z hz]
  have hb : ∀ l, KWAngularOperator.bAt w z l = 0 := by
    intro l; funext k; simp [KWAngularOperator.bAt, KWAngularOperator.valueAt, value_zero_off w z hz]
  have hbr0 : ∀ x : Fin 3 → ℝ, KWStaticKWAlgebra.bracket 0 x = 0 := by
    intro x; funext k; fin_cases k <;> simp [KWStaticKWAlgebra.bracket]
  have hbr1 : ∀ x : Fin 3 → ℝ, KWStaticKWAlgebra.bracket x 0 = 0 := by
    intro x; funext k; fin_cases k <;> simp [KWStaticKWAlgebra.bracket]
  have hrows : ∀ r k, KWLeafO112.H0Rows w z r k = 0 := by
    intro r k
    fin_cases r <;>
      simp [KWLeafO112.H0Rows, KWLeafO112.rowsWith, KWLeafO112.rowCW, KWLeafO112.rowBW, KWLeafO112.rowGW,
        KWLeafO112.rowSW, KWLeafO112.covAW, KWLeafO112.covBW, KWLeafO112.frozenA, hpA, hpB, ha, hb, hbr0, hbr1]
  unfold KWLeafO112.H0Density
  simp [hrows]

/-- **`HLoc` proved** for every open-strip data: the strip is open when `D` is a D1 disk. -/
theorem HLoc_of_open (D : Set (ℝ × ℝ)) (dD : ℝ) (θ : KWA3StaticSlices.SpatialPoint → ℝ) :
    HLoc D dD θ := by
  intro v _hv hsupp z hz
  apply H0Density_off
  intro hzt
  have hsub := closure_mono (KWLeafO134.gauge_supp θ v)
  exact hz (hsupp (hsub hzt))

/-- The split binder without `HLoc`: per D1 disk, H-θ ∧ H-AO only. -/
def AOSplit2 (d : KWTargetApproximation.Data) : Prop :=
  ∀ D : Set (ℝ × ℝ), KWEnergyStepC3S11Lean245.diskD1 d D →
    ∃ (dD : ℝ) (θ : KWA3StaticSlices.SpatialPoint → ℝ) (L c : ℝ), HTheta D dD θ L ∧ HAO d D dD θ c

theorem AOTyped_of_rows (d : KWTargetApproximation.Data) (h : AOSplit2 d) :
    KWEnergyStepC3S11Lean245.AOTyped d := by
  refine AOTyped_of_split d fun D hD => ?_
  obtain ⟨dD, θ, L, c, h1, h2⟩ := h D hD
  exact ⟨dD, θ, L, c, h1, h2, HLoc_of_open D dD θ⟩

theorem P_ordStar_of_rows (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d) (hs : KWMinimumTarget.ScalarData d)
    (h : AOSplit2 d) (R : ℝ) (hR : 0 ≤ R) : KWEnergyStepC3S11Lean245.P_ordStar d R hR :=
  KWEnergyStepC3S11Lean245.P_ordStar_of_AO d hd hs (AOTyped_of_rows d h) R hR

end KWEnergyStepC3AOTyped253

#check @KWEnergyStepC3S11Lean245.P_ordStar_of_AO
#check @KWEnergyStepC3AOTyped253.P_ordStar_of_rows
#check @KWEnergyStepC3AOTyped253.HLoc_of_open
#print axioms KWEnergyStepC3AOTyped253.HLoc_of_open
#print axioms KWEnergyStepC3AOTyped253.P_ordStar_of_rows
