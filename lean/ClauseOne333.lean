import Leibniz333

/-!
# Job energy-stepc3-glue-clause12-repair-lean-333, module 2: clause 1 in L² for every admissible partition

`coreElement_cutoff_le`: `‖jet(φ v)‖ ≤ ‖jet v‖ + √C ‖restrictKE v‖` (Minkowski on the pointwise Leibniz bound;
`|φ| ≤ 1` on `spatialH` enters exactly once, `hb`).  `clause1_all`: Glue326 `Clause1` for every `Adm` partition
with `Lc = ∑ᵢ √Cᵢ` chosen from the partition alone (`v` is not in scope).  `Clause2Res` names the clause-2
residual; `glueEnergy_of_clause2Res`, `glueAll_of_clause2ResAll` and `seamG_clause2` are the consumer rows.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3Glue333

open scoped ContDiff
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWCSliceJets KWRegularityImports MeasureTheory
open KWEnergyStepC3S5Lean240 (cutoffMul spatialGrad)
open KWE3RestrictK147Rev (KsetE KsetE_measurable restrictKE restrictKE_spec)
open KWE3JetCarrier121 (coreElement coreElement_represents coreElement_add sliceCore_add sliceCore_zero)
open KWEnergyStepC3Glue326 (Adm Clause1 Clause2 GlueEnergy GlueEnergyAll abs_phi_le_one phi_smooth
  restrictKE_cutoff_le sliceCore_cutoffMul spatialH_measurable glueAll_of_glueEnergyAll seamG_s7)
open KWEnergyStepC3S12Seam287 (phi P_knot P_int P_end seamR seamR_nonneg)
open KWEnergyStepC3S11Lean245 (P_ordStar)
open KWEnergyStepC3S7Lean246 (clX)

theorem ae_mem_spatialH : ∀ᵐ z ∂spatialMeasure, z ∈ spatialH := by
  unfold spatialMeasure
  exact ae_restrict_mem spatialH_measurable

theorem memLp_jet_norm {v : SliceCorrection} (hv : SliceCore v) :
    MemLp (fun z => ‖sliceEnergyJet v z‖) 2 spatialMeasure :=
  ((Lp.memLp (coreElement v hv : SliceJetL2)).ae_eq (coreElement_represents v hv)).norm

theorem slotVec_eq (v : SliceCorrection) :
    slotVec v = fun z => (WithLp.equiv 2 (Slot → ℝ)).symm (fun i => sliceCoefficient v z i) := rfl

theorem memLp_slot_indicator (R : ℝ) (hR : 0 ≤ R) {v : SliceCorrection} (hv : SliceCore v) :
    MemLp (fun z => ‖(KsetE R).indicator (slotVec v) z‖) 2 spatialMeasure := by
  have h1 : MemLp (slotVec v) 2 (spatialMeasure.restrict (KsetE R)) := by
    rw [slotVec_eq]
    exact (Lp.memLp (restrictKE R hR (coreElement v hv))).ae_eq ((restrictKE_spec R hR).1 v hv)
  exact ((memLp_indicator_iff_restrict (KsetE_measurable R)).2 h1).norm

theorem norm_toLp_jet {v : SliceCorrection} (hv : SliceCore v) :
    ‖(memLp_jet_norm hv).toLp _‖ = ‖coreElement v hv‖ := by
  rw [Lp.norm_toLp, eLpNorm_norm, ← eLpNorm_congr_ae (coreElement_represents v hv)]
  exact (Lp.norm_def (coreElement v hv : SliceJetL2)).symm

theorem norm_toLp_slot (R : ℝ) (hR : 0 ≤ R) {v : SliceCorrection} (hv : SliceCore v) :
    ‖(memLp_slot_indicator R hR hv).toLp _‖ = ‖restrictKE R hR (coreElement v hv)‖ := by
  rw [Lp.norm_toLp, eLpNorm_norm, eLpNorm_indicator_eq_eLpNorm_restrict (KsetE_measurable R), slotVec_eq,
    ← eLpNorm_congr_ae ((restrictKE_spec R hR).1 v hv)]
  exact (Lp.norm_def _).symm

/-- **One-cutoff Leibniz bound in L²** (the C2 drop control removes `hb`). -/
theorem coreElement_cutoff_le (R : ℝ) (hR : 0 ≤ R) {φ : SP → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hb : ∀ z ∈ spatialH, |φ z| ≤ 1) (hs : tsupport (spatialGrad φ) ⊆ KsetE R)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ z ∈ KsetE R, gradSq φ z ≤ C)
    {v : SliceCorrection} (hv : SliceCore v) (hw : SliceCore (cutoffMul φ v)) :
    ‖coreElement _ hw‖ ≤ ‖coreElement v hv‖ + Real.sqrt C * ‖restrictKE R hR (coreElement v hv)‖ := by
  have key : ‖(coreElement _ hw : SliceJetL2)‖ ≤
      ‖(memLp_jet_norm hv).toLp _ + Real.sqrt C • (memLp_slot_indicator R hR hv).toLp _‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [coreElement_represents _ hw,
      Lp.coeFn_add ((memLp_jet_norm hv).toLp _) (Real.sqrt C • (memLp_slot_indicator R hR hv).toLp _),
      Lp.coeFn_smul (Real.sqrt C) ((memLp_slot_indicator R hR hv).toLp _),
      MemLp.coeFn_toLp (memLp_jet_norm hv), MemLp.coeFn_toLp (memLp_slot_indicator R hR hv),
      ae_mem_spatialH] with z h1 h2 h3 h4 h5 hz
    rw [h1, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    refine (jet_cutoff_pointwise_le hφ R hs hC0 hC hv z).trans ?_
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) (hb z hz)) _
  refine key.trans ((norm_add_le _ _).trans ?_)
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_toLp_jet hv, norm_toLp_slot R hR hv]

/-! ## Finite sums of core fields -/

theorem sliceCore_finset_sum {ι : Type*} (s : Finset ι) (f : ι → SliceCorrection) (hf : ∀ i, SliceCore (f i)) :
    SliceCore (∑ i ∈ s, f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simpa using sliceCore_zero
  · intro a s ha ih
    rw [Finset.sum_insert ha]
    exact sliceCore_add (hf a) ih

theorem coreElement_congr {v w : SliceCorrection} (h : v = w) (hv : SliceCore v) (hw : SliceCore w) :
    coreElement v hv = coreElement w hw := by subst h; rfl

theorem coreElement_zero : coreElement 0 sliceCore_zero = 0 := by
  have h := coreElement_add sliceCore_zero sliceCore_zero
  rw [coreElement_congr (add_zero (0 : SliceCorrection)) _ sliceCore_zero] at h
  exact self_eq_add_right.1 h

theorem coreElement_finset_sum {ι : Type*} (s : Finset ι) (f : ι → SliceCorrection)
    (hf : ∀ i, SliceCore (f i)) :
    coreElement (∑ i ∈ s, f i) (sliceCore_finset_sum s f hf) = ∑ i ∈ s, coreElement (f i) (hf i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · exact (coreElement_congr Finset.sum_empty _ sliceCore_zero).trans
      (coreElement_zero.trans Finset.sum_empty.symm)
  · intro a s ha ih
    calc coreElement (∑ i ∈ insert a s, f i) _
        = coreElement (f a + ∑ i ∈ s, f i) (sliceCore_add (hf a) (sliceCore_finset_sum s f hf)) :=
          coreElement_congr (Finset.sum_insert ha) _ _
      _ = coreElement (f a) (hf a) + coreElement (∑ i ∈ s, f i) (sliceCore_finset_sum s f hf) :=
          coreElement_add _ _
      _ = ∑ i ∈ insert a s, coreElement (f i) (hf i) := by rw [ih, Finset.sum_insert ha]

/-- `v = ∑ᵢ φᵢ (φᵢ v)` from the sum-of-squares clause on `clX ⊇ spatialH` and the support of `v`. -/
theorem sum_cutoff_sq {N : ℕ} {χinf : SP → ℝ} {χ : Fin N → SP → ℝ}
    (h3 : ∀ z ∈ clX, χinf z ^ 2 + ∑ j, χ j z ^ 2 = 1) {v : SliceCorrection} (hv : SliceCore v) :
    v = ∑ i, cutoffMul (phi χinf χ i) (cutoffMul (phi χinf χ i) v) := by
  have hsq : ∀ z ∈ spatialH, ∑ i, phi χinf χ i z * phi χinf χ i z = 1 := by
    intro z hz
    rw [Fintype.sum_option]
    have := h3 z (le_of_lt (show (0 : ℝ) < z 2 from hz))
    simpa [sq, phi] using this
  have hz0 : ∀ z, z ∉ spatialH → v.1 z = 0 ∧ v.2 z = 0 := by
    intro z hz
    have h : sliceValue v z = 0 := image_eq_zero_of_nmem_tsupport (fun h => hz (hv.2.2 h))
    simpa [sliceValue, Prod.ext_iff] using h
  refine Prod.ext (funext fun z => ?_) (funext fun z => ?_)
  · rw [Prod.fst_sum, Finset.sum_apply]
    simp only [cutoffMul, smul_smul, ← Finset.sum_smul]
    by_cases hz : z ∈ spatialH
    · rw [hsq z hz, one_smul]
    · rw [(hz0 z hz).1, smul_zero]
  · rw [Prod.snd_sum, Finset.sum_apply]
    simp only [cutoffMul, smul_smul, ← Finset.sum_smul]
    by_cases hz : z ∈ spatialH
    · rw [hsq z hz, one_smul]
    · rw [(hz0 z hz).2, smul_zero]

/-! ## Clause 1 for every admissible partition -/

theorem phi_support {N : ℕ} {χinf : SP → ℝ} {χ : Fin N → SP → ℝ} {R : ℝ} (hA : Adm R χinf χ) :
    ∀ i, tsupport (spatialGrad (phi χinf χ i)) ⊆ KsetE R
  | none => hA.2.2.2.1
  | some j => hA.2.2.2.2 j

/-- Per-piece gradient constants, chosen from the partition alone (no field in scope). -/
theorem exists_pieceBounds (R : ℝ) {N : ℕ} {χinf : SP → ℝ} {χ : Fin N → SP → ℝ} (hA : Adm R χinf χ) :
    ∃ C : Option (Fin N) → ℝ, (∀ i, 0 ≤ C i) ∧ ∀ i, ∀ z ∈ KsetE R, gradSq (phi χinf χ i) z ≤ C i := by
  have h : ∀ i, ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ KsetE R, gradSq (phi χinf χ i) z ≤ c :=
    fun i => exists_gradSq_bound (phi_smooth hA.1 hA.2.1 i) R
  choose C hC0 hC using h
  exact ⟨C, hC0, hC⟩

theorem clause1_of_adm (R : ℝ) (hR : 0 ≤ R) {N : ℕ} {χinf : SP → ℝ} {χ : Fin N → SP → ℝ}
    (hA : Adm R χinf χ) (C : Option (Fin N) → ℝ) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ i, ∀ z ∈ KsetE R, gradSq (phi χinf χ i) z ≤ C i)
    {v : SliceCorrection} (hv : SliceCore v) (hw : ∀ i, SliceCore (cutoffMul (phi χinf χ i) v)) :
    Clause1 R hR χinf χ (∑ i, Real.sqrt (C i)) v hv hw := by
  have hww : ∀ i, SliceCore (cutoffMul (phi χinf χ i) (cutoffMul (phi χinf χ i) v)) :=
    fun i => sliceCore_cutoffMul (phi_smooth hA.1 hA.2.1 i) (hw i)
  have e1 : coreElement v hv = ∑ i, coreElement _ (hww i) :=
    (coreElement_congr (sum_cutoff_sq hA.2.2.1 hv) hv (sliceCore_finset_sum _ _ hww)).trans
      (coreElement_finset_sum _ _ hww)
  have hterm : ∀ i, ‖coreElement _ (hww i)‖ ≤
      ‖coreElement _ (hw i)‖ + Real.sqrt (C i) * ‖restrictKE R hR (coreElement v hv)‖ := by
    intro i
    refine (coreElement_cutoff_le R hR (phi_smooth hA.1 hA.2.1 i) (abs_phi_le_one hA.2.2.1 i)
      (phi_support hA i) (hC0 i) (hC i) (hw i) (hww i)).trans ?_
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (restrictKE_cutoff_le R hR (abs_phi_le_one hA.2.2.1 i) hv (hw i)) (Real.sqrt_nonneg _)) _
  unfold Clause1
  calc ‖coreElement v hv‖ = ‖∑ i, coreElement _ (hww i)‖ := congrArg norm e1
    _ ≤ ∑ i, ‖coreElement _ (hww i)‖ := norm_sum_le _ _
    _ ≤ ∑ i, (‖coreElement _ (hw i)‖ + Real.sqrt (C i) * ‖restrictKE R hR (coreElement v hv)‖) :=
        Finset.sum_le_sum (fun i _ => hterm i)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]

/-- **Clause 1 for every admissible partition**: `Lc` is fixed before `v` enters scope. -/
theorem clause1_all (R : ℝ) (hR : 0 ≤ R) {N : ℕ} {χinf : SP → ℝ} {χ : Fin N → SP → ℝ}
    (hA : Adm R χinf χ) :
    ∃ Lc : ℝ, 0 ≤ Lc ∧ ∀ (v : SliceCorrection) (hv : SliceCore v)
      (hw : ∀ i, SliceCore (cutoffMul (phi χinf χ i) v)), Clause1 R hR χinf χ Lc v hv hw := by
  obtain ⟨C, hC0, hC⟩ := exists_pieceBounds R hA
  exact ⟨∑ i, Real.sqrt (C i), Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _),
    fun v hv hw => clause1_of_adm R hR hA C hC0 hC hv hw⟩

/-! ## The clause-2 residual, named -/

/-- **Named residual (clause 2)** for one partition: `Hpt` of each piece in L² with the Glue326 `Clause2`
bound, for one `Lc` uniform in `v`. -/
def Clause2Res (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) {N : ℕ}
    (χinf : SP → ℝ) (χ : Fin N → SP → ℝ) : Prop :=
  ∃ Lc : ℝ, 0 ≤ Lc ∧
    ∀ (v : SliceCorrection) (hv : SliceCore v) (hm : MemLp (KWE3HExt146.Hpt d v) 2 spatialMeasure),
      ∃ hmw : ∀ i, MemLp (KWE3HExt146.Hpt d (cutoffMul (phi χinf χ i) v)) 2 spatialMeasure,
        Clause2 d R hR χinf χ Lc v hv hm hmw

/-- `Clause2Res` for every admissible partition. -/
def Clause2ResAll (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) : Prop :=
  ∀ (N : ℕ) (χinf : SP → ℝ) (χ : Fin N → SP → ℝ), Adm R χinf χ → Clause2Res d R hR χinf χ

theorem glueEnergy_of_clause2Res (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R) {N : ℕ}
    {χinf : SP → ℝ} {χ : Fin N → SP → ℝ} (hA : Adm R χinf χ) (h2 : Clause2Res d R hR χinf χ) :
    GlueEnergy d R hR χinf χ := by
  obtain ⟨L1, hL1, h1⟩ := clause1_all R hR hA
  obtain ⟨L2, hL2, h2⟩ := h2
  refine ⟨L1 + L2, add_nonneg hL1 hL2, fun v hv hm hw => ?_⟩
  obtain ⟨hmw, h2v⟩ := h2 v hv hm
  have hn := norm_nonneg (restrictKE R hR (coreElement v hv))
  refine ⟨hmw, ?_, ?_⟩
  · have := h1 v hv hw
    unfold Clause1 at this ⊢
    linarith [mul_nonneg hL2 hn]
  · unfold Clause2 at h2v ⊢
    intro i
    linarith [h2v i, mul_nonneg hL1 hn]

theorem glueEnergyAll_of_clause2ResAll (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R)
    (h2 : Clause2ResAll d R hR) : GlueEnergyAll d R hR :=
  fun N χinf χ hA => glueEnergy_of_clause2Res d R hR hA (h2 N χinf χ hA)

/-- **Consumer row**: `GlueAll` (Join308.lean:24) from the clause-2 residual alone. -/
theorem glueAll_of_clause2ResAll (d : KWTargetApproximation.Data) (R : ℝ) (hR : 0 ≤ R)
    (h2 : Clause2ResAll d R hR) : KWEnergyStepC3S12Cover308.GlueAll d R hR :=
  glueAll_of_glueEnergyAll d R hR (glueEnergyAll_of_clause2ResAll d R hR h2)

/-- The 308 seam with `GlueAll` replaced by the clause-2 residual. -/
theorem seamG_clause2 (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (R0 : ℝ) (hK : P_knot d)
    (hO : P_ordStar d (seamR d R0) (seamR_nonneg d hd R0)) (hI : P_int d (seamR d R0) (seamR_nonneg d hd R0))
    (hE : P_end d R0) (h2 : Clause2ResAll d (seamR d R0) (seamR_nonneg d hd R0)) :
    ∃ R : ℝ, ∃ hR : 0 ≤ R, KWEnergyCoreTLean228.StepC3 d R hR :=
  seamG_s7 d hd hs R0 hK hO hI hE (glueEnergyAll_of_clause2ResAll d _ _ h2)

end KWEnergyStepC3Glue333
