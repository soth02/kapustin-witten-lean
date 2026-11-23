import A3UnweightedWeakField

noncomputable section
namespace KWA3UnweightedSequence
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA3EnergyCarrier
open KWA3CoreLinear KWA3WeakValue KWA3UnweightBounds KWA1IntegralWeight
open KWA2CoreL4 KWA2EnergyL4 MeasureTheory Set Filter
open KWA2CoreSobolev KWCoreEnergyFinite
open scoped Topology

theorem unweightedJetL2_add (nu : ℝ) (hnu : 0 ≤ nu) (J K : JetL2) :
    unweightedJetL2 nu hnu (J+K) = unweightedJetL2 nu hnu J + unweightedJetL2 nu hnu K := by
  apply Lp.ext
  filter_upwards [unweightedJetL2_represents nu hnu (J+K),
    unweightedJetL2_represents nu hnu J,unweightedJetL2_represents nu hnu K,
    Lp.coeFn_add J K,Lp.coeFn_add (unweightedJetL2 nu hnu J) (unweightedJetL2 nu hnu K)]
    with p ha hb hc hd he
  rw [ha,he,Pi.add_apply,hb,hc]
  simp only [unweightJet,hd,Pi.add_apply,map_add,smul_add]

theorem unweightedJetL2_smul (nu : ℝ) (hnu : 0 ≤ nu) (c : ℝ) (J : JetL2) :
    unweightedJetL2 nu hnu (c • J) = c • unweightedJetL2 nu hnu J := by
  apply Lp.ext
  filter_upwards [unweightedJetL2_represents nu hnu (c • J),
    unweightedJetL2_represents nu hnu J,Lp.coeFn_smul c J,
    Lp.coeFn_smul c (unweightedJetL2 nu hnu J)] with p ha hb hc hd
  rw [ha,hd,Pi.smul_apply,hb]
  simp only [unweightJet,hc,Pi.smul_apply,map_smul]
  exact smul_comm _ _ _

def unweightJetMap (nu : ℝ) (hnu : 0 ≤ nu) : JetL2 →L[ℝ] JetL2 :=
  LinearMap.mkContinuous
    { toFun := unweightedJetL2 nu hnu
      map_add' := unweightedJetL2_add nu hnu
      map_smul' := unweightedJetL2_smul nu hnu }
    (1+nu) (unweightedJetL2_norm nu hnu)

theorem unweight_core (nu : ℝ) (hnu : 0 ≤ nu) (u : Correction) (hu : Core u) :
    unweightedJetL2 nu hnu (coreRepresentative nu u hu) = coreRepresentative 0 u hu := by
  apply Lp.ext
  filter_upwards [unweightedJetL2_represents nu hnu (coreRepresentative nu u hu),
    coreRepresentative_represents nu u hu,coreRepresentative_represents 0 u hu,
    ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p he hn h0 hp
  rw [he,unweightJet,hn,←actual_weighted_jet nu u hu p hp,smul_smul]
  have hw : weight nu (p 3) ≠ 0 := ne_of_gt (KWA2AlignedQuadratic.weight_bounds nu hnu p hp).1
  rw [mul_inv_cancel₀ hw,one_smul,h0]

theorem value_weight_memLp (nu : ℝ) (hnu : 0 ≤ nu) (V : StateL4) :
    MemLp (fun p : Point => weight nu (p 3) • V p) 4 halfSpaceMeasure := by
  have hm := ((height_weight_smooth nu).continuousOn.aestronglyMeasurable
    KWA3SmoothCoreTools.halfSpace_open.measurableSet).smul (Lp.memLp V).1
  apply (Lp.memLp V).of_le hm
  filter_upwards [ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p hp
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (KWA2AlignedQuadratic.weight_bounds nu hnu p hp).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (KWA2AlignedQuadratic.weight_bounds nu hnu p hp).2

def unweightValue (nu : ℝ) (hnu : 0 ≤ nu) (V : StateL4) : StateL4 :=
  (value_weight_memLp nu hnu V).toLp (fun p => weight nu (p 3) • V p)

theorem unweightValue_represents (nu : ℝ) (hnu : 0 ≤ nu) (V : StateL4) :
    (fun p => unweightValue nu hnu V p) =ᵐ[halfSpaceMeasure] fun p => weight nu (p 3) • V p :=
  (value_weight_memLp nu hnu V).coeFn_toLp

theorem unweightValue_add (nu : ℝ) (hnu : 0 ≤ nu) (V W : StateL4) :
    unweightValue nu hnu (V+W) = unweightValue nu hnu V + unweightValue nu hnu W := by
  apply Lp.ext
  filter_upwards [unweightValue_represents nu hnu (V+W),unweightValue_represents nu hnu V,
    unweightValue_represents nu hnu W,Lp.coeFn_add V W,
    Lp.coeFn_add (unweightValue nu hnu V) (unweightValue nu hnu W)] with p ha hb hc hd he
  rw [ha,he,Pi.add_apply,hb,hc,hd,Pi.add_apply,smul_add]

theorem unweightValue_smul (nu : ℝ) (hnu : 0 ≤ nu) (c : ℝ) (V : StateL4) :
    unweightValue nu hnu (c • V) = c • unweightValue nu hnu V := by
  apply Lp.ext
  filter_upwards [unweightValue_represents nu hnu (c • V),unweightValue_represents nu hnu V,
    Lp.coeFn_smul c V,Lp.coeFn_smul c (unweightValue nu hnu V)] with p ha hb hc hd
  rw [ha,hd,Pi.smul_apply,hb,hc,Pi.smul_apply,smul_comm]

theorem unweightValue_norm (nu : ℝ) (hnu : 0 ≤ nu) (V : StateL4) :
    ‖unweightValue nu hnu V‖ ≤ 1 * ‖V‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [unweightValue_represents nu hnu V,
    ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p he hp
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos (KWA2AlignedQuadratic.weight_bounds nu hnu p hp).1]
  exact mul_le_mul_of_nonneg_right (KWA2AlignedQuadratic.weight_bounds nu hnu p hp).2 (norm_nonneg _)

def unweightValueMap (nu : ℝ) (hnu : 0 ≤ nu) : StateL4 →L[ℝ] StateL4 :=
  LinearMap.mkContinuous
    { toFun := unweightValue nu hnu
      map_add' := unweightValue_add nu hnu
      map_smul' := unweightValue_smul nu hnu }
    1 (unweightValue_norm nu hnu)

theorem unweightValue_core (nu : ℝ) (hnu : 0 ≤ nu) (u : Correction) (hu : Core u) :
    unweightValue nu hnu (coreValue nu u hu) = coreValue 0 u hu := by
  apply Lp.ext
  filter_upwards [unweightValue_represents nu hnu (coreValue nu u hu),
    coreValue_represents nu u hu,coreValue_represents 0 u hu,
    ae_restrict_mem KWA3SmoothCoreTools.halfSpace_open.measurableSet] with p he hn h0 hp
  rw [he,hn,h0]
  have hw : weight nu (p 3) ≠ 0 := ne_of_gt (KWA2AlignedQuadratic.weight_bounds nu hnu p hp).1
  change weight nu (p 3) • ((weight nu (p 3))⁻¹ • correctionValue u p) = _
  rw [smul_smul,mul_inv_cancel₀ hw,one_smul]
  simp [weightedCorrection,weight,correctionValue]

theorem unweightValue_field (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    (fun p => unweightValue nu hnu (weightedValueMap nu X) p) =ᵐ[halfSpaceMeasure]
      correctionValue (unweightedField nu X) := by
  filter_upwards [unweightValue_represents nu hnu (weightedValueMap nu X)] with p hp
  exact hp

/-- One original core sequence converges simultaneously in the actual unweighted
    L4 value and L2 Hardy/derivative norms. No inverse or regularity import enters. -/
theorem unweighted_core_sequence (nu : ℝ) (hnu : 0 ≤ nu) (X : EnergyCarrier nu) :
    ∃ u : ℕ → Correction, ∃ hu : ∀ n, Core (u n),
      Tendsto (fun n => coreRepresentative 0 (u n) (hu n)) atTop
        (𝓝 (unweightedJetL2 nu hnu X.val)) ∧
      Tendsto (fun n => coreValue 0 (u n) (hu n)) atTop
        (𝓝 (unweightValue nu hnu (weightedValueMap nu X))) := by
  obtain ⟨u,hu,ht⟩ := core_sequence nu X
  refine ⟨u,hu,?_,?_⟩
  · have h := (unweightJetMap nu hnu).continuous.continuousAt.tendsto.comp
      ((carrierInclusion nu).continuous.continuousAt.tendsto.comp ht)
    change Tendsto (fun n => unweightedJetL2 nu hnu (coreRepresentative nu (u n) (hu n)))
      atTop (𝓝 (unweightedJetL2 nu hnu X.val)) at h
    simpa only [unweight_core] using h
  · have h := (unweightValueMap nu hnu).continuous.continuousAt.tendsto.comp
      ((weightedValueMap nu).continuous.continuousAt.tendsto.comp ht)
    change Tendsto (fun n => unweightValue nu hnu (weightedValueMap nu (coreElement nu (u n) (hu n))))
      atTop (𝓝 (unweightValue nu hnu (weightedValueMap nu X))) at h
    simpa only [weightedValueMap_core,unweightValue_core] using h

/-- A Hardy-only jet acquires a nonzero height derivative on unweighting.
    This finite fixture checks the coefficient and sign, not a KW solution. -/
theorem unweight_height_fixture :
    let z : JetValue := (WithLp.equiv 2 _).symm
      (fun i : Fin 5 × Slot => if i.1 = 0 then 1 else 0)
    (weight 1 1 • jetShear (1 / (1 + 1)) z) (4,(0,0,0)) = (1/4 : ℝ) := by
  norm_num [weight,jetShear,heightShift_apply,show (4 : Fin 5) ≠ 0 by decide]

end KWA3UnweightedSequence
