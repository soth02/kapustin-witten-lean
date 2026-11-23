import A3OutputL2
import A3CoefficientRegularity

/-! The actual static operator has Euclidean L2 output on each compact
interior core correction. Constants used for membership depend on that
correction's compact support. This is not a globally bounded extension of
the static operator to the completed energy carrier. -/
noncomputable section
namespace KWA3StaticCore
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWA1JetCoefficients KWA1ScaledAlgebra KWA1ScaledPolynomial KWA1ActualCoefficients
open KWTargetJointApproximation KWRegularityImports KWCoreEnergyFinite
open KWA2CoreSobolev KWA2WeightedCore KWA1IntegralWeight KWA1Operator
open KWAlignedAugmentedSource KWWeightedAugmentedSource KWA3OutputL2
open MeasureTheory Set Filter
open scoped ContDiff Topology
local instance : NormedAddCommGroup Mat := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ Mat := Matrix.normedSpace

theorem static_coefficients_continuous (d:Data) (hs:ScalarSmooth d) :
    ContinuousOn (staticCoefficients d) halfSpace := by
  intro p hp
  have hB : ContDiffAt ℝ (∞:WithTop ℕ∞)
      (fun q:Point => q 3 • correctionValue (staticBackground d) q) p :=
    (contDiff_apply ℝ ℝ 3).contDiffAt.smul (static_smooth_at d hs p hp)
  have hR : ContDiffAt ℝ (∞:WithTop ℕ∞) (referenceInput d) p :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk (contDiffAt_const.prodMk hB))
  have he : staticCoefficients d=fun q=>evaluate (referenceInput d q) :=
    funext (static_scaled_map d)
  rw [he]
  exact (evaluate_smooth.contDiffAt.comp p hR).continuousAt.continuousWithinAt

private theorem weighted_static_continuous (d:Data) (hs:ScalarSmooth d) (nu:ℝ) :
    ContinuousOn (conjugatedCoefficients nu (staticCoefficients d)) halfSpace := by
  have hq : ContinuousOn (fun p:Point => nu/(1+p 3)) halfSpace := by
    apply ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuous_apply 3).continuousOn)
    intro p hp
    have hy : 0<p 3 := hp
    positivity
  have hshear : ContinuousOn (fun p:Point => jetShear (nu/(1+p 3))) halfSpace :=
    continuousOn_const.add (hq.smul continuousOn_const)
  exact (static_coefficients_continuous d hs).clm_comp hshear

/-- The existing actual weight product rule is applied to the literal static
operator. All six two-form rows and both scalar rows are retained. -/
theorem weighted_static_expansion (d:Data) (nu:ℝ) (u:Correction) (hu:Core u)
    (p:Point) (hp:p∈halfSpace) :
    weightedOutput nu (staticLinear d u) p=
      conjugatedCoefficients nu (staticCoefficients d) p (energyJet nu u p) := by
  rw [weightedOutput,actual_static_coefficients d u p hp,←map_smul]
  rw [actual_weighted_jet nu u hu p hp]
  rfl

private theorem energyJet_zero_outside (nu:ℝ) (u:Correction) (p:Point)
    (hp:p∉tsupport (correctionValue (weightedCorrection nu u))) :
    energyJet nu u p=0 := by
  have he : correctionValue (weightedCorrection nu u)=ᶠ[𝓝 p] 0 :=
    not_mem_tsupport_iff_eventuallyEq.mp hp
  ext i
  have hz : (fun q=>coefficient (weightedCorrection nu u) q i.2)=ᶠ[𝓝 p] 0 := by
    filter_upwards [he] with q hq
    have ha := congrArg (fun z:KWStaticKWAlgebra.Fields×KWStaticKWAlgebra.Fields =>
      z.1 i.2.2.1 i.2.2.2) hq
    have hb := congrArg (fun z:KWStaticKWAlgebra.Fields×KWStaticKWAlgebra.Fields =>
      z.2 i.2.2.1 i.2.2.2) hq
    simp only [coefficient]
    split <;> assumption
  have hz0 : coefficient (weightedCorrection nu u) p i.2=0 := hz.self_of_nhds
  change (if h:i.1.val=0 then coefficient (weightedCorrection nu u) p i.2/p 3
    else KWStaticKWDerivatives.coordDeriv (fun q=>coefficient (weightedCorrection nu u) q i.2) p
      ⟨i.1.val-1,by omega⟩)=0
  by_cases hi:i.1.val=0
  · rw [dif_pos hi,hz0]
    simp
  · rw [dif_neg hi]
    let axis : Fin 4 := ⟨i.1.val-1,by omega⟩
    have ht : Tendsto (fun t:ℝ => Function.update p axis t) (𝓝 (p axis)) (𝓝 p) := by
      have hc : Continuous (fun t:ℝ => Function.update p axis t) :=
        (continuous_const : Continuous (fun _t:ℝ => p)).update axis continuous_id
      simpa using hc.tendsto (p axis)
    have hl := hz.comp_tendsto ht
    have hder := hl.deriv_eq
    simpa [KWStaticKWDerivatives.coordDeriv,KWStaticKWDerivatives.slice,axis] using hder

/-- Each actual compact interior correction has an actual weighted static
output in 24-dimensional Euclidean L2. No support-independent operator bound
or stronger scalar asymptotic estimate appears as a premise. -/
theorem static_output_memLp (d:Data) (hs:ScalarSmooth d) (nu:ℝ)
    (u:Correction) (hu:Core u) :
    MemLp (fun p=>pack (weightedOutput nu (staticLinear d u) p)) 2 halfSpaceMeasure := by
  let K := tsupport (correctionValue (weightedCorrection nu u))
  have hweighted := core_weighted nu u hu
  have hK : IsCompact K := hweighted.2.1
  have hKH : K⊆halfSpace := hweighted.2.2
  let A := fun p:Point => packMap.comp (conjugatedCoefficients nu (staticCoefficients d) p)
  have hA : ContinuousOn A halfSpace :=
    continuousOn_const.clm_comp (weighted_static_continuous d hs nu)
  have hH : MeasurableSet (halfSpace:Set Point) :=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (hA.mono hKH)
  have hjet := energyJet_memLp nu u hu
  have hm : MemLp (fun p=>A p (energyJet nu u p)) 2 halfSpaceMeasure := by
    apply hjet.of_le_mul
    · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
        ((hA.aestronglyMeasurable hH).prodMk hjet.1)
    · apply Filter.Eventually.of_forall
      intro p
      by_cases hp:p∈K
      · exact ((A p).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right ((hB p hp).trans (le_max_left B 0)) (norm_nonneg _))
      · simp only [energyJet_zero_outside nu u p hp,map_zero,norm_zero,mul_zero,le_refl]
  apply hm.ae_eq
  filter_upwards [self_mem_ae_restrict hH] with p hp
  change packMap (conjugatedCoefficients nu (staticCoefficients d) p (energyJet nu u p))=
    pack (weightedOutput nu (staticLinear d u) p)
  rw [←weighted_static_expansion d nu u hu p hp]
  rfl

/-- The canonical L2 class of this core output. This definition is not an
operator on the completed energy carrier. -/
def staticCoreOutput (d:Data) (hs:ScalarSmooth d) (nu:ℝ)
    (u:Correction) (hu:Core u) : OutputL2 :=
  toOutputL2 (weightedOutput nu (staticLinear d u)) (static_output_memLp d hs nu u hu)

theorem staticCoreOutput_represents (d:Data) (hs:ScalarSmooth d) (nu:ℝ)
    (u:Correction) (hu:Core u) :
    RepresentsOutput (weightedOutput nu (staticLinear d u)) (staticCoreOutput d hs nu u hu) :=
  toOutputL2_represents _ _

end KWA3StaticCore
