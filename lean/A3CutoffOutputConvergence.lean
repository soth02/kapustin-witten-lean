import A3CutoffBounds
import A3L2Dominated

noncomputable section
namespace KWA3CutoffOutputConvergence
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol KWAlignedAugmentedSource
open KWA1Operator KWA3OutputL2 KWA3StaticCommutator KWA3HalfSpaceCutoff KWA3CutoffBounds
open KWA3SmoothCoreTools KWA3SmoothEnergyRepresentative KWA3L2Dominated
open MeasureTheory Set Filter
open scoped Topology ContDiff ENNReal

def outputError (d : Data) (u : Correction) (n : ℕ) (p : Point) : OutputValue :=
  pack (staticLinear d (cutField u n) p)-pack (staticLinear d u p)

def cutoffSource (u : Correction) (n : ℕ) (p : Point) : OutputValue :=
  pack (commutator (cutoffGradient (cutoff n) p) (u.1 p) (u.2 p))

set_option maxHeartbeats 0 in
theorem commutator_continuous :
    Continuous (fun x : (Fin 4 → ℝ) × Fields × Fields => commutator x.1 x.2.1 x.2.2) := by
  apply continuous_pi
  intro r
  apply continuous_pi
  intro k
  fin_cases r <;> fin_cases k <;>
    simp [commutator,orderedRows,linearQ,linearC,linearB,linearG,gaugeS,
      cov,hodge,bracket,Matrix.vecHead,Matrix.vecTail] <;> fun_prop

theorem cutoffGradient_continuous (n : ℕ) : Continuous (cutoffGradient (cutoff n)) := by
  apply continuous_pi
  intro i
  exact (KWA3CoreIBP.D_smooth _ (cutoff_smooth n) i).continuous

theorem cutoffSource_continuousOn (u : Correction) (hu : SmoothCorrection u) (n : ℕ) :
    ContinuousOn (cutoffSource u n) halfSpace := by
  have hc := commutator_continuous.comp_continuousOn
    ((cutoffGradient_continuous n).continuousOn.prodMk hu.continuousOn)
  simpa only [Function.comp_def,packMap_apply,cutoffSource,correctionValue] using
    packMap.continuous.comp_continuousOn hc

theorem cutoffSource_aestronglyMeasurable (u : Correction) (hu : SmoothCorrection u) (n : ℕ) :
    AEStronglyMeasurable (cutoffSource u n) halfSpaceMeasure :=
  (cutoffSource_continuousOn u hu n).aestronglyMeasurable halfSpace_open.measurableSet

theorem outputError_formula (d : Data) (u : Correction) (hu : SmoothCorrection u)
    (n : ℕ) (p : Point) (hp : p ∈ halfSpace) :
    outputError d u n p=cutoff n p • pack (staticLinear d u p)-pack (staticLinear d u p)+
      cutoffSource u n p := by
  have he := static_product_rule_on_halfSpace d (cutoff n) u
    (cutoff_smooth n).contDiffOn hu p hp
  change pack (staticLinear d (scalarMultiply (cutoff n) u) p)-pack (staticLinear d u p)=_
  rw [he]
  change packMap (cutoff n p • staticLinear d u p+commutator (cutoffGradient (cutoff n) p) (u.1 p) (u.2 p))-
    pack (staticLinear d u p)=_
  rw [map_add,map_smul]
  simp only [packMap_apply]
  change _=cutoff n p • pack (staticLinear d u p)-pack (staticLinear d u p)+
    pack (commutator (cutoffGradient (cutoff n) p) (u.1 p) (u.2 p))
  abel

theorem outputError_aestronglyMeasurable (d : Data) (u : Correction) (hu : SmoothCorrection u)
    (hF : MemLp (fun p => pack (staticLinear d u p)) 2 halfSpaceMeasure) (n : ℕ) :
    AEStronglyMeasurable (outputError d u n) halfSpaceMeasure := by
  have hm := (((cutoff_smooth n).continuous.aestronglyMeasurable.smul hF.1).sub hF.1).add
    (cutoffSource_aestronglyMeasurable u hu n)
  apply hm.congr
  filter_upwards [ae_restrict_mem halfSpace_open.measurableSet] with p hp
  exact (outputError_formula d u hu n p hp).symm

theorem cutoffSource_eventually_zero (u : Correction) (p : Point) (hp : p ∈ halfSpace) :
    ∀ᶠ n : ℕ in atTop, cutoffSource u n p=0 := by
  have he : ∀ᶠ n : ℕ in atTop, ∀ i : Fin 4,
      KWStaticKWDerivatives.coordDeriv (cutoff n) p i=0 :=
    Filter.eventually_all.mpr (fun i => eventually_derivative_zero p hp i)
  filter_upwards [he] with n hn
  have hg : cutoffGradient (cutoff n) p=0 := funext hn
  have hz : commutator (0 : Fin 4 → ℝ) (u.1 p) (u.2 p)=0 := by
    rw [commutator_symbol]
    simp
  simp only [cutoffSource,hg,hz]
  rfl

theorem outputError_eventually_zero (d : Data) (u : Correction) (hu : SmoothCorrection u)
    (p : Point) (hp : p ∈ halfSpace) : ∀ᶠ n : ℕ in atTop, outputError d u n p=0 := by
  filter_upwards [eventually_one p hp,cutoffSource_eventually_zero u p hp] with n hn hs
  rw [outputError_formula d u hu n p hp,hn,one_smul,sub_self,hs,add_zero]

theorem outputError_bound (d : Data) (u : Correction) (hu : SmoothCorrection u)
    (n : ℕ) (p : Point) (hp : p ∈ halfSpace) (K : ℝ) (hK : 0 ≤ K)
    (hg : ∀ i : Fin 4, p 3*|KWStaticKWDerivatives.coordDeriv (cutoff n) p i| ≤ K) :
    ‖outputError d u n p‖ ≤ 2*‖pack (staticLinear d u p)‖+2*K*‖energyJet 0 u p‖ := by
  have hs : ‖cutoffSource u n p‖ ≤ 2*K*‖energyJet 0 u p‖ := by
    apply output_commutator_bound u p hp _ K hK
    intro i
    simpa only [cutoffGradient,abs_mul,abs_of_pos (show 0 < p 3 from hp)] using hg i
  have hc : ‖cutoff n p • pack (staticLinear d u p)‖ ≤ ‖pack (staticLinear d u p)‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (cutoff_bounds n p).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (cutoff_bounds n p).2
  rw [outputError_formula d u hu n p hp]
  calc
    _ ≤ ‖cutoff n p • pack (staticLinear d u p)-pack (staticLinear d u p)‖+
      ‖cutoffSource u n p‖ := norm_add_le _ _
    _ ≤ (‖cutoff n p • pack (staticLinear d u p)‖+‖pack (staticLinear d u p)‖)+
      ‖cutoffSource u n p‖ := add_le_add_right (norm_sub_le _ _) _
    _ ≤ _ := by linarith

/-- Actual cutoff graph-output convergence. Neither a completed inverse
nor extra scalar-background regularity is assumed. -/
theorem output_error_tendsto (d : Data) (u : Correction) (hu : SmoothCorrection u)
    (hfinite : FiniteEnergy u)
    (hF : MemLp (fun p => pack (staticLinear d u p)) 2 halfSpaceMeasure) :
    Tendsto (fun n => eLpNorm (outputError d u n) 2 halfSpaceMeasure) atTop (𝓝 0) := by
  obtain ⟨K,hK,hbound⟩ := cutoff_derivative_bound
  have hE := unweighted_energyJet_memLp u hu hfinite
  have hG : MemLp (fun p => 2*‖pack (staticLinear d u p)‖+2*K*‖energyJet 0 u p‖)
      2 halfSpaceMeasure := by
    simpa only [Pi.smul_apply,smul_eq_mul,Pi.add_apply] using
      (hF.norm.const_smul (2 : ℝ)).add (hE.norm.const_smul (2*K))
  apply dominated_eLpNorm_zero _ _ (fun n => outputError_aestronglyMeasurable d u hu hF n) hG
  · intro n
    filter_upwards [ae_restrict_mem halfSpace_open.measurableSet] with p hp
    exact outputError_bound d u hu n p hp K hK (hbound n p hp)
  · filter_upwards [ae_restrict_mem halfSpace_open.measurableSet] with p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [outputError_eventually_zero d u hu p hp] with n hn
    exact hn.symm

end KWA3CutoffOutputConvergence

#print axioms KWA3CutoffOutputConvergence.output_error_tendsto
