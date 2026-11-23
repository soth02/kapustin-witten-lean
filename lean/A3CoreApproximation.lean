import A3CutoffBounds
import A3L2Dominated

noncomputable section
namespace KWA3CoreApproximation
open KWTargetPerturbation KWTargetEnergy KWRegularityImports KWA2CoreSobolev
open KWA3HalfSpaceCutoff KWA3StaticCommutator KWA3CutoffBounds KWA3SmoothCoreTools
open KWA3SmoothEnergyRepresentative KWA3L2Dominated KWA3NormIntegrals
open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

def jetError (u : Correction) (n : ℕ) (p : Point) : JetValue :=
  energyJet 0 (cutField u n) p-energyJet 0 u p

theorem jetError_measurable (u : Correction) (hu : SmoothCorrection u) (n : ℕ) :
    AEStronglyMeasurable (jetError u n) halfSpaceMeasure :=
  (energyJet_aestronglyMeasurable 0 _ (cutField_core u hu n).1.contDiffOn).sub
    (energyJet_aestronglyMeasurable 0 u hu)

theorem cut_jet_rule (u : Correction) (hu : SmoothCorrection u) (n : ℕ)
    (p : Point) (hp : p ∈ halfSpace) :
    jetError u n p=(cutoff n p-1) • energyJet 0 u p+
      jetCommutator (cutoffGradient (cutoff n) p) u p := by
  unfold jetError cutField
  rw [energyJet0_product_rule (cutoff n) u p
    ((cutoff_smooth n).differentiable (by simp) p)
    (((hu p hp).differentiableWithinAt (by simp)).differentiableAt (halfSpace_open.mem_nhds hp))]
  rw [sub_smul,one_smul]
  abel

theorem jetError_bound (u : Correction) (hu : SmoothCorrection u) (K : ℝ) (hK : 0 ≤ K)
    (hg : ∀ n p, p ∈ halfSpace → ∀ i, p 3*|cutoffGradient (cutoff n) p i| ≤ K)
    (n : ℕ) (p : Point) (hp : p ∈ halfSpace) :
    ‖jetError u n p‖ ≤ (1+2*K)*‖energyJet 0 u p‖ := by
  have hgrad i : |p 3*cutoffGradient (cutoff n) p i| ≤ K := by
    rw [abs_mul,abs_of_pos (show 0 < p 3 from hp)]
    exact hg n p hp i
  have hcut : |cutoff n p-1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(cutoff_bounds n p).1,(cutoff_bounds n p).2]
  rw [cut_jet_rule u hu n p hp]
  calc
    _ ≤ ‖(cutoff n p-1) • energyJet 0 u p‖+
      ‖jetCommutator (cutoffGradient (cutoff n) p) u p‖ := norm_add_le _ _
    _ ≤ 1*‖energyJet 0 u p‖+2*K*‖energyJet 0 u p‖ := by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add (mul_le_mul_of_nonneg_right hcut (norm_nonneg _))
        (jet_commutator_bound u p hp _ K hK hgrad)
    _ = _ := by ring

theorem jetError_eventually_zero (u : Correction) (hu : SmoothCorrection u)
    (p : Point) (hp : p ∈ halfSpace) : ∀ᶠ n : ℕ in atTop, jetError u n p=0 := by
  have hder : ∀ᶠ n : ℕ in atTop, ∀ i : Fin 4, cutoffGradient (cutoff n) p i=0 :=
    Filter.eventually_all.mpr (fun i => eventually_derivative_zero p hp i)
  filter_upwards [eventually_one p hp,hder] with n hn hd
  rw [cut_jet_rule u hu n p hp,hn,sub_self,zero_smul,zero_add]
  ext idx
  rcases idx with ⟨i,a⟩
  refine Fin.cases ?_ (fun axis => ?_) i
  · exact jetCommutator_hardy _ _ _ _
  · change jetCommutator _ _ _ (axis.succ,a)=0
    rw [jetCommutator_derivative,hd,zero_mul]

/-- The actual fixed cutoff family converges in the literal unweighted
Hardy/gradient L2 jets. No cutoff bounds are supplied by the caller. -/
theorem jetError_eLpNorm_zero (u : Correction) (hu : SmoothCorrection u)
    (hf : FiniteEnergy u) :
    Tendsto (fun n => eLpNorm (jetError u n) 2 halfSpaceMeasure) atTop (𝓝 0) := by
  obtain ⟨K,hK,hg⟩ := cutoff_derivative_bound
  have hmem := unweighted_energyJet_memLp u hu hf
  have hG : MemLp (fun p => (1+2*K)*‖energyJet 0 u p‖) 2 halfSpaceMeasure := by
    simpa only [Pi.smul_apply,smul_eq_mul] using hmem.norm.const_smul (1+2*K)
  apply dominated_eLpNorm_zero _ _ (jetError_measurable u hu) hG
  · intro n
    filter_upwards [ae_restrict_mem halfSpace_open.measurableSet] with p hp
    exact jetError_bound u hu K hK hg n p hp
  · filter_upwards [ae_restrict_mem halfSpace_open.measurableSet] with p hp
    apply tendsto_const_nhds.congr'
    filter_upwards [jetError_eventually_zero u hu p hp] with n hn
    exact hn.symm

/-- Exact target CoreApproximable, from smoothness and finite target energy.
This is not a completed-carrier approximation hypothesis. -/
theorem smooth_finite_coreApproximable (u : Correction) (hu : SmoothCorrection u)
    (hf : FiniteEnergy u) : CoreApproximable u := by
  refine ⟨cutField u,cutField_core u hu,?_⟩
  have he n : energy (subtractCorrection (cutField u n) u)=eLpNorm (jetError u n) 2 halfSpaceMeasure := by
    rw [←show weightedEnergy 0 (subtractCorrection (cutField u n) u)=
      energy (subtractCorrection (cutField u n) u) from by rw [weightedEnergy,weightedCorrection_zero]]
    rw [←KWCoreEnergyFinite.energyJet_L2_energy]
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem halfSpace_open.measurableSet] with p hp
    exact energyJet_sub_on _ u (cutField_core u hu n).1.contDiffOn hu p hp
  simp_rw [he]
  exact jetError_eLpNorm_zero u hu hf

/-- The weighted target clause follows by applying the same actual
construction to the smooth weighted field. Weight derivatives are retained. -/
theorem weighted_smooth_finite_coreApproximable (nu : ℝ) (u : Correction)
    (hu : SmoothCorrection u) (hf : weightedEnergy nu u < ⊤) :
    CoreApproximable (weightedCorrection nu u) :=
  smooth_finite_coreApproximable _ (KWTargetEnergy.weighted_smooth nu u hu) hf

end KWA3CoreApproximation
