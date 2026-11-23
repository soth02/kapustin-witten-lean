import A3CoreWeightCoercivity
import A3L2Multiplier

/-! Actual normalized carrier identification and bounded height-symbol map.
Physical fields change under this identification. No base inverse is proved. -/
noncomputable section
set_option maxHeartbeats 100000
namespace KWA3WeightNormalization
open KWTargetPerturbation KWTargetEnergy KWRegularityImports
open KWA2CoreSobolev KWA2WeightedCore KWCoreEnergyFinite KWA3EnergyCarrier
open KWA3NormalizedCore KWA3CoreWeightCoercivity KWA3OutputL2 KWA3L2Multiplier
open MeasureTheory Set Filter

theorem carrier_submodule_eq (nu:ℝ) : carrierSubmodule nu=carrierSubmodule 0 := by
  apply SetLike.coe_injective
  exact carrier_eq nu 0

/-- Identity on normalized L2 jets, expressed as an isometric equivalence
of the existing actual carriers. -/
def normalize (nu:ℝ) : EnergyCarrier nu ≃ₗᵢ[ℝ] EnergyCarrier 0 :=
  LinearIsometryEquiv.ofEq (carrierSubmodule nu) (carrierSubmodule 0) (carrier_submodule_eq nu)

theorem normalize_val (nu:ℝ) (X:EnergyCarrier nu) : (normalize nu X).val=X.val :=
  LinearIsometryEquiv.coe_ofEq_apply (carrier_submodule_eq nu) X

theorem denormalize_val (nu:ℝ) (X:EnergyCarrier 0) : ((normalize nu).symm X).val=X.val := by
  have hh:=normalize_val nu ((normalize nu).symm X)
  rw [LinearIsometryEquiv.apply_symm_apply] at hh
  exact hh.symm

theorem normalize_core (nu:ℝ) (u:Correction) (hu:Core u) :
    normalize nu (coreElement nu u hu)=
      coreElement 0 (weightedCorrection nu u) (core_weighted nu u hu) := by
  apply Subtype.ext
  rw [normalize_val]
  change coreRepresentative nu u hu=coreRepresentative 0 (weightedCorrection nu u) (core_weighted nu u hu)
  apply Lp.ext
  filter_upwards [coreRepresentative_represents nu u hu,
    coreRepresentative_represents 0 (weightedCorrection nu u) (core_weighted nu u hu)] with p hn h0
  rw [hn,h0,normalized_jet nu u p]

theorem denormalize_core (nu:ℝ) (u:Correction) (hu:Core u) :
    (normalize nu).symm (coreElement 0 u hu)=
      coreElement nu (weightedCorrection (-nu) u) (core_weighted (-nu) u hu) := by
  apply (normalize nu).injective
  rw [LinearIsometryEquiv.apply_symm_apply,normalize_core]
  simp only [core_weight_inverse nu u hu]

private def heightLinear : JetValue→ₗ[ℝ]OutputValue where
  toFun x:=pack (heightOutput x)
  map_add' x y:=by
    ext i
    obtain ⟨r,k⟩:=i
    fin_cases r <;> simp [pack,heightOutput] <;> ring
  map_smul' c x:=by
    ext i
    obtain ⟨r,k⟩:=i
    fin_cases r <;> simp [pack,heightOutput]

def heightMap : JetValue→L[ℝ]OutputValue := heightLinear.toContinuousLinearMap

theorem height_map_apply (x:JetValue) : heightMap x=pack (heightOutput x) := rfl

theorem height_map_bound : ‖heightMap‖≤1 := by
  apply heightMap.opNorm_le_bound (by norm_num)
  intro x
  simpa only [height_map_apply,one_mul] using height_output_norm x

def weightCoefficient (nu:ℝ) (p:Point) : JetValue→L[ℝ]OutputValue :=
  (nu/(1+p 3)) • heightMap

private theorem halfSpace_measurable : MeasurableSet (halfSpace:Set Point) :=
  (isOpen_lt continuous_const (continuous_apply 3)).measurableSet

theorem weight_coefficient_regular (nu:ℝ) :
    AEStronglyMeasurable (weightCoefficient nu) halfSpaceMeasure := by
  have hq:ContinuousOn (fun p:Point=>nu/(1+p 3)) halfSpace := by
    apply ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuous_apply 3).continuousOn)
    intro p hp
    have hy:0<p 3:=hp
    linarith
  exact (hq.smul continuousOn_const).aestronglyMeasurable halfSpace_measurable

theorem weight_coefficient_bound (nu:ℝ) :
    ∀ᵐ p ∂halfSpaceMeasure, ‖weightCoefficient nu p‖≤|nu| := by
  filter_upwards [ae_restrict_mem halfSpace_measurable] with p hp
  have ht:|nu/(1+p 3)|≤|nu| := by
    rw [abs_div,abs_of_pos (by have hy:0<p 3:=hp; linarith : 0<1+p 3)]
    exact div_le_self (abs_nonneg _) (by have hy:0<p 3:=hp; linarith)
  apply (weightCoefficient nu p).opNorm_le_bound (abs_nonneg nu)
  intro x
  change ‖(nu/(1+p 3)) • heightMap x‖ ≤ |nu| * ‖x‖
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (height_output_norm x) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right ht (norm_nonneg x))

def ambientWeight (nu:ℝ) : JetL2→L[ℝ]OutputL2 :=
  multiplier (weightCoefficient nu) (weight_coefficient_regular nu) |nu| (abs_nonneg nu)
    (weight_coefficient_bound nu)

def weightPerturbation (nu:ℝ) : EnergyCarrier 0→L[ℝ]OutputL2 :=
  (ambientWeight nu).comp (carrierInclusion 0)

theorem weight_perturbation_represents (nu:ℝ) (X:EnergyCarrier 0) :
    (fun p=>weightPerturbation nu X p)=ᵐ[halfSpaceMeasure]
      (fun p=>(nu/(1+p 3)) • pack (heightOutput (X.val p))) :=
  multiplier_represents (weightCoefficient nu) (weight_coefficient_regular nu) |nu| (abs_nonneg nu)
    (weight_coefficient_bound nu) X.val

theorem weight_perturbation_bound (nu:ℝ) : ‖weightPerturbation nu‖≤|nu| := by
  apply (weightPerturbation nu).opNorm_le_bound (abs_nonneg nu)
  intro X
  exact (ambientWeight nu).le_of_opNorm_le
    (multiplier_norm (weightCoefficient nu) (weight_coefficient_regular nu) |nu|
      (abs_nonneg nu) (weight_coefficient_bound nu)) X.val

end KWA3WeightNormalization

