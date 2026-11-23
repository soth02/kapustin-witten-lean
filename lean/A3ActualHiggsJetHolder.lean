import A3ActualLowerScalarHolder
import A3ActualSourceHolderScalarJets
import A3ActualBackgroundHolderCoefficients
import A3ActualBackgroundHolderAlgebra

noncomputable section
namespace KWA3ActualHiggsJetHolder
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetScalarResidualInput KWActualRemainderJets KWStaticKWAlgebra
open KWTargetFermiProfileTangential KWA3HolderSpace KWA3HolderWeight KWA3InitialHolderData
open KWA3ActualSourceHolderPolynomial KWA3ActualBackgroundHolderGeometry
open KWA3ActualBackgroundHolderRatio KWA3ActualBackgroundHolderCoefficients
open KWA3ActualBackgroundHolderAlgebra (weightedHolder_height_shift weightedHolder_smul)
open KWStaticKWDerivatives (timeSpatial)
open Set
open scoped ContDiff

private theorem constant_holder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set Point) (c : E) : WeightedHolderOn Ω 0 (1/3) (fun _ => c) := by
  refine ⟨‖c‖,norm_nonneg _,?_,?_⟩
  · intro p hp; simp [normalizedField]
  · intro p hp q hq hd
    simp only [normalizedField,neg_zero,Real.rpow_zero,one_smul,sub_self,norm_zero]
    have hdist : 0≤dist p q := dist_nonneg
    have hy : 0≤p 3 := by linarith
    exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (div_nonneg hdist hy) _)

private theorem time_holder {Ω : Set Point} {a : ℝ} {f : Point → Fin 3 → ℝ}
    (hf : WeightedHolderOn Ω a (1/3) f) (axis : Fin 4) :
    WeightedHolderOn Ω a (1/3) (fun p => timeSpatial (f p) axis) := by
  fin_cases axis
  · exact weightedHolder_zero Ω a (1/3)
  · exact weightedHolder_linear (ContinuousLinearMap.proj 0) hf
  · exact weightedHolder_linear (ContinuousLinearMap.proj 1) hf
  · exact weightedHolder_linear (ContinuousLinearMap.proj 2) hf

private theorem div_height_holder {Ω : Set Point} (hΩ : HeightPatch Ω) {a : ℝ}
    {f : Point → ℝ} (hf : WeightedHolderOn Ω a (1/3) f) :
    WeightedHolderOn Ω (a-1) (1/3) (fun p => f p/p 3) := by
  simpa [sub_eq_add_neg,Real.rpow_neg_one,smul_eq_mul,div_eq_mul_inv,mul_comm] using
    weightedHolder_height_shift hΩ (-1) hf

/-- The literal canonical Higgs remainder and all its first coordinate jets
are built from scalar jets and smooth phase factors, with the y denominators
retained. No desired Higgs Holder estimate enters as a hypothesis. -/
theorem higgs_remainder_jet_holder (d : Data) (K : Set BoundaryPoint)
    (hK : IsCompact K) (ho : K⊆ordinaryBoundary d) (eta beta : ℝ)
    (he : eta≤1) (hb : 0≤beta)
    (hg : WeightedHolderOn (heightWindow K eta) (beta-1) (1/3) (gradientError d))
    (hv : WeightedHolderOn (heightWindow K eta) beta (1/3)
      (fun p => Real.exp (-scalarRemainder d p)-1))
    (hh : WeightedHolderOn (heightWindow K eta) (beta-2) (1/3) (hessianError d)) :
    WeightedHolderOn (heightWindow K eta) (beta-1) (1/3) (higgsRemainder d) ∧
    WeightedHolderOn (heightWindow K eta) (beta-2) (1/3) (higgsRemainderJet d) := by
  let Ω := heightWindow K eta
  have hΩ := heightWindow_height K eta he
  have hp1 : WeightedHolderOn Ω 0 (1/3) (fun p => boundaryT1 d (boundaryPoint p)) :=
    compact_coefficient_holder (ordinaryCylinder d) (closedHeightWindow K) Ω _
      (ordinaryCylinder_open d) (closedHeightWindow_compact K hK) (fun _ hp=>ho hp.1)
      (((phase_fields_smooth d).1.comp KWA3RotationPhysical.boundaryPoint_smooth.contDiffOn
        (fun _ hp=>hp)).of_le (by simp))
      (heightWindow_subset_closed K eta he) hΩ _ (by norm_num) (by norm_num)
  have hp2 : WeightedHolderOn Ω 0 (1/3) (fun p => boundaryT2 d (boundaryPoint p)) :=
    compact_coefficient_holder (ordinaryCylinder d) (closedHeightWindow K) Ω _
      (ordinaryCylinder_open d) (closedHeightWindow_compact K hK) (fun _ hp=>ho hp.1)
      (((phase_fields_smooth d).2.comp KWA3RotationPhysical.boundaryPoint_smooth.contDiffOn
        (fun _ hp=>hp)).of_le (by simp))
      (heightWindow_subset_closed K eta he) hΩ _ (by norm_num) (by norm_num)
  have ht := constant_holder Ω T
  have hrawexp : WeightedHolderOn Ω 0 (1/3) (fun p=>Real.exp (-scalarRemainder d p)) := by
    have hv0 := weightedHolder_lower_weight hΩ hb (by norm_num) (by norm_num) hv
    apply weightedHolder_congr ?_ (weightedHolder_add hv0 (constant_holder Ω (1:ℝ)))
    intro p hp; ring
  have hratio := div_height_holder hΩ hv
  have hratioLow := weightedHolder_lower_weight hΩ (show beta-2≤beta-1 by linarith)
    (by norm_num) (by norm_num) hratio
  have hratio2 : WeightedHolderOn Ω (beta-2) (1/3)
      (fun p=>(Real.exp (-scalarRemainder d p)-1)/(p 3)^2) := by
    have h := div_height_holder hΩ hratio
    convert h using 1
    · ring
    · funext p; simp only [div_div,pow_two]
  have hrate (axis : Fin 4) : WeightedHolderOn Ω 0 (1/3) (fun p=>phaseRate d p axis) := by
    have h := KWA3ActualSourceHolderScalarJets.reference_value_holder d K hK ho eta he
    fin_cases axis
    · exact weightedHolder_zero Ω 0 (1/3)
    · exact weightedHolder_neg (weightedHolder_linear (ContinuousLinearMap.proj 1) h)
    · exact weightedHolder_linear (ContinuousLinearMap.proj 0) h
    · exact weightedHolder_zero Ω 0 (1/3)
  have hdb (axis : Fin 4) : WeightedHolderOn Ω (beta-2) (1/3)
      (fun p=> -Real.exp (-scalarRemainder d p)*timeSpatial (gradientError d p) axis/p 3-
        (Real.exp (-scalarRemainder d p)-1)*(if axis=3 then 1 else 0)/(p 3)^2) := by
    have hfirst := weightedHolder_smul hΩ hrawexp (div_height_holder hΩ (time_holder hg axis))
    have hfirst' : WeightedHolderOn Ω (beta-2) (1/3)
        (fun p=>Real.exp (-scalarRemainder d p)*(timeSpatial (gradientError d p) axis/p 3)) := by
      convert hfirst using 1
      ring
    have hsecond := weightedHolder_linear
      (ContinuousLinearMap.toSpanSingleton ℝ (if axis=3 then (1:ℝ) else 0)) hratio2
    apply weightedHolder_congr ?_ (weightedHolder_add (weightedHolder_neg hfirst')
      (weightedHolder_neg hsecond))
    intro p hp
    simp only [ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
    ring
  constructor
  · apply weightedHolder_pi hΩ _
    intro i
    fin_cases i
    · simpa only [add_zero] using weightedHolder_smul hΩ
        (weightedHolder_linear (ContinuousLinearMap.proj (2:Fin 3)) hg) ht
    · simpa only [add_zero] using weightedHolder_smul hΩ hratio hp1
    · simpa only [add_zero] using weightedHolder_smul hΩ hratio hp2
    · exact weightedHolder_zero Ω (beta-1) (1/3)
  · apply weightedHolder_pi hΩ _
    intro axis
    have hbr : WeightedHolderOn Ω (beta-2) (1/3)
        (fun p=>((Real.exp (-scalarRemainder d p)-1)/p 3)*phaseRate d p axis) := by
      simpa only [add_zero,smul_eq_mul] using weightedHolder_smul hΩ hratioLow (hrate axis)
    have h2 := weightedHolder_smul hΩ hbr hp2
    have h1 := weightedHolder_smul hΩ hbr hp1
    apply weightedHolder_pi hΩ _
    intro i
    fin_cases i
    · simpa only [add_zero] using weightedHolder_smul hΩ
        (time_holder (weightedHolder_linear (ContinuousLinearMap.proj (2:Fin 3)) hh) axis) ht
    · simpa only [add_zero] using weightedHolder_add (weightedHolder_smul hΩ (hdb axis) hp1) h2
    · simpa only [add_zero,sub_eq_add_neg] using weightedHolder_add
        (weightedHolder_smul hΩ (hdb axis) hp2) (weightedHolder_neg h1)
    · exact weightedHolder_zero Ω (beta-2) (1/3)

/-- All inputs are the actual named scalar package and the explicit scalar
Schauder theorem. The output is the canonical Higgs first jet on one common
constructed compact-window height, not a derivative witness chosen freely. -/
theorem compact_higgs_jet_holder (d : Data) (beta : ℝ) (hb : 0≤beta)
    (hI : KWPackagedScalarImport.I0 d beta)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder)
    (K : Set BoundaryPoint) (hK : IsCompact K) (ho : K⊆ordinaryBoundary d) :
    ∃eta : ℝ,0<eta ∧ eta≤1 ∧
      WeightedHolderOn (heightWindow K eta) (beta-1) (1/3) (higgsRemainder d) ∧
      WeightedHolderOn (heightWindow K eta) (beta-2) (1/3) (higgsRemainderJet d) := by
  obtain ⟨e,he,he1,_,hg,hv⟩ := KWA3ActualLowerScalarHolder.compact_lower_scalar_holder
    d beta hb hI K hK ho
  obtain ⟨t,ht,ht1,hh⟩ := KWA3ScalarHolderAssembly.compact_hessian_holder d beta hb hI hSch K hK ho
  have hmin1 : min e t≤1 := (min_le_left _ _).trans he1
  have hsube : heightWindow K (min e t)⊆heightWindow K e :=
    fun p hp=>⟨hp.1,hp.2.1,hp.2.2.trans_le (min_le_left _ _)⟩
  have hsubt : heightWindow K (min e t)⊆heightWindow K t :=
    fun p hp=>⟨hp.1,hp.2.1,hp.2.2.trans_le (min_le_right _ _)⟩
  exact ⟨min e t,lt_min he ht,hmin1,higgs_remainder_jet_holder d K hK ho (min e t) beta
    hmin1 hb (weightedHolder_mono hg hsube) (weightedHolder_mono hv hsube)
      (weightedHolder_mono hh hsubt)⟩

end KWA3ActualHiggsJetHolder
