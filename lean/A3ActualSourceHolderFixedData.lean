import A3ActualSourceHolderScalarJets
import A3ActualSourceHolderRegularizer
import A3ActualSourceHolderConnectionJet
import A3ActualLowerScalarHolder

noncomputable section
namespace KWA3ActualSourceHolderFixedData
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryTrace KWTargetScalarResidualInput KWStaticKWReconstruction KWStaticKWAlgebra
open KWActualConnectionBounds KWConnectionGeometryPolynomial KWActualNormalizedSource
open KWA3HolderSpace KWA3HolderWeight KWA3InitialHolderData
open KWA3ActualSourceHolderPolynomial KWA3ActualSourceHolderScalarJets
open KWA3ActualSourceHolderRegularizer KWA3ActualBackgroundHolderGeometry
open KWA3ActualBackgroundHolderRatio KWA3ActualLowerScalarHolder Set

/-- All five literal fixed-data blocks are supplied from the scalar import
and scalar Schauder theorem. No geometry, normalized jet, or source Holder
estimate is assumed. The spin multiplier 1 is retained and rescaled too. -/
theorem compact_normalized_fixed_data_holder (d : Data) (beta : ℝ)
    (hb : 0≤beta) (hb2 : beta<2) (hI : KWPackagedScalarImport.I0 d beta)
    (hSch : KWA3ScalarSchauder.ClassicalScalarSchauder)
    (K : Set BoundaryPoint) (hK : IsCompact K) (ho : K⊆ordinaryBoundary d) :
    ∃eta:ℝ,0<eta ∧ eta≤1 ∧
      WeightedHolderOn (heightWindow K eta) 0 (1/3)
        (fun p=>heightWeight beta (p 3) • fixedData d p) := by
  obtain ⟨eg,heg,heg1,_,hgrad,_⟩ := compact_lower_scalar_holder d beta hb hI K hK ho
  obtain ⟨ej,hej,hej1,hjet⟩ := compact_tangential_derivative_holder d beta hb hb2 hI hSch K hK ho
  let eta := min eg ej
  have heta : 0<eta := lt_min heg hej
  have heta1 : eta≤1 := (min_le_left _ _).trans heg1
  have hΩ := heightWindow_height K eta heta1
  have hgrad' := weightedHolder_mono hgrad (show heightWindow K eta⊆heightWindow K eg from
    fun p hp=>⟨hp.1,hp.2.1,hp.2.2.trans_le (min_le_left _ _)⟩)
  have hjet' := weightedHolder_mono hjet (show heightWindow K eta⊆heightWindow K ej from
    fun p hp=>⟨hp.1,hp.2.1,hp.2.2.trans_le (min_le_right _ _)⟩)
  have hgradLow := weightedHolder_lower_weight hΩ (show beta-2≤beta-1 by linarith)
    (by norm_num : (0:ℝ)<1/3) (by norm_num : (1:ℝ)/3≤1) hgrad'
  have href := weightedHolder_lower_weight hΩ (show beta-2≤0 by linarith)
    (by norm_num : (0:ℝ)<1/3) (by norm_num : (1:ℝ)/3≤1)
    (reference_value_holder d K hK ho eta heta1)
  have hg : WeightedHolderOn (heightWindow K eta) (beta-2) (1/3)
      (fun p=>fun i:Fin 2=>gradient (U d) i.castSucc p) := by
    apply weightedHolder_pi hΩ
    intro i
    have h := weightedHolder_add
      (weightedHolder_linear (ContinuousLinearMap.proj i.castSucc) hgradLow)
      (weightedHolder_linear (ContinuousLinearMap.proj i) href)
    apply weightedHolder_congr _ h
    intro p hp
    fin_cases i <;> simp [gradientError]
  obtain ⟨hr,hrj⟩ := compact_regularizer_holder d K hK ho eta heta1
  have hrLow := weightedHolder_lower_weight hΩ (show beta-2≤0 by linarith)
    (by norm_num : (0:ℝ)<1/3) (by norm_num : (1:ℝ)/3≤1) hr
  have hrjLow := weightedHolder_lower_weight hΩ (show beta-2≤0 by linarith)
    (by norm_num : (0:ℝ)<1/3) (by norm_num : (1:ℝ)/3≤1) hrj
  have hconst : WeightedHolderOn (heightWindow K eta) 0 (1/3) (fun _ : Point=>(1:ℝ)) :=
    compact_coefficient_holder (ordinaryCylinder d) (closedHeightWindow K)
      (heightWindow K eta) _ (ordinaryCylinder_open d) (closedHeightWindow_compact K hK)
      (fun p hp=>ho hp.1) contDiffOn_const (heightWindow_subset_closed K eta heta1)
      hΩ (1/3) (by norm_num) (by norm_num)
  have hz := weightedHolder_lower_weight hΩ (show beta-2≤0 by linarith)
    (by norm_num : (0:ℝ)<1/3) (by norm_num : (1:ℝ)/3≤1) hconst
  have hdata : WeightedHolderOn (heightWindow K eta) (beta-2) (1/3) (fixedData d) :=
    weightedHolder_prod hg (weightedHolder_prod hrLow (weightedHolder_prod hjet'
      (weightedHolder_prod hrjLow hz)))
  refine ⟨eta,heta,heta1,?_⟩
  apply weightedHolder_congr _ (holder_normalized hdata)
  intro p hp
  simp only [normalizedField,heightWeight,show -(beta-2)=2-beta by ring]

end KWA3ActualSourceHolderFixedData
