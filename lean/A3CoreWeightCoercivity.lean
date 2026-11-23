import A3NormalizedCore
import A3InverseInterface
import A1ScaledAlgebra

/-! Actual static weight conjugation and transfer of core coercivity.
This does not prove coercivity at weight zero, nor weighted surjectivity. -/
noncomputable section
set_option maxHeartbeats 1000000
namespace KWA3CoreWeightCoercivity
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWMinimumTarget
open KWAlignedAugmentedSource KWWeightedAugmentedSource KWRegularityImports
open KWA2CoreSobolev KWA2WeightedCore KWCoreEnergyFinite KWA3EnergyCarrier
open KWA3NormalizedCore KWA1IntegralWeight KWA1JetCoefficients KWA1LocalRows
open KWA3OutputL2 KWA3StaticCore KWA3InverseInterface
open MeasureTheory Set Filter

/-- All eight actual height-symbol rows, including the positive gauge row. -/
def heightOutput (x:JetValue) : Value :=
  ![fun k=>-x (0,1,2,k),fun k=>x (0,1,1,k),fun k=>-x (0,0,0,k),fun k=>-x (0,1,0,k),
    fun k=>-x (0,0,1,k),fun k=>-x (0,0,2,k),fun k=>-x (0,1,3,k),fun k=>x (0,0,3,k)]

theorem static_height_shift (d:Data) (p:Point) (x:JetValue) :
    staticCoefficients d p (heightShift x)=heightOutput x := by
  change rows (correctionValue (staticBackground d) p)
    (referenceData (p 3) (heightShift x))=_
  rw [KWA1ScaledAlgebra.rows_split]
  have hz:(referenceData (p 3) (heightShift x)).1=0 := by
    apply Prod.ext <;> ext i k <;>
      simp [referenceData,slotValue,heightShift_apply]
  rw [hz,map_zero,zero_add]
  ext r k
  fin_cases r <;> simp [KWA1LocalRows.principal,referenceData,slotDerivative,heightShift_apply,heightOutput]

theorem height_output_norm (x:JetValue) : ‖pack (heightOutput x)‖≤‖x‖ := by
  have he:‖pack (heightOutput x)‖^2=‖heightShift x‖^2 := by
    rw [pack_norm_sq,EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
    simp [KWAlignedAugmentedSource.density,heightOutput,heightShift_apply,
      Fintype.sum_prod_type,Fin.sum_univ_succ]
    ring
  have hn:‖pack (heightOutput x)‖=‖heightShift x‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  rw [hn]
  exact heightShift_bound x

/-- This is an identity of actual operator outputs and actual derivatives.
The correction has a plus sign and contains the Hardy slot, not a raw value. -/
theorem actual_conjugation (d:Data) (nu:ℝ) (u:Correction) (hu:Core u)
    (p:Point) (hp:p∈halfSpace) :
    weightedOutput nu (KWA1Operator.staticLinear d u) p =
      KWA1Operator.staticLinear d (weightedCorrection nu u) p +
        (nu/(1+p 3)) • heightOutput (energyJet nu u p) := by
  rw [weighted_static_expansion d nu u hu p hp]
  change staticCoefficients d p
    (energyJet nu u p+(nu/(1+p 3)) • heightShift (energyJet nu u p))=_
  rw [map_add,map_smul,static_height_shift,
    KWA1ActualCoefficients.actual_static_coefficients d (weightedCorrection nu u) p hp,
    ←normalized_jet]

theorem core_norm_normalized (nu:ℝ) (u:Correction) (hu:Core u) :
    ‖coreElement 0 (weightedCorrection nu u) (core_weighted nu u hu)‖=
      ‖coreElement nu u hu‖ := by
  have he:coreRepresentative 0 (weightedCorrection nu u) (core_weighted nu u hu)=
      coreRepresentative nu u hu := by
    apply Lp.ext
    filter_upwards [coreRepresentative_represents 0 (weightedCorrection nu u) (core_weighted nu u hu),
      coreRepresentative_represents nu u hu] with p h0 hn
    rw [h0,hn,normalized_jet nu u p]
  change ‖coreRepresentative 0 (weightedCorrection nu u) (core_weighted nu u hu)‖=_
  rw [he]
  rfl

/-- The norm-one actual height symbol gives exactly |nu|, without a
background bound, scalar asymptotics, or an assumed conjugation formula. -/
theorem core_output_difference_bound (d:Data) (hs:ScalarSmooth d) (nu:ℝ)
    (u:Correction) (hu:Core u) :
    ‖staticCoreOutput d hs nu u hu-
      staticCoreOutput d hs 0 (weightedCorrection nu u) (core_weighted nu u hu)‖
      ≤ |nu| * ‖coreElement nu u hu‖ := by
  change ‖staticCoreOutput d hs nu u hu-
      staticCoreOutput d hs 0 (weightedCorrection nu u) (core_weighted nu u hu)‖
      ≤ |nu| * ‖coreRepresentative nu u hu‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul (g:=coreRepresentative nu u hu)
  have hH:MeasurableSet (halfSpace:Set Point):=
    (isOpen_lt continuous_const (continuous_apply 3)).measurableSet
  filter_upwards [staticCoreOutput_represents d hs nu u hu,
    staticCoreOutput_represents d hs 0 (weightedCorrection nu u) (core_weighted nu u hu),
    coreRepresentative_represents nu u hu,
    Lp.coeFn_sub (staticCoreOutput d hs nu u hu)
      (staticCoreOutput d hs 0 (weightedCorrection nu u) (core_weighted nu u hu)),
    ae_restrict_mem hH] with p hn h0 hj hsub hp
  change ‖(staticCoreOutput d hs nu u hu-
      staticCoreOutput d hs 0 (weightedCorrection nu u) (core_weighted nu u hu)) p‖≤
      |nu| * ‖coreRepresentative nu u hu p‖
  rw [hsub,Pi.sub_apply,hn,h0,hj]
  have hw:weightedOutput 0 (KWA1Operator.staticLinear d (weightedCorrection nu u)) p=
      KWA1Operator.staticLinear d (weightedCorrection nu u) p := by
    simp [weightedOutput,weight]
  rw [hw,actual_conjugation d nu u hu p hp]
  have hpack_add (a b:Value) : pack (a+b)=pack a+pack b := rfl
  have hpack_smul (c:ℝ) (a:Value) : pack (c • a)=c • pack a := rfl
  rw [hpack_add,add_sub_cancel_left,hpack_smul,norm_smul,Real.norm_eq_abs]
  have ht:|nu/(1+p 3)|≤|nu| := by
    rw [abs_div,abs_of_pos (by have hy:0<p 3:=hp; linarith : 0<1+p 3)]
    exact div_le_self (abs_nonneg nu) (by have hy:0<p 3:=hp; linarith)
  exact (mul_le_mul_of_nonneg_left (height_output_norm _) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right ht (norm_nonneg _))

/-- Only the unweighted coercivity clause is consumed. The annihilator
clause of INV is deliberately absent; no onto conclusion is inferred. -/
theorem weighted_core_coercivity (d:Data) (hs:ScalarSmooth d) (nu C:ℝ)
    (hC:0≤C) (hsmall:C*|nu|<1)
    (hbase:∀u:Correction,∀hu:Core u,
      ‖coreElement 0 u hu‖≤C*‖staticCoreOutput d hs 0 u hu‖)
    (u:Correction) (hu:Core u) :
    ‖coreElement nu u hu‖≤(C/(1-C*|nu|))*‖staticCoreOutput d hs nu u hu‖ := by
  have hb:=hbase (weightedCorrection nu u) (core_weighted nu u hu)
  rw [core_norm_normalized] at hb
  have hd:=core_output_difference_bound d hs nu u hu
  have ht:=norm_sub_le (staticCoreOutput d hs nu u hu)
    (staticCoreOutput d hs nu u hu-
      staticCoreOutput d hs 0 (weightedCorrection nu u) (core_weighted nu u hu))
  rw [sub_sub_cancel] at ht
  have hdpos:0<1-C*|nu|:=by linarith
  rw [div_mul_eq_mul_div,(le_div_iff₀ hdpos)]
  nlinarith

end KWA3CoreWeightCoercivity
