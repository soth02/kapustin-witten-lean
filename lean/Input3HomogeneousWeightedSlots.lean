import Input3IsotropicPhysicalDilation
import Input3OneSidedWeightScalars
import Input3LocalMultiplier
import Input3WeightedPhysicalSlab
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWFmu370 Input3Period
open KWGraph545
open Input3FiniteForcing (fieldSlots)
open Input3OneSidedAction (weight)
open Input3Shell (ChartBdd)
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3WeightedDilation

theorem weight_factor_smooth (μ : ℝ) : ContDiff ℝ ∞ (fun p : Point => (Input3OneSidedCut.scale (p 3))^μ) := by
  suffices H : ContDiff ℝ ∞ (fun y : ℝ => (Input3OneSidedCut.scale y)^μ) from H.comp (contDiff_apply ℝ ℝ (3 : Fin 4))
  apply contDiff_iff_contDiffAt.mpr
  intro y
  have hpos : 0<Input3OneSidedCut.scale y := by
    by_cases h : y<1
    · rw [Input3OneSidedCut.scale_low h];norm_num
    · have hy : 0<y := by linarith
      rw [Input3OneSidedCut.scale_eq hy];exact div_pos (KWOneSided419.rS1_pos hy) hy
  exact (Real.contDiffAt_rpow_const_of_ne (p:=μ) hpos.ne').comp y (Input3OneSidedCut.smooth_scale y)

theorem homogeneous_base {μ : ℝ} {V : Point→St} (hb : ChartBdd (fun p => (weight μ p)⁻¹ • V p)) :
    ∃ C : ℝ, 0≤C ∧ RhoBound 0 C (fun p => (p 3)^(-μ) • V p) := by
  obtain ⟨hC,hF⟩ := Input3Shell.bounds hb
  obtain ⟨K,hK,hb0,hl⟩ := Input3Localization.compact_coefficients _ (weight_factor_smooth μ)
  have H := Input3Localization.scalar_rho hK hC hb0 hl (show RhoBound 0 _ _ from hF)
  refine ⟨_,mul_nonneg (mul_nonneg (by norm_num) hK) hC,RhoBound_congr ?_ H⟩
  intro p hp
  change (Input3OneSidedCut.scale (p 3))^μ • ((weight μ p)⁻¹ • V p)=(p 3)^(-μ) • V p
  rw [Input3OneSidedCut.scale_eq hp.2.1,Real.div_rpow (KWOneSided419.rS1_pos hp.2.1).le hp.2.1.le,
    weight,Real.rpow_neg hp.2.1.le,smul_smul]
  congr 1
  field_simp [(Real.rpow_pos_of_pos hp.2.1 μ).ne',(Real.rpow_pos_of_pos (KWOneSided419.rS1_pos hp.2.1) μ).ne'];ring

/-- Pulling back all four coordinates preserves each true normalized derivative
and its directed Hölder estimates on the entire target chart. -/
theorem rescaled_slot {k : ℕ} {μ : ℝ} {U : Point→St} (hs : ContDiffOn ℝ 1 U Slab) (i : Fin 5)
    (hb : ChartBdd (fun p => (weight μ p)⁻¹ • fieldSlots U i p)) :
    ∃ C : ℝ, 0≤C ∧ RhoBound k C (fun p => (p 3)^(-μ) • fieldSlots (fun q => U (scale k • q)) i p) := by
  obtain ⟨C,hC,H⟩ := homogeneous_base hb
  have ht := scale_pos k
  have hA := Real.rpow_pos_of_pos ht μ
  have h := RhoBound_smul ((scale k)^μ) (rho_scaled (k:=k) H)
  refine ⟨_,mul_nonneg (abs_nonneg _) hC,RhoBound_congr ?_ h⟩
  intro p hp
  have hd := (hs.contDiffAt (Slab_open.mem_nhds (scale_slab k hp.2))).differentiableAt (by norm_num)
  change (scale k)^μ • (((scale k*p 3)^(-μ)) • fieldSlots U i (scale k • p))=(p 3)^(-μ) • fieldSlots (fun q => U (scale k • q)) i p
  rw [slot_homothety hd,Real.mul_rpow ht.le hp.2.1.le,Real.rpow_neg ht.le,smul_smul,←mul_assoc,
    mul_inv_cancel₀ hA.ne',one_mul]

end Input3WeightedDilation
