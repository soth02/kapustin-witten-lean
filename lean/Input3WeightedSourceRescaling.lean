import Input3CompressedSourceExtension
import Input3HomogeneousWeightedSlots
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWA3HolderSpace
open Input3Period KWGraph545 KWOneSided419
open Input3OneSidedAction (weight)
open Input3OneSidedRaw (normalized)
open Input3Shell (ChartBdd)
open MWLitLprimeCLM775
set_option autoImplicit false
noncomputable section
namespace Input3WeightedDilation

noncomputable def compressed (k : ℕ) (H : Point→St) := baseCopy (fun q => H ((scale k)⁻¹ • q))
noncomputable def baseForcing (k : ℕ) (μ : ℝ) (H : Point→St) (q : Point) :=
  (q 3)⁻¹ • (weight μ q • ((scale k)^(-μ) • compressed k H q))

theorem compressed_cont {k : ℕ} {H : Point→St} {C : ℝ} (h : ScaledHolderBound halfSpace (1/3) C H)
    (hoff : ∀ p∈halfSpace, p∉Q0box k → H p=0) : ContinuousOn (compressed k H) Slab := by
  apply base_cont (holder_cont (compressed_bound (inv_pos.mpr (scale_pos k)) h))
  intro p hp ho
  apply hoff _ (mul_pos (inv_pos.mpr (scale_pos k)) hp.1)
  intro hh
  exact ho (by simpa only [smul_inv_smul₀ (scale_pos k).ne'] using scale_cell k hh)

theorem compressed_read (k : ℕ) (H : Point→St) {p : Point} (hp : p∈Q0box k) :
    compressed k H (scale k • p)=H p := by
  rw [compressed,base_read _ (scale_cell k hp),inv_smul_smul₀ (scale_pos k).ne']

theorem base_admissible {k : ℕ} {μ : ℝ} {H : Point→St} {C : ℝ} (hC : 0≤C)
    (h : ScaledHolderBound halfSpace (1/3) C H) (hoff : ∀ p∈halfSpace, p∉Q0box k → H p=0) :
    ContinuousOn (baseForcing k μ H) Slab ∧ PeriodicInterior 0 (baseForcing k μ H) ∧
      ChartBdd (normalized μ (baseForcing k μ H)) := by
  have hc := compressed_cont h hoff
  have hW : ContinuousOn (weight μ) Slab := by
    have hr : Continuous rS1 := (show ContDiff ℝ 1 rS1 from rS1_contDiff).continuous
    apply ((hr.comp (continuous_apply (3 : Fin 4))).continuousOn.rpow_const)
    intro p hp;exact Or.inl (rS1_pos hp.1).ne'
  refine ⟨((continuous_apply (3:Fin 4)).continuousOn.inv₀ (fun p hp => hp.1.ne')).smul
    (hW.smul (continuousOn_const.smul hc)),?_,?_⟩
  · intro p hp j
    let v : Point := Pi.single j.castSucc (2*a 0)
    have hz : v 3=0 := Pi.single_eq_of_ne (Fin.castSucc_lt_last j).ne' _
    have he : (p+v) 3=p 3 := by rw [Pi.add_apply,hz,add_zero]
    change baseForcing k μ H (p+v)=baseForcing k μ H p
    simp only [baseForcing,weight,he]
    rw [show compressed k H (p+v)=compressed k H p from base_periodic _ p hp j]
  · have Hq := compressed_bound (inv_pos.mpr (scale_pos k)) h
    have hr : RhoBound 0 C (fun q => H ((scale k)⁻¹ • q)) :=
      ⟨fun p hp => Hq.1 p hp.2,fun p hp q hq hd => Hq.2 p hp.2 q hq.2 hd⟩
    have hn := RhoBound_smul ((scale k)^(-μ)) hr
    apply bdd_of_rho (mul_nonneg (abs_nonneg _) hC)
    apply RhoBound_congr _ hn
    intro q hq
    change _=(weight μ q)⁻¹ • (q 3 • ((q 3)⁻¹ • (weight μ q • ((scale k)^(-μ) • compressed k H q))))
    rw [smul_inv_smul₀ hq.2.1.ne',inv_smul_smul₀ (Input3OneSidedAction.weight_pos μ hq.2).ne',
      compressed,base_read _ hq]
    rfl

/-- The source at the pulled-back point is the unscaled physical forcing. The
height-one condition is used exactly where the original radius equals the height. -/
theorem forcing_read {k : ℕ} (μ : ℝ) (H : Point→St) (hz : ∀ p : Point, 1<p 3 → H p=0)
    {p : Point} (hp : p∈Q0box k) :
    scale k • baseForcing k μ H (scale k • p)=(p 3)^(μ-1) • H p := by
  have ht := scale_pos k
  have hy := hp.2.1
  rw [baseForcing,compressed_read k H hp,weight,scale_height]
  by_cases hl : p 3≤1
  · rw [rS1_lo ((mul_le_mul_of_nonneg_right (scale_le_one k) hy.le).trans (by simpa using hl)),
      Real.mul_rpow ht.le hy.le,Real.rpow_neg ht.le,Real.rpow_sub hy,Real.rpow_one]
    simp only [smul_smul]
    congr 1
    field_simp [ht.ne',hy.ne',(Real.rpow_pos_of_pos ht μ).ne'];ring
  · simp only [hz p (lt_of_not_ge hl),smul_zero]

end Input3WeightedDilation
