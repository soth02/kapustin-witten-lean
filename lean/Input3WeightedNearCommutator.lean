import Input3DefiningWeightDifference
import Input3AllAngleNearSize
import Input3MatrixShells
open MeasureTheory Set Filter KWTargetPerturbation Input3PhysicalKernel Input3Shell
open MWLitSmoothCutoffAdmissibility1197 KWMW268
set_option autoImplicit false
noncomputable section
namespace Input3WeightedNear

noncomputable def comm (μ : ℝ) (ζ : ℝ → ℝ) (i : Fin 5) (p q : Point) :=
  ((rS (q 3)/rS (p 3))^μ-1) • near ζ i p q

/-- Conjugating the actual near kernel by the original weight produces an absolutely
integrable correction, including for the four critical-order rows. -/
theorem commutator : ∃ K : ℝ, 0<K ∧ ∀ (μ : ℝ), -1≤μ → μ≤1 → ∀ {ζ : ℝ → ℝ},
    ZetaAdmSmooth1197 ζ → ∀ (i : Fin 5) (p : Point), p∈KWMW272.Slab → p 3≤3 →
    IntegrableOn (fun q => ‖comm μ ζ i p q‖) {q : Point | q 3≤3} sourceMeasure ∧
    (∫ q in {q : Point | q 3≤3}, ‖comm μ ζ i p q‖ ∂sourceMeasure) ≤ K := by
  obtain ⟨A,hA,HA⟩ := Input3NearKernelSize.size
  obtain ⟨C,hC,HC⟩ := defining_weight_difference
  refine ⟨96*(A*C),by positivity,?_⟩
  intro μ hm hm' ζ hζ i p hp h3
  let E := {q : Point | q 3≤3}
  have hE : MeasurableSet E := measurableSet_le (measurable_pi_apply (3:Fin 4)) measurable_const
  let V := shellWeight p (-4+1/3) (1/32)
  have he : V = Input3NearVolume.profile p (Input3NearVolume.bandPower 0 (1/32) (-4+1/3)) :=
    weight_profile p hp.1 _ _ _
  obtain ⟨hi,hv⟩ := Input3NearVolume.near p hp.1 (1/32) (by norm_num) (by norm_num)
  rw [←he] at hi hv
  have vpos (q : Point) : 0≤V q := indicator_nonneg
    (fun x h => mul_nonneg (Real.rpow_nonneg hp.1.le _) (Real.rpow_nonneg (show 0≤x from h.1.le) _)) _
  have hwm : Measurable (fun q : Point => (rS (q 3)/rS (p 3))^μ) :=
    (((rS_contDiff (n:=1)).continuous.measurable.comp (measurable_pi_apply (3:Fin 4))).div_const _).pow_const _
  have hcm : Measurable (comm μ ζ i p) := (hwm.sub measurable_const).smul (near_measurable hζ i p)
  have hdom : ∀ᵐ q ∂sourceMeasure.restrict E, ‖comm μ ζ i p q‖ ≤ (A*C)*V q := by
    filter_upwards [ae_restrict_mem (μ:=sourceMeasure) hE,ae_restrict_of_ae Input3FiniteDimg.ae_cell] with q hq hcell
    unfold comm
    apply (norm_smul_le ((rS (q 3)/rS (p 3))^μ-1) (near ζ i p q)).trans
    rw [Real.norm_eq_abs]
    by_cases hz : near ζ i p q = 0
    · rw [hz,norm_zero,mul_zero]; exact mul_nonneg (mul_nonneg hA.le hC.le) (vpos q)
    obtain ⟨hn,hsm⟩ := near_support hζ i p q hz
    have hr : 0<rT p q := lt_of_le_of_ne (Real.sqrt_nonneg _) hn.symm
    let t := rT p q / p 3
    have ht : 0<t := div_pos hr hp.1
    have ht1 : t≤1 := by change t<1/32 at hsm; linarith
    have hdist : |q 3-p 3| ≤ rT p q := by rw [abs_sub_comm]; exact (radius_coords p q).2
    have hhalf : p 3/2 ≤ q 3 := by linarith [(abs_le.mp hdist).1,(div_lt_iff₀ hp.1).mp hsm,hp.1]
    have hw := (HC μ (p 3) (q 3) hm hm' hp.1 h3 hcell.2.1 hq hhalf).trans
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdist hp.1.le) hC.le)
    have hn := HA hζ i p q hp hcell.2 hn
    have hα : t ≤ t^(1/3:ℝ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' ht.le ht1 (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1/3:ℝ)≤1)
    have hexp : t^(-nu i) ≤ t^(-4:ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_ge ht ht1
      unfold nu; split <;> norm_num
    have H1 := hw.trans (mul_le_mul_of_nonneg_left hα hC.le)
    have H2 := hn.trans (mul_le_mul_of_nonneg_left hexp (mul_nonneg hA.le (Real.rpow_nonneg hp.1.le _)))
    have H3 := mul_le_mul H1 H2 (norm_nonneg _) (mul_nonneg hC.le (Real.rpow_nonneg ht.le _))
    apply H3.trans_eq
    change _ = (A*C)*((Ioc (0:ℝ) (1/32)).indicator (fun x => (p 3)^(-3:ℝ)*x^(-4+1/3:ℝ)) t)
    rw [indicator_of_mem (show t∈Ioc (0:ℝ) (1/32) from ⟨ht,hsm.le⟩),Real.rpow_add ht]
    ring
  have hbig : Integrable (fun q => (A*C)*V q) sourceMeasure := hi.const_mul _
  have hfi : IntegrableOn (fun q => ‖comm μ ζ i p q‖) E sourceMeasure :=
    hbig.integrableOn.mono' hcm.norm.aestronglyMeasurable (hdom.mono (fun q h => by simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using h))
  refine ⟨hfi,(integral_mono_ae hfi hbig.integrableOn hdom).trans ?_⟩
  apply (setIntegral_le_integral hbig (Eventually.of_forall (fun q => mul_nonneg (mul_nonneg hA.le hC.le) (vpos q)))).trans
  rw [integral_const_mul]
  have hcap : (1/32:ℝ)^(1/3:ℝ) ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  nlinarith only [mul_le_mul_of_nonneg_left (hv.trans (show 96*(1/32:ℝ)^(1/3:ℝ) ≤ 96 by linarith)) (mul_nonneg hA.le hC.le)]

end Input3WeightedNear
