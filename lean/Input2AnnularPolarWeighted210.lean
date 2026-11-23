import Input2HalfSpacePolar209
import Input2RootpointLocalMass855
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.L2Space
set_option autoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal
namespace Input2AnnularPolarWeighted210
theorem annular_polar_weighted_memLp
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
    (c r0 r1 : ℝ) (hc : c = d.a ∨ c = -d.a)
    (hr0 : 0 < r0) (hr01 : r0 < r1)
    (hsep : r1 < 2 * |d.a| ∨ d.a = 0) :
    MemLp
      (fun z : (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ×
          (Set.Ioi (0 : ℝ)) =>
        Real.sqrt ((z.2 : ℝ) /
            (z.1 : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)) •
          (((u : Carrier muX) : X3 → CValue)
            (fun j : Fin 3 =>
              (if j = 0 then c else 0) +
                (z.2 : ℝ) * (z.1 : EuclideanSpace ℝ (Fin 3)) j)))
      2
      (((((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
            {omega : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 |
              0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}).prod
          ((Measure.volumeIoiPow 0).restrict
            {r : Set.Ioi (0 : ℝ) | r0 < (r : ℝ) ∧ (r : ℝ) < r1}))) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let Sphere3 := Metric.sphere (0 : E3) 1
  let Ray := Set.Ioi (0 : ℝ)
  let P_c : Sphere3 × Ray → X3 :=
    fun z j => (if j = 0 then c else 0) + (z.2 : ℝ) * (z.1 : E3) j
  let Q_c : X3 → ℝ := fun x => (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2
  let K : Set X3 := {x : X3 | 0 ≤ x 2 ∧ r0 ^ 2 ≤ Q_c x ∧ Q_c x ≤ r1 ^ 2}
  have hr1 : 0 < r1 := lt_trans hr0 hr01
  have hQ_cont : Continuous Q_c :=
    ((((continuous_apply (0 : Fin 3)).sub continuous_const).pow 2).add
      ((continuous_apply (1 : Fin 3)).pow 2)).add ((continuous_apply (2 : Fin 3)).pow 2)
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const (continuous_apply (2 : Fin 3))).inter
      ((isClosed_le continuous_const hQ_cont).inter (isClosed_le hQ_cont continuous_const))
  have hK : IsCompact K := by
    refine (isCompact_Icc (a := ![c - r1, -r1, 0]) (b := ![c + r1, r1, r1])).of_isClosed_subset
      hK_closed ?_
    intro x hx
    rcases hx with ⟨hx2_nonneg, _, hQ_le⟩
    have h0_sq : (x 0 - c) ^ 2 ≤ r1 ^ 2 := by
      dsimp [Q_c] at hQ_le
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    have h1_sq : x 1 ^ 2 ≤ r1 ^ 2 := by
      dsimp [Q_c] at hQ_le
      nlinarith [sq_nonneg (x 0 - c), sq_nonneg (x 2)]
    have h2_sq : x 2 ^ 2 ≤ r1 ^ 2 := by
      dsimp [Q_c] at hQ_le
      nlinarith [sq_nonneg (x 0 - c), sq_nonneg (x 1)]
    refine ⟨fun i => ?_, fun i => ?_⟩
    · fin_cases i
      · dsimp
        by_contra hlt
        push_neg at hlt
        nlinarith
      · dsimp
        by_contra hlt
        push_neg at hlt
        nlinarith
      · dsimp
        exact hx2_nonneg
    · fin_cases i
      · dsimp
        by_contra hlt
        push_neg at hlt
        nlinarith
      · dsimp
        by_contra hlt
        push_neg at hlt
        nlinarith
      · dsimp
        by_contra hlt
        push_neg at hlt
        nlinarith
  have hhalf : K ⊆ {x : X3 | 0 ≤ x 2} := fun _ hx => hx.1
  have hroots : Disjoint K ({![d.a, 0, 0], ![-d.a, 0, 0]} : Set X3) := by
    refine Set.disjoint_left.mpr (fun x hxK hxR => ?_)
    rcases hxK with ⟨_, hr0_le, hr1_le⟩
    dsimp [Q_c] at hr0_le hr1_le
    have habs_sq : |d.a| ^ 2 = d.a ^ 2 := sq_abs d.a
    rcases Set.mem_insert_iff.mp hxR with hpos | hneg
    · have hx0 : x 0 = d.a := congrFun hpos 0
      have hx1 : x 1 = 0 := congrFun hpos 1
      have hx2 : x 2 = 0 := congrFun hpos 2
      rw [hx0, hx1, hx2] at hr0_le hr1_le
      rcases hc with hca | hca
      · rw [hca] at hr0_le
        nlinarith
      · rw [hca] at hr0_le hr1_le
        rcases hsep with hlt | ha0
        · nlinarith
        · rw [ha0] at hr0_le
          nlinarith
    · rw [Set.mem_singleton_iff] at hneg
      have hx0 : x 0 = -d.a := congrFun hneg 0
      have hx1 : x 1 = 0 := congrFun hneg 1
      have hx2 : x 2 = 0 := congrFun hneg 2
      rw [hx0, hx1, hx2] at hr0_le hr1_le
      rcases hc with hca | hca
      · rw [hca] at hr0_le hr1_le
        rcases hsep with hlt | ha0
        · nlinarith
        · rw [ha0] at hr0_le
          nlinarith
      · rw [hca] at hr0_le
        nlinarith
  let u0 : X3 → CValue := ((u : Carrier muX) : X3 → CValue)
  let g : X3 → ℝ := K.indicator (fun x : X3 => ‖u0 x‖ ^ 2 / x 2)
  have h_cart : Integrable g muX :=
    Input2RootpointLocalMass855.rootpoint_local_inverse_height_mass d hs u K hK hhalf hroots
  let SphUp : Set Sphere3 := {omega : Sphere3 | 0 < (omega : E3) (2 : Fin 3)}
  let sigmaPlus : Measure Sphere3 := ((volume : Measure E3).toSphere).restrict SphUp
  let Ann : Set Ray := {r : Ray | r0 < (r : ℝ) ∧ (r : ℝ) < r1}
  let muAnn0 : Measure (Sphere3 × Ray) := sigmaPlus.prod ((Measure.volumeIoiPow 0).restrict Ann)
  have h_mp : MeasurePreserving P_c (sigmaPlus.prod (Measure.volumeIoiPow 2)) muX :=
    Input2HalfSpacePolar209.halfSpace_polar_measure_preserving c
  have h_pull : Integrable (g ∘ P_c) (sigmaPlus.prod (Measure.volumeIoiPow 2)) :=
    (h_mp.integrable_comp h_cart.aestronglyMeasurable).mpr h_cart
  have h_pull_rest :
      Integrable (g ∘ P_c)
        ((sigmaPlus.prod (Measure.volumeIoiPow 2)).restrict (Set.univ ×ˢ Ann)) :=
    h_pull.restrict
  have h_prod_rest_eq :
      (sigmaPlus.prod (Measure.volumeIoiPow 2)).restrict (Set.univ ×ˢ Ann) =
        sigmaPlus.prod ((Measure.volumeIoiPow 2).restrict Ann) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  rw [h_prod_rest_eq] at h_pull_rest
  have hAnn_meas : MeasurableSet Ann :=
    (measurableSet_lt measurable_const measurable_subtype_coe).inter
      (measurableSet_lt measurable_subtype_coe measurable_const)
  have h_vol2 :
      Measure.volumeIoiPow 2 =
        (Measure.volumeIoiPow 0).withDensity (fun r : Ray => ENNReal.ofReal ((r : ℝ) ^ 2)) := by
    have h0 : Measure.volumeIoiPow 0 = Measure.comap Subtype.val (volume : Measure ℝ) := by
      simp [Measure.volumeIoiPow]
    rw [h0, Measure.volumeIoiPow]
  have h_dens_r : Measurable (fun r : Ray => ENNReal.ofReal ((r : ℝ) ^ 2)) :=
    (measurable_subtype_coe.pow_const 2).ennreal_ofReal
  have h_prod_dens :
      sigmaPlus.prod ((Measure.volumeIoiPow 2).restrict Ann) =
        muAnn0.withDensity (fun z : Sphere3 × Ray => ENNReal.ofReal ((z.2 : ℝ) ^ 2)) := by
    rw [h_vol2, restrict_withDensity hAnn_meas, prod_withDensity_right h_dens_r]
  rw [h_prod_dens] at h_pull_rest
  have h_dens_z : Measurable (fun z : Sphere3 × Ray => ENNReal.ofReal ((z.2 : ℝ) ^ 2)) :=
    h_dens_r.comp measurable_snd
  have h_lt_top : ∀ᵐ z : Sphere3 × Ray ∂muAnn0, ENNReal.ofReal ((z.2 : ℝ) ^ 2) < ∞ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  have h_smul :
      Integrable
        (fun z : Sphere3 × Ray =>
          (ENNReal.ofReal ((z.2 : ℝ) ^ 2)).toReal • (g (P_c z)))
        muAnn0 :=
    (integrable_withDensity_iff_integrable_smul' h_dens_z h_lt_top).mp h_pull_rest
  have h_meas_sph2 : Measurable (fun omega : Sphere3 => (omega : E3) (2 : Fin 3)) :=
    (measurable_pi_apply (2 : Fin 3)).comp
      ((EuclideanSpace.measurableEquiv (Fin 3)).measurable.comp measurable_subtype_coe)
  have hSphUp_meas : MeasurableSet SphUp :=
    measurableSet_lt measurable_const h_meas_sph2
  have h_ae_mem : ∀ᵐ z : Sphere3 × Ray ∂muAnn0, z ∈ SphUp ×ˢ Ann := by
    have h_muAnn0_eq :
        muAnn0 =
          (((volume : Measure E3).toSphere).prod (Measure.volumeIoiPow 0)).restrict
            (SphUp ×ˢ Ann) :=
      Measure.prod_restrict SphUp Ann
    rw [h_muAnn0_eq]
    exact ae_restrict_mem (hSphUp_meas.prod hAnn_meas)
  let F : Sphere3 × Ray → CValue :=
    fun z => Real.sqrt ((z.2 : ℝ) / (z.1 : E3) (2 : Fin 3)) • u0 (P_c z)
  have h_norm_sq : Integrable (fun z : Sphere3 × Ray => ‖F z‖ ^ 2) muAnn0 := by
    refine h_smul.congr ?_
    filter_upwards [h_ae_mem] with z hz
    rcases hz with ⟨hb_pos, hr0_lt, hr_lt_r1⟩
    have hb : 0 < (z.1 : E3) (2 : Fin 3) := hb_pos
    have hR : 0 < (z.2 : ℝ) := z.2.2
    have hPc0 : P_c z 0 - c = (z.2 : ℝ) * (z.1 : E3) 0 := by simp [P_c]
    have hPc1 : P_c z 1 = (z.2 : ℝ) * (z.1 : E3) 1 := by simp [P_c]
    have hPc2 : P_c z 2 = (z.2 : ℝ) * (z.1 : E3) (2 : Fin 3) := by simp [P_c]
    have h_sph_sum : (z.1 : E3) 0 ^ 2 + (z.1 : E3) 1 ^ 2 + (z.1 : E3) 2 ^ 2 = 1 := by
      have hmem : (z.1 : E3) ∈ Metric.sphere (0 : E3) 1 := z.1.2
      rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, Set.mem_setOf_eq,
        Fin.sum_univ_three] at hmem
      linarith
    have hQ_Pc : Q_c (P_c z) = (z.2 : ℝ) ^ 2 := by
      dsimp [Q_c]
      rw [hPc0, hPc1, hPc2]
      calc
        ((z.2 : ℝ) * (z.1 : E3) 0) ^ 2 + ((z.2 : ℝ) * (z.1 : E3) 1) ^ 2 +
            ((z.2 : ℝ) * (z.1 : E3) (2 : Fin 3)) ^ 2
          = (z.2 : ℝ) ^ 2 * ((z.1 : E3) 0 ^ 2 + (z.1 : E3) 1 ^ 2 + (z.1 : E3) 2 ^ 2) := by ring
        _ = (z.2 : ℝ) ^ 2 * 1 := by rw [h_sph_sum]
        _ = (z.2 : ℝ) ^ 2 := mul_one _
    have hPc_mem : P_c z ∈ K := by
      refine ⟨?_, ?_, ?_⟩
      · rw [hPc2]
        exact mul_nonneg hR.le hb.le
      · rw [hQ_Pc]
        nlinarith
      · rw [hQ_Pc]
        nlinarith
    have hg_val : g (P_c z) = ‖u0 (P_c z)‖ ^ 2 / ((z.2 : ℝ) * (z.1 : E3) (2 : Fin 3)) := by
      dsimp [g]
      rw [Set.indicator_of_mem hPc_mem, hPc2]
    have h_toReal : (ENNReal.ofReal ((z.2 : ℝ) ^ 2)).toReal = (z.2 : ℝ) ^ 2 :=
      ENNReal.toReal_ofReal (sq_nonneg _)
    have hF_norm :
        ‖F z‖ ^ 2 = ((z.2 : ℝ) / (z.1 : E3) (2 : Fin 3)) * ‖u0 (P_c z)‖ ^ 2 := by
      dsimp [F]
      rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (div_nonneg hR.le hb.le)]
    rw [h_toReal, hg_val, hF_norm, smul_eq_mul]
    have hR_ne : (z.2 : ℝ) ≠ 0 := ne_of_gt hR
    have hb_ne : (z.1 : E3) (2 : Fin 3) ≠ 0 := ne_of_gt hb
    field_simp
    ring
  have hu0_sm : StronglyMeasurable u0 := Lp.stronglyMeasurable (u : Carrier muX)
  have hu0_comp : StronglyMeasurable (fun z : Sphere3 × Ray => u0 (P_c z)) :=
    hu0_sm.comp_measurable h_mp.measurable
  have hw_meas :
      Measurable (fun z : Sphere3 × Ray => Real.sqrt ((z.2 : ℝ) / (z.1 : E3) (2 : Fin 3))) :=
    ((measurable_subtype_coe.comp measurable_snd).div
      (h_meas_sph2.comp measurable_fst)).sqrt
  have hF_sm : StronglyMeasurable F := hw_meas.stronglyMeasurable.smul hu0_comp
  exact (memLp_two_iff_integrable_sq_norm hF_sm.aestronglyMeasurable).mpr h_norm_sq
end Input2AnnularPolarWeighted210
