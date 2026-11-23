import Input2OrdinaryGlobalGaugeGraph160
import CommDomain371
set_option autoImplicit false
open MeasureTheory Filter Set KWSeamm280 KWSzaHtail258
open scoped Topology ContDiff BigOperators ENNReal
namespace Input2OrdinaryPlateauStrip167
theorem plateau_strip_approximation
  (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
  (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
  (K0 : Set X3) (hK0 : IsCompact K0)
  (hu : ∀ᵐ x ∂muX, x ∉ K0 →
    ((u : Carrier muX) : X3 → CValue) x = 0)
  (lo hi : ℝ) (hlo : 0 < lo) (hlh : lo < hi)
  (rho : X3 → ℝ) (hrho : ContDiff ℝ ∞ rho)
  (hrhob : ∃ C : ℝ, ∀ x : X3, |rho x| ≤ C ∧
    ∀ j : Fin 3, |fderiv ℝ rho x (Pi.single j 1)| ≤ C)
  (hrhopos : tsupport rho ⊆ {x : X3 | 0 < x 2})
  (hplateau : ∀ x : X3, lo ≤ x 2 → x 2 ≤ hi →
    rho x = 1 ∧
      ∀ j : Fin 3, fderiv ℝ rho x (Pi.single j 1) = 0)
  (chi : X3 → ℝ) (hchi : ContDiff ℝ ∞ chi)
  (hc : HasCompactSupport chi)
  (hpos : tsupport chi ⊆ {x : X3 | 0 < x 2})
  (hone : ∀ x ∈ K0 ∩ tsupport rho, chi x = 1) :
  let B : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.boundaryModulus d ![0, x 0, x 1]
  let c : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.Pr d ![0, x 0, x 1, 0] / B x
  let s : (Fin 3 → ℝ) → ℝ := fun x =>
    KWTargetApproximation.Pi d ![0, x 0, x 1, 0] / B x
  let R : (Fin 3 → ℝ) → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (s x)
  let Ri : (Fin 3 → ℝ) → CValue → CValue := fun x =>
    Input2OrdinaryPhaseAlgebra139.Rc (c x) (-(s x))
  let G : Fin 3 → CValue → CValue := KWPairPrincipal314.principal
  let M : CValue → CValue := fun z =>
    Input2OrdinaryPhaseAlgebra139.Cm 0
      (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z
  let X : (Fin 3 → ℝ) → Fin 3 → CValue → CValue := fun x j z =>
    Ri x (fderiv ℝ (fun p : Fin 3 → ℝ => R p z) x (Pi.single j 1))
  let WN : (Fin 3 → ℝ) → CValue → CValue := fun x z =>
    (∑ j : Fin 3, G j (X x j z)) +
      Ri x (KWPairConsumer330.potential d x (R x z)) -
      (x 2)⁻¹ • M z
  let HN : (X3 → CValue) → X3 → CValue := fun w x =>
    (∑ j : Fin 3, G j (fderiv ℝ w x (Pi.single j 1))) +
      (x 2)⁻¹ • M (w x)
  let S : Set X3 := tsupport chi
  let Q : Set X3 := {x : X3 | lo ≤ x 2 ∧ x 2 ≤ hi}
  let w : X3 → CValue := fun x =>
    Ri x (((u : Carrier muX) : X3 → CValue) x)
  let F : X3 → CValue := fun x =>
    Ri x (((LinearPMap.adjoint (KWHx644.T_d d hs.1) u :
      Carrier muX) : X3 → CValue) x) - WN x (w x)
  (∀ x ∈ S, 0 < B x) →
    MemLp w 2 (muX.restrict Q) ∧
      MemLp F 2 (muX.restrict Q) ∧
      (∀ᵐ x ∂(muX.restrict Q), x ∉ S → w x = 0 ∧ F x = 0) ∧
      ∃ v : ℕ → KWHx612.testSpace,
        (∀ n, tsupport ((v n).val) ⊆ S ∧
          ContDiff ℝ 1 (fun x => Ri x ((v n).val x)) ∧
          tsupport (fun x => Ri x ((v n).val x)) ⊆ S ∧
          MemLp (fun x => Ri x ((v n).val x)) 2 muX ∧
          MemLp (HN (fun x => Ri x ((v n).val x))) 2 muX) ∧
        Tendsto (fun n => eLpNorm (fun x =>
          Ri x ((v n).val x) - w x) 2 (muX.restrict Q))
          atTop (𝓝 (0 : ℝ≥0∞)) ∧
        Tendsto (fun n => eLpNorm (fun x =>
          HN (fun p => Ri p ((v n).val p)) x - F x) 2 (muX.restrict Q))
          atTop (𝓝 (0 : ℝ≥0∞)) := by
  intro B c s R Ri G M X WN HN S Q w F hB
  -- accepted COMM371: xi = rho * u in the SAME genuine adjoint domain
  obtain ⟨xi, hxi1, hxi2⟩ := KWCommDomain371.comm_domain d hs.1 rho hrho hrhob u
  -- K1 = K0 ∩ tsupport rho: compact, positive height, and xi vanishes a.e. off K1
  have hK1 : IsCompact (K0 ∩ tsupport rho) := hK0.inter_right (isClosed_tsupport rho)
  have hK1pos : K0 ∩ tsupport rho ⊆ {x : X3 | 0 < x 2} :=
    fun x hx => hrhopos hx.2
  have hxiK : ∀ᵐ x ∂muX, x ∉ K0 ∩ tsupport rho →
      ((xi : Carrier muX) : X3 → CValue) x = 0 := by
    filter_upwards [hu, hxi1] with x hx hx1 hxK
    rw [hx1]
    by_cases h0 : x ∈ K0
    · have hr : x ∉ tsupport rho := fun hr => hxK ⟨h0, hr⟩
      have hz : rho x = 0 := image_eq_zero_of_nmem_tsupport hr
      simp [hz]
    · simp [hx h0]
  -- accepted GLOBAL805 at exactly d, hs, xi, K1, chi
  have hG := Input2OrdinaryGlobalGaugeGraph160.global_gauge_graph_approximation
    d hs xi (K0 ∩ tsupport rho) hK1 hK1pos hxiK chi hchi hc hpos hone
  obtain ⟨hwG, hFG, hvanG, v, hv, h1, h2⟩ := hG hB
  -- the strip Q is measurable
  have hQm : MeasurableSet Q :=
    (measurableSet_le measurable_const (measurable_pi_apply 2)).inter
      (measurableSet_le (measurable_pi_apply 2) measurable_const)
  -- plateau identities on Q, from COMM and the full first jet of rho
  have hQ : ∀ᵐ x ∂(muX.restrict Q),
      ((xi : Carrier muX) : X3 → CValue) x = ((u : Carrier muX) : X3 → CValue) x ∧
      ((LinearPMap.adjoint (KWHx644.T_d d hs.1) xi : Carrier muX) : X3 → CValue) x =
        ((LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX) : X3 → CValue) x := by
    filter_upwards [ae_restrict_mem hQm, ae_restrict_of_ae hxi1,
      ae_restrict_of_ae hxi2] with x hxQ hx1 hx2
    obtain ⟨hr1, hr2⟩ := hplateau x hxQ.1 hxQ.2
    refine ⟨?_, ?_⟩
    · rw [hx1]; simp [hr1]
    · rw [hx2]; simp [hr1, hr2]
  -- the physical pair agrees a.e. on Q with the GLOBAL805 pair for xi
  have hwe : w =ᵐ[muX.restrict Q] (fun x =>
      Ri x (((xi : Carrier muX) : X3 → CValue) x)) := by
    filter_upwards [hQ] with x hx
    show Ri x (((u : Carrier muX) : X3 → CValue) x) =
      Ri x (((xi : Carrier muX) : X3 → CValue) x)
    rw [hx.1]
  have hFe : F =ᵐ[muX.restrict Q] (fun x =>
      Ri x (((LinearPMap.adjoint (KWHx644.T_d d hs.1) xi :
        Carrier muX) : X3 → CValue) x) -
        WN x (Ri x (((xi : Carrier muX) : X3 → CValue) x))) := by
    filter_upwards [hQ] with x hx
    show Ri x (((LinearPMap.adjoint (KWHx644.T_d d hs.1) u :
        Carrier muX) : X3 → CValue) x) -
        WN x (Ri x (((u : Carrier muX) : X3 → CValue) x)) =
      Ri x (((LinearPMap.adjoint (KWHx644.T_d d hs.1) xi :
        Carrier muX) : X3 → CValue) x) -
        WN x (Ri x (((xi : Carrier muX) : X3 → CValue) x))
    rw [hx.1, hx.2]
  refine ⟨(hwG.restrict Q).ae_eq hwe.symm, (hFG.restrict Q).ae_eq hFe.symm, ?_,
    v, hv, ?_, ?_⟩
  · filter_upwards [hwe, hFe, ae_restrict_of_ae hvanG] with x hx1 hx2 hx3 hxS
    obtain ⟨h3, h4⟩ := hx3 hxS
    exact ⟨hx1.trans h3, hx2.trans h4⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun n => zero_le _) (fun n => ?_)
    have hcongr : (fun x => Ri x ((v n).val x) - w x) =ᵐ[muX.restrict Q]
        (fun x => Ri x ((v n).val x) -
          Ri x (((xi : Carrier muX) : X3 → CValue) x)) := by
      filter_upwards [hwe] with x hx
      rw [hx]
    rw [eLpNorm_congr_ae hcongr]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
      (fun n => zero_le _) (fun n => ?_)
    have hcongr : (fun x => HN (fun p => Ri p ((v n).val p)) x - F x)
        =ᵐ[muX.restrict Q]
        (fun x => HN (fun p => Ri p ((v n).val p)) x -
          (Ri x (((LinearPMap.adjoint (KWHx644.T_d d hs.1) xi :
            Carrier muX) : X3 → CValue) x) -
            WN x (Ri x (((xi : Carrier muX) : X3 → CValue) x)))) := by
      filter_upwards [hFe] with x hx
      rw [hx]
    rw [eLpNorm_congr_ae hcongr]
    exact eLpNorm_mono_measure _ Measure.restrict_le_self
end Input2OrdinaryPlateauStrip167
