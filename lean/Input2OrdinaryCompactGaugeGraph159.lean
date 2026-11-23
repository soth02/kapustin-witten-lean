import Input2OrdinaryGraphRepresentatives159
import Input2OrdinaryCompactGaugeLp158
import Input2OrdinaryInverseGaugeTest155
set_option autoImplicit false
open MeasureTheory Filter Set KWSeamm280 KWSzaHtail258
open scoped Topology ContDiff BigOperators ENNReal
namespace Input2OrdinaryCompactGaugeGraph159
theorem compact_gauge_graph_approximation
  (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
  (u : (LinearPMap.adjoint (KWHx644.T_d d hs.1)).domain)
  (K : Set X3) (hK : IsCompact K)
  (hKpos : K ⊆ {x : X3 | 0 < x 2})
  (hu : ∀ᵐ x ∂muX, x ∉ K →
    ((u : Carrier muX) : X3 → CValue) x = 0)
  (chi : X3 → ℝ) (hchi : ContDiff ℝ ∞ chi)
  (hc : HasCompactSupport chi)
  (hpos : tsupport chi ⊆ {x : X3 | 0 < x 2})
  (hone : ∀ x ∈ K, chi x = 1) :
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
  let muS : Measure X3 := volume.restrict S
  let w : X3 → CValue := fun x =>
    Ri x (((u : Carrier muX) : X3 → CValue) x)
  let F : X3 → CValue := fun x =>
    Ri x (((LinearPMap.adjoint (KWHx644.T_d d hs.1) u :
      Carrier muX) : X3 → CValue) x) - WN x (w x)
  (∀ x ∈ S, 0 < B x) →
    MemLp w 2 muS ∧ MemLp F 2 muS ∧
      ∃ v : ℕ → KWHx612.testSpace,
        (∀ n, tsupport ((v n).val) ⊆ S ∧
          ContDiff ℝ 1 (fun x => Ri x ((v n).val x)) ∧
          tsupport (fun x => Ri x ((v n).val x)) ⊆ S ∧
          MemLp (fun x => Ri x ((v n).val x)) 2 muS ∧
          MemLp (HN (fun x => Ri x ((v n).val x))) 2 muS) ∧
        Tendsto (fun n => eLpNorm (fun x =>
          Ri x ((v n).val x) - w x) 2 muS)
          atTop (𝓝 (0 : ℝ≥0∞)) ∧
        Tendsto (fun n => eLpNorm (fun x =>
          HN (fun p => Ri p ((v n).val p)) x - F x) 2 muS)
          atTop (𝓝 (0 : ℝ≥0∞)) := by
  intro B c s R Ri G M X WN HN S muS w F hB
  -- the compact plateau support, its positivity and the restricted-measure identification
  have hScpt : IsCompact S := hc
  have hSm : MeasurableSet S := hScpt.isClosed.measurableSet
  have hSpos : ∀ x ∈ S, 0 < B x ∧ 0 < x 2 := fun x hx => ⟨hB x hx, hpos hx⟩
  have hmuS : muS = muX.restrict S := by
    show (volume : Measure X3).restrict S = muX.restrict S
    rw [muX, Measure.restrict_restrict hSm, inter_eq_left.mpr hpos]
  have hle : muS ≤ muX := hmuS ▸ Measure.restrict_le_self
  have hae : ∀ᵐ x ∂muS, x ∈ S := ae_restrict_mem hSm
  -- accepted 792: one original sequence for both graph coordinates
  obtain ⟨v, hv, h1, h2⟩ :=
    Input2OrdinaryGraphRepresentatives159.supported_graph_representatives_l2
      d hs.1 u K hK hKpos hu chi hchi hc hpos hone
  -- accepted 798: the compact inverse-gauge multiplier theorem on S
  obtain ⟨L, -, hmem, hest⟩ : ∃ L : ℝ, 0 ≤ L ∧
      (∀ f g : X3 → CValue, MemLp f 2 muS → MemLp g 2 muS →
        MemLp (fun x => Ri x (f x)) 2 muS ∧
        MemLp (fun x => Ri x (g x) - WN x (Ri x (f x))) 2 muS ∧
        eLpNorm (fun x => Ri x (f x)) 2 muS = eLpNorm f 2 muS) ∧
      (∀ f g f' g' : X3 → CValue,
        MemLp f 2 muS → MemLp g 2 muS → MemLp f' 2 muS → MemLp g' 2 muS →
        eLpNorm (fun x => Ri x (f x) - Ri x (f' x)) 2 muS =
          eLpNorm (fun x => f x - f' x) 2 muS ∧
        eLpNorm (fun x =>
          (Ri x (g x) - WN x (Ri x (f x))) -
          (Ri x (g' x) - WN x (Ri x (f' x)))) 2 muS ≤
          eLpNorm (fun x => g x - g' x) 2 muS +
            ENNReal.ofReal L * eLpNorm (fun x => f x - f' x) 2 muS) :=
    Input2OrdinaryCompactGaugeLp158.compact_gauge_l2 d hs S hScpt hSpos
  -- accepted 790: each gauged original test is C1, confined, with the literal HN identity
  have h790 : ∀ n, ContDiff ℝ 1 (fun x => Ri x ((v n).val x)) ∧
      tsupport (fun x => Ri x ((v n).val x)) ⊆ tsupport (v n).val ∧
      (∀ x : X3, 0 < B x → 0 < x 2 →
        HN (fun p => Ri p ((v n).val p)) x =
          Ri x (KWHx608.action603 d (v n).val x) - WN x (Ri x ((v n).val x))) :=
    fun n => Input2OrdinaryInverseGaugeTest155.inverse_gauge_test d (v n)
      (fun x hx => hB x ((hv n).1 hx))
  -- the two actual graph coordinates of u, restricted to S
  have hU : MemLp ((u : Carrier muX) : X3 → CValue) 2 muS :=
    hmuS ▸ (Lp.memLp (u : Carrier muX)).restrict S
  have hAU : MemLp ((LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX) :
      X3 → CValue) 2 muS :=
    hmuS ▸ (Lp.memLp (LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX)).restrict S
  have hV : ∀ n, MemLp ((v n).val) 2 muS := fun n => hmuS ▸ (hv n).2.1.restrict S
  have hAV : ∀ n, MemLp (KWHx608.action603 d (v n).val) 2 muS := fun n =>
    hmuS ▸ (hv n).2.2.restrict S
  -- HN of each gauged test agrees muS-a.e. with the corrected multiplier output
  have hHN : ∀ n, (fun x => Ri x (KWHx608.action603 d (v n).val x) -
        WN x (Ri x ((v n).val x))) =ᵐ[muS] HN (fun p => Ri p ((v n).val p)) := fun n =>
    hae.mono fun x hx => ((h790 n).2.2 x (hB x hx) (hpos hx)).symm
  have hwF := hmem _ _ hU hAU
  refine ⟨hwF.1, hwF.2.1, v, fun n => ⟨(hv n).1, (h790 n).1, (h790 n).2.1.trans (hv n).1,
    (hmem _ _ (hV n) (hAV n)).1, ((hmem _ _ (hV n) (hAV n)).2.1).ae_eq (hHN n)⟩, ?_, ?_⟩
  · -- value limit: isometry of Ri, then domination by the global muX error
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1
      (fun n => zero_le _) (fun n => ?_)
    have := (hest _ _ _ _ (hV n) (hAV n) hU hAU).1
    calc eLpNorm (fun x => Ri x ((v n).val x) - w x) 2 muS
        = eLpNorm (fun x => (v n).val x - ((u : Carrier muX) : X3 → CValue) x) 2 muS := this
      _ ≤ _ := eLpNorm_mono_measure _ hle
  · -- combined-output limit: the two-coordinate estimate with one constant L
    have hlim : Tendsto (fun n =>
        eLpNorm (fun x => KWHx608.action603 d (v n).val x -
          ((LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX) : X3 → CValue) x) 2 muX +
        ENNReal.ofReal L * eLpNorm (fun x =>
          (v n).val x - ((u : Carrier muX) : X3 → CValue) x) 2 muX) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n => ENNReal.ofReal L * eLpNorm (fun x =>
          (v n).val x - ((u : Carrier muX) : X3 → CValue) x) 2 muX) atTop
          (𝓝 (ENNReal.ofReal L * 0)) :=
        ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.ofReal_ne_top)
      have := h2.add h3
      rwa [mul_zero, add_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => zero_le _) (fun n => ?_)
    have hcg : (fun x => HN (fun p => Ri p ((v n).val p)) x - F x) =ᵐ[muS]
        (fun x => (Ri x (KWHx608.action603 d (v n).val x) - WN x (Ri x ((v n).val x))) -
          (Ri x (((LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX) : X3 → CValue) x) -
            WN x (Ri x (((u : Carrier muX) : X3 → CValue) x)))) :=
      (hHN n).mono fun x hx => by
        show HN (fun p => Ri p ((v n).val p)) x - F x = _
        rw [← hx]
    rw [eLpNorm_congr_ae hcg]
    refine ((hest _ _ _ _ (hV n) (hAV n) hU hAU).2).trans ?_
    exact add_le_add (eLpNorm_mono_measure _ hle)
      (mul_le_mul_left' (eLpNorm_mono_measure _ hle) _)
end Input2OrdinaryCompactGaugeGraph159
