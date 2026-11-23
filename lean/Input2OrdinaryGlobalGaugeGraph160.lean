import Input2OrdinaryCompactGaugeGraph159
import Input2InteriorOutputLocality058
set_option autoImplicit false
open MeasureTheory Filter Set KWSeamm280 KWSzaHtail258
open scoped Topology ContDiff BigOperators ENNReal
namespace Input2OrdinaryGlobalGaugeGraph160
theorem global_gauge_graph_approximation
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
  let w : X3 → CValue := fun x =>
    Ri x (((u : Carrier muX) : X3 → CValue) x)
  let F : X3 → CValue := fun x =>
    Ri x (((LinearPMap.adjoint (KWHx644.T_d d hs.1) u :
      Carrier muX) : X3 → CValue) x) - WN x (w x)
  (∀ x ∈ S, 0 < B x) →
    MemLp w 2 muX ∧ MemLp F 2 muX ∧
      (∀ᵐ x ∂muX, x ∉ S → w x = 0 ∧ F x = 0) ∧
      ∃ v : ℕ → KWHx612.testSpace,
        (∀ n, tsupport ((v n).val) ⊆ S ∧
          ContDiff ℝ 1 (fun x => Ri x ((v n).val x)) ∧
          tsupport (fun x => Ri x ((v n).val x)) ⊆ S ∧
          MemLp (fun x => Ri x ((v n).val x)) 2 muX ∧
          MemLp (HN (fun x => Ri x ((v n).val x))) 2 muX) ∧
        Tendsto (fun n => eLpNorm (fun x =>
          Ri x ((v n).val x) - w x) 2 muX)
          atTop (𝓝 (0 : ℝ≥0∞)) ∧
        Tendsto (fun n => eLpNorm (fun x =>
          HN (fun p => Ri p ((v n).val p)) x - F x) 2 muX)
          atTop (𝓝 (0 : ℝ≥0∞)) := by
  intro B c s R Ri G M X WN HN S w F hB
  -- the closed plateau support and the restricted-measure identification on muX
  have hSm : MeasurableSet S := (show IsCompact S from hc).isClosed.measurableSet
  have hmuS : (volume : Measure X3).restrict S = muX.restrict S := by
    rw [muX, Measure.restrict_restrict hSm, inter_eq_left.mpr hpos]
  have hKS : K ⊆ S := fun x hx =>
    subset_tsupport chi (show chi x ≠ 0 by rw [hone x hx]; exact one_ne_zero)
  -- accepted 802: the compact-measure approximation (restated with an explicit type)
  obtain ⟨hwS, hFS, v, hv, h1, h2⟩ : MemLp w 2 ((volume : Measure X3).restrict S) ∧
      MemLp F 2 ((volume : Measure X3).restrict S) ∧
      ∃ v : ℕ → KWHx612.testSpace,
        (∀ n, tsupport ((v n).val) ⊆ S ∧
          ContDiff ℝ 1 (fun x => Ri x ((v n).val x)) ∧
          tsupport (fun x => Ri x ((v n).val x)) ⊆ S ∧
          MemLp (fun x => Ri x ((v n).val x)) 2 ((volume : Measure X3).restrict S) ∧
          MemLp (HN (fun x => Ri x ((v n).val x))) 2 ((volume : Measure X3).restrict S)) ∧
        Tendsto (fun n => eLpNorm (fun x =>
          Ri x ((v n).val x) - w x) 2 ((volume : Measure X3).restrict S))
          atTop (𝓝 (0 : ℝ≥0∞)) ∧
        Tendsto (fun n => eLpNorm (fun x =>
          HN (fun p => Ri p ((v n).val p)) x - F x) 2 ((volume : Measure X3).restrict S))
          atTop (𝓝 (0 : ℝ≥0∞)) :=
    Input2OrdinaryCompactGaugeGraph159.compact_gauge_graph_approximation d hs u K hK hKpos hu
      chi hchi hc hpos hone hB
  -- zero preservation of every fibre map, at every point (no positivity of B used)
  have hRi0 : ∀ x, Ri x 0 = 0 := fun x => Input2OrdinaryActionConjugation143.Rc_zero _ _
  have hR0 : ∀ x, R x 0 = 0 := fun x => Input2OrdinaryActionConjugation143.Rc_zero _ _
  have hG0 : ∀ j, G j 0 = 0 := by
    intro j
    have h := Input2OrdinaryActionConjugation143.principal_add j 0 0
    rw [add_zero] at h
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hM0 : M 0 = 0 := by
    have h := Input2OrdinaryFullRemainder143.M_herm 0 (M 0)
    rw [inner_zero_left] at h
    exact inner_self_eq_zero.mp h
  have hP0 : ∀ x : Fin 3 → ℝ, KWPairConsumer330.potential d x 0 = 0 := by
    intro x
    have h := Input2PotentialFiniteApplication449.original_application d x 0
      (KWPairConsumer330.potential d x 0)
    rw [inner_zero_left] at h
    exact inner_self_eq_zero.mp h
  have hX0 : ∀ x j, X x j 0 = 0 := by
    intro x j
    have hconst : (fun p : Fin 3 → ℝ => R p 0) = fun _ => (0 : CValue) := funext hR0
    show Ri x (fderiv ℝ (fun p : Fin 3 → ℝ => R p 0) x (Pi.single j 1)) = 0
    rw [hconst, fderiv_const_apply, ContinuousLinearMap.zero_apply]
    exact hRi0 x
  have hWN0 : ∀ x, WN x 0 = 0 := by
    intro x
    show (∑ j : Fin 3, G j (X x j 0)) + Ri x (KWPairConsumer330.potential d x (R x 0)) -
      (x 2)⁻¹ • M 0 = 0
    simp only [hX0, hG0, Finset.sum_const_zero, zero_add, hR0, hP0, hRi0, hM0, smul_zero,
      sub_zero]
  -- the actual graph coordinates vanish muX-a.e. off S (accepted 481 output locality)
  have hAu0 := Input2InteriorOutputLocality058.adjoint_output_zero_off_compact d hs.1 u K hK
    hKpos hu
  have hw0 : ∀ᵐ x ∂muX, x ∉ S → w x = 0 := hu.mono fun x hx hxS => by
    show Ri x (((u : Carrier muX) : X3 → CValue) x) = 0
    rw [hx (fun hxK => hxS (hKS hxK))]
    exact hRi0 x
  have hF0 : ∀ᵐ x ∂muX, x ∉ S → F x = 0 := (hu.and hAu0).mono fun x hx hxS => by
    have hxK : x ∉ K := fun hxK => hxS (hKS hxK)
    show Ri x (((LinearPMap.adjoint (KWHx644.T_d d hs.1) u : Carrier muX) : X3 → CValue) x) -
      WN x (Ri x (((u : Carrier muX) : X3 → CValue) x)) = 0
    rw [hx.1 hxK, hx.2 hxK, hRi0, hWN0, sub_zero]
  -- every model value and model output vanishes everywhere off S
  have hg0 : ∀ n x, x ∉ S → Ri x ((v n).val x) = 0 := by
    intro n x hx
    have hxt : x ∉ tsupport (fun p => Ri p ((v n).val p)) := fun h => hx ((hv n).2.2.1 h)
    have h := image_eq_zero_of_nmem_tsupport hxt
    exact h
  have hHN0 : ∀ n x, x ∉ S → HN (fun p => Ri p ((v n).val p)) x = 0 := by
    intro n x hx
    have hxt : x ∉ tsupport (fun p => Ri p ((v n).val p)) := fun h => hx ((hv n).2.2.1 h)
    show (∑ j : Fin 3, G j (fderiv ℝ (fun p => Ri p ((v n).val p)) x (Pi.single j 1))) +
      (x 2)⁻¹ • M (Ri x ((v n).val x)) = 0
    rw [fderiv_of_not_mem_tsupport (𝕜 := ℝ) hxt, hg0 n x hx, hM0, smul_zero, add_zero]
    simp only [ContinuousLinearMap.zero_apply, hG0, Finset.sum_const_zero]
  -- zero extension: a.e. vanishing off S identifies muX with its restriction to S
  have hind : ∀ f : X3 → CValue, (∀ᵐ x ∂muX, x ∉ S → f x = 0) → f =ᵐ[muX] S.indicator f := by
    intro f hf
    filter_upwards [hf] with x hx
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]
    · rw [Set.indicator_of_not_mem hxS, hx hxS]
  have hnorm : ∀ f : X3 → CValue, (∀ᵐ x ∂muX, x ∉ S → f x = 0) →
      eLpNorm f 2 muX = eLpNorm f 2 ((volume : Measure X3).restrict S) := by
    intro f hf
    rw [eLpNorm_congr_ae (hind f hf), eLpNorm_indicator_eq_eLpNorm_restrict hSm, hmuS]
  have hmem : ∀ f : X3 → CValue, (∀ᵐ x ∂muX, x ∉ S → f x = 0) →
      MemLp f 2 ((volume : Measure X3).restrict S) → MemLp f 2 muX := by
    intro f hf hfm
    rw [memLp_congr_ae (hind f hf), memLp_indicator_iff_restrict hSm, ← hmuS]
    exact hfm
  refine ⟨hmem w hw0 hwS, hmem F hF0 hFS,
    (hw0.and hF0).mono fun x hx hxS => ⟨hx.1 hxS, hx.2 hxS⟩, v,
    fun n => ⟨(hv n).1, (hv n).2.1, (hv n).2.2.1,
      hmem _ (ae_of_all _ (hg0 n)) (hv n).2.2.2.1,
      hmem _ (ae_of_all _ (hHN0 n)) (hv n).2.2.2.2⟩, ?_, ?_⟩
  · -- the global value error norm is the supplied compact error norm
    have he : ∀ n, eLpNorm (fun x => Ri x ((v n).val x) - w x) 2
        ((volume : Measure X3).restrict S) =
        eLpNorm (fun x => Ri x ((v n).val x) - w x) 2 muX := fun n =>
      (hnorm _ (hw0.mono fun x hx hxS => by
        show Ri x ((v n).val x) - w x = 0
        rw [hg0 n x hxS, hx hxS, sub_zero])).symm
    exact h1.congr he
  · -- the global output error norm is the supplied compact error norm
    have he : ∀ n, eLpNorm (fun x => HN (fun p => Ri p ((v n).val p)) x - F x) 2
        ((volume : Measure X3).restrict S) =
        eLpNorm (fun x => HN (fun p => Ri p ((v n).val p)) x - F x) 2 muX := fun n =>
      (hnorm _ (hF0.mono fun x hx hxS => by
        show HN (fun p => Ri p ((v n).val p)) x - F x = 0
        rw [hHN0 n x hxS, hx hxS, sub_zero])).symm
    exact h2.congr he
end Input2OrdinaryGlobalGaugeGraph160
