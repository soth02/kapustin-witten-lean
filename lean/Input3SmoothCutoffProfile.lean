import Input3AllPeriodNearDatum
open Set KWTargetPerturbation KWTargetApproximation KWA3StaticCommutator KWA3HolderSpace KWA3OrdinaryStep
open KWMW268 KWMW272
open scoped ContDiff Classical
set_option autoImplicit false
noncomputable section
namespace Input3WeightedDilation

theorem compact_holder {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Point→E}
    (hs : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) {Ω : Set Point} (hΩ : HeightPatch Ω) :
    WeightedHolderOn Ω 0 (1/3) F := by
  obtain ⟨B,hB⟩ := hs.continuous.bounded_above_of_compact_support hc
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  have hB0 := (norm_nonneg _).trans (hB 0)
  refine ⟨B+4*(L:ℝ),by positivity,?_,?_⟩
  · intro p _;simp only [normalizedField,neg_zero,Real.rpow_zero,one_smul]
    exact (hB p).trans (le_add_of_nonneg_right (by positivity))
  · intro p hp q _ hd
    simp only [normalizedField,neg_zero,Real.rpow_zero,one_smul]
    have hS : p∈Slab := ⟨(hΩ p hp).1,by linarith [(hΩ p hp).2]⟩
    have h := Input3NearSource.distance_scale hS hd
    have H := hL.dist_le_mul p q
    rw [dist_eq_norm] at H
    apply H.trans
    have hpow := Real.rpow_nonneg (div_nonneg (dist_nonneg : 0≤dist p q) hS.1.le) (1/3:ℝ)
    nlinarith only [mul_le_mul_of_nonneg_left h L.coe_nonneg,mul_nonneg hB0 hpow]

theorem grad_read {F : Point→ℝ} (hs : Differentiable ℝ F) (p : Point) (i : Fin 4) :
    cutoffGradient F p i=fderiv ℝ F p (Pi.single i 1) := by
  have hd : HasDerivAt (fun s : ℝ => Function.update p i s) (Pi.single i 1) (p i) := by
    refine hasDerivAt_pi.2 fun j => ?_
    by_cases he : j=i
    · subst j;simp only [Function.update_self,Pi.single_eq_same];exact hasDerivAt_id _
    · simp only [Function.update_of_ne he,Pi.single_eq_of_ne he];exact hasDerivAt_const _ _
  exact ((hs p).hasFDerivAt.comp_hasDerivAt_of_eq (p i) hd (by simp)).deriv

theorem compact_grad {F : Point→ℝ} (hs : ContDiff ℝ ∞ F) (hc : HasCompactSupport F) :
    ContDiff ℝ ∞ (cutoffGradient F) ∧ HasCompactSupport (cutoffGradient F) := by
  have e := grad_read (hs.differentiable (by simp))
  refine ⟨contDiff_pi.mpr (fun i => ?_),hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))⟩
  · change ContDiff ℝ ∞ (fun p => cutoffGradient F p i)
    simp_rw [e];exact (hs.fderiv_right (by simp)).clm_apply contDiff_const
  · intro p hp
    by_contra hn
    apply hp
    funext i;rw [e,fderiv_of_not_mem_tsupport ℝ hn];rfl

theorem compose_P3 {Qstar : Set BoundaryPoint} {χ : Point→ℝ} (hc : KWHremLocal363.CutoffP3 Qstar χ)
    (g : ℝ→ℝ) (hg : ContDiff ℝ ∞ g) (h0 : g 0=0) : KWHremLocal363.CutoffP3 Qstar (g ∘ χ) := by
  have e : tsupport (g ∘ χ) ⊆ tsupport χ := closure_mono (fun p hp hn => hp (by simp only [Function.comp_apply,hn,h0]))
  exact ⟨hg.comp hc.1,hc.2.1.of_isClosed_subset (isClosed_tsupport _) e,e.trans hc.2.2⟩

/-- Replacing the scalar cutoff by any smooth profile fixing zero and one
preserves the actual original cutoff structure and all geometric P3 clauses. -/
noncomputable def reshape {Ω Ω' : Set Point} {Qstar : Set BoundaryPoint} (c : OrdinaryCutoff Ω Ω' (1/3))
    (hΩ : HeightPatch Ω) (hc : KWHremLocal363.CutoffP3 Qstar c.chi)
    (g : ℝ→ℝ) (hg : ContDiff ℝ ∞ g) (h0 : g 0=0) (h1 : g 1=1) : OrdinaryCutoff Ω Ω' (1/3) := by
  let F := g ∘ c.chi
  have H := compose_P3 hc g hg h0
  let hs := H.1
  let hcp := H.2.1
  have hd := (compact_grad hs hcp).1
  have hcd := (compact_grad hs hcp).2
  refine { chi := F, smooth := hs.contDiffOn, equals_one := fun p hp => ?_,
           supported := fun p hp h => ?_, gradient_supported := fun p hp h => ?_,
           holder := compact_holder hs hcp hΩ, gradient_holder := compact_holder hd hcd hΩ }
  · exact (congrArg g (c.equals_one p hp)).trans h1
  · exact (congrArg g (c.supported p hp h)).trans h0
  · funext i
    have e := congrFun (c.gradient_supported p hp h) i
    rw [grad_read (hc.1.differentiable (by simp))] at e
    rw [grad_read (hs.differentiable (by simp)),fderiv_comp p ((hg.differentiable (by simp)) _) ((hc.1.differentiable (by simp)) _)]
    simp only [ContinuousLinearMap.comp_apply,e,Pi.zero_apply,map_zero]

end Input3WeightedDilation
