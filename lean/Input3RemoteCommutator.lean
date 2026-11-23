import Input3RemoteFloorReduction
open Set Filter KWTargetPerturbation KWA3HolderSpace KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419 KWL0321 KWCut443
open KWFmu370 MWLitLprimePhysicalLinearMap772
open scoped ContDiff Topology
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

noncomputable def firstOrderTerm (η : Point→ℝ) (U : Point→St) (p : Point) : St :=
  Jop (∑ i : Fin 4, fderiv ℝ η p (Pi.single i 1) • Mop i (U p))

theorem leibniz {η : Point→ℝ} {U : Point→St} {p : Point}
    (hη : DifferentiableAt ℝ η p) (hU : DifferentiableAt ℝ U p) :
    lphysSlab (fun z => η z • U z) p=η p • lphysSlab U p+firstOrderTerm η U p := by
  change Jop _ = _+Jop _
  rw [lphysSlab,←Jop.map_smul,←Jop.map_add]
  congr 1
  simp only [fderiv_smul hη hU,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply,map_add,map_smul,Finset.sum_add_distrib,smul_add,Finset.smul_sum]
  rw [smul_comm (p 3)⁻¹ (η p)]
  abel

theorem term_cont {η : Point→ℝ} (hη : ContDiff ℝ ∞ η) {U : Point→St} (hU : ContinuousOn U Slab) :
    ContinuousOn (firstOrderTerm η U) Slab := by
  apply (continuous_lin Jop).comp_continuousOn
  apply continuousOn_finset_sum
  intro i _
  exact ((hη.continuous_fderiv (by simp)).continuousOn.clm_apply continuousOn_const).smul
    ((continuous_lin (Mop i)).comp_continuousOn hU)

theorem term_abs {η : Point→ℝ} (hη : ContDiff ℝ ∞ η) (hs : HasCompactSupport η) :
    ∃ B : ℝ, 0≤B ∧ ∀ (U : Point→St) (p : Point), ‖firstOrderTerm η U p‖≤B*‖U p‖ := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hη (by simp)
  let J := Jop.toContinuousLinearMap
  let M := fun i => (Mop i).toContinuousLinearMap
  let B := ‖J‖*(∑ i : Fin 4, (L:ℝ)*‖M i‖)
  refine ⟨B,by dsimp [B];positivity,?_⟩
  intro U p
  have hx (i : Fin 4) : ‖fderiv ℝ η p (Pi.single i 1)‖ ≤ (L:ℝ) := by
    have H := (fderiv ℝ η p).le_opNorm (Pi.single i 1)
    rw [Pi.norm_single,norm_one,mul_one] at H
    exact H.trans (norm_fderiv_le_of_lipschitz ℝ hL)
  apply (J.le_opNorm _).trans
  dsimp only [B]
  rw [mul_assoc,Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [norm_smul,mul_assoc]
  exact mul_le_mul (hx i) ((M i).le_opNorm (U p)) (norm_nonneg _) L.coe_nonneg

/-- A compactly supported multiplier gives a genuine slab field equal to the
energy lift near the entire inner patch. Its physical forcing consists only of
the order-zero commutator, supported outside a fixed smaller slab tube. -/
theorem localized {k : ℕ} {lam : ℝ} {Ω U : Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint}
    (hQ : IsCompact Qstar) (hp : HeightPatch U) (hproj : ∀ p∈U, KWTargetApproximation.boundaryPoint p∈Qstar)
    (c : KWA3OrdinaryStep.OrdinaryCutoff Ω U (1/3)) (hc : KWHremLocal363.CutoffP3 Qstar c.chi)
    (hb : Ω⊆Q0box k) {u : MState k} (hu : u∈XlamS1 k lam) (hV : Input3RemoteFlag.Vanishes k U (PhysLm0 k u)) :
    ∃ (η : Point→ℝ) (d B : ℝ), ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ 0<d ∧ 0≤B ∧
      (∀ p∈Slab∩tsupport η, p∈Q0box k ∧ p 3<2) ∧
      (∀ p∈Metric.thickening d U, η p=1 ∧ firstOrderTerm η (lift k u) p=0) ∧
      ContinuousOn (firstOrderTerm η (lift k u)) Slab ∧
      (∀ p, ‖firstOrderTerm η (lift k u) p‖≤B*‖lift k u p‖) ∧
      EqOn (lphysSlab (fun p => η p • lift k u p)) (firstOrderTerm η (lift k u)) Slab := by
  obtain ⟨D,hD,_,hbox,_,he⟩ := Input3RemoteFlag.physical_germ c hc hb hu hV
  have hcl : closure U⊆KWUry188.Kin Qstar := by
    apply closure_minimal _ (KWUry188.isCompact_Kin Qstar hQ).isClosed
    intro p hp'
    rw [KWUry188Review.seam_Kin];exact ⟨hproj p hp',(hp p hp').1.le,(hp p hp').2⟩
  have hK := (KWUry188.isCompact_Kin Qstar hQ).of_isClosed_subset isClosed_closure hcl
  let W := Metric.thickening D U ∩ {p : Point | p 3<2}
  have ho : IsOpen W := Metric.isOpen_thickening.inter (isOpen_lt (continuous_apply 3) continuous_const)
  have hW : closure U⊆W := by
    intro p h
    have hkin := hcl h
    rw [KWUry188Review.seam_Kin] at hkin
    exact ⟨Metric.closure_subset_thickening hD U h,lt_of_le_of_lt hkin.2.2 (by norm_num)⟩
  obtain ⟨η,hη⟩ := KWUry188.statementU _ W hK ho hW
  obtain ⟨O,hO,hU,hOne⟩ := hη.U2_one_near
  obtain ⟨d,hd,hsmall⟩ := hK.exists_cthickening_subset_open hO hU
  obtain ⟨B,hB,hb'⟩ := term_abs hη.U1_smooth hη.U4_compact
  refine ⟨η,d,B,hη.U1_smooth,hη.U4_compact,hd,hB,?_,?_,term_cont hη.U1_smooth hu.1.continuousOn,hb' _,?_⟩
  · rintro p ⟨hS,hsp⟩
    have h := hη.U3_tsupport hsp
    exact ⟨hbox ⟨hS,h.1⟩,h.2⟩
  · intro p h
    obtain ⟨q,hq,hdq⟩ := Metric.mem_thickening_iff.mp h
    have hi := hsmall (Metric.thickening_subset_cthickening d (closure U) (Metric.mem_thickening_iff.mpr ⟨q,subset_closure hq,hdq⟩))
    have e := Filter.eventuallyEq_of_mem (hO.mem_nhds hi) hOne
    refine ⟨hOne hi,?_⟩
    simp only [firstOrderTerm,e.fderiv_eq,show (1 : Point→ℝ)=(fun _ => 1) from rfl,fderiv_const,
      Pi.zero_apply,ContinuousLinearMap.zero_apply,zero_smul,Finset.sum_const_zero,map_zero]
  · intro p hS
    rw [leibniz (hη.U1_smooth.differentiable (by simp) p) (hu.1.differentiableAt (Slab_open.mem_nhds hS))]
    by_cases h : p∈tsupport η
    · rw [he ⟨hS,(hη.U3_tsupport h).1⟩,Pi.zero_apply,smul_zero,zero_add]
    · have e : η p=0 := by_contra fun hn => h (subset_closure (show p∈Function.support η from hn))
      rw [e,zero_smul,zero_add]

end Input3RemoteFloor
