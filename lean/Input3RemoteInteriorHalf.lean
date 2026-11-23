import Input3RemoteInteriorRegularity
import Input3NearCutoff
open Set KWTargetPerturbation KWA3HolderSpace KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419 KWL0321 KWCut443
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFlag

/-- A smooth field on the physical neighborhood has the literal directed
height-scale Hölder bound on each compact subset for every fixed exponent. -/
theorem compact_weighted {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K W : Set Point} (hK : IsCompact K) (ho : IsOpen W) (hKW : K⊆W) (hWS : W⊆Slab)
    {u : Point → E} (hu : ContDiffOn ℝ ∞ u W) (μ : ℝ) : WeightedHolderOn K μ (1/3) u := by
  classical
  have van (χ : Point → ℝ) {p : Point} (h : p∉tsupport χ) : χ p=0 := by
    by_contra hn
    exact h (subset_closure (show p∈Function.support χ from hn))
  obtain ⟨χ,hχ⟩ := KWUry188.statementU K W hK ho hKW
  let v := normalizedField μ u
  have hv (p : Point) (hp : p∈W) : ContDiffAt ℝ ∞ v p := by
    apply ContDiffAt.smul _ ((hu p hp).contDiffAt (ho.mem_nhds hp))
    exact (Real.contDiffAt_rpow_const_of_ne (p:=-μ) (hWS hp).1.ne').comp p (contDiff_apply ℝ ℝ (3:Fin 4)).contDiffAt
  let w := fun p => χ p • v p
  have hw : ContDiff ℝ ∞ w := by
    apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p∈tsupport χ
    · exact hχ.U1_smooth.contDiffAt.smul (hv p (hχ.U3_tsupport hp))
    · apply (contDiffAt_const (c:=(0:E))).congr_of_eventuallyEq
      filter_upwards [isClosed_tsupport χ |>.isOpen_compl.mem_nhds hp] with q hq
      change χ q • v q=0
      rw [van χ hq,zero_smul]
  have hs : HasCompactSupport w := hχ.U4_compact.of_isClosed_subset (isClosed_tsupport _) (by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    apply hx
    change χ x • v x=0
    rw [van χ hn,zero_smul])
  obtain ⟨B,hB⟩ := hw.continuous.bounded_above_of_compact_support hs
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hw (by simp)
  obtain ⟨_,_,hsub,h1⟩ := hχ.U2_one_near
  have hk (p : Point) (hp : p∈K) : w p=v p := by
    change χ p • v p=v p
    rw [show χ p=1 from h1 (hsub hp),one_smul]
  have hB0 := (norm_nonneg _).trans (hB 0)
  refine ⟨B+4*(L:ℝ),by positivity,?_,?_⟩
  · intro p hp
    change ‖v p‖≤_
    rw [←hk p hp];exact (hB p).trans (le_add_of_nonneg_right (by positivity))
  · intro p hp q hq hd
    change ‖v p-v q‖≤_
    rw [←hk p hp,←hk q hq]
    have H := hL.dist_le_mul p q
    rw [dist_eq_norm] at H
    have hS := hWS (hKW hp)
    have hd' := Input3NearSource.distance_scale hS hd
    have hpow := Real.rpow_nonneg (div_nonneg (dist_nonneg : 0≤dist p q) hS.1.le) (1/3:ℝ)
    exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left hd' L.coe_nonneg,mul_nonneg hB0 hpow])

theorem interior_gain (hIR : ImpCutRegStatements773.InteriorRegularity4)
    {k : ℕ} {lam : ℝ} {Ω U K : Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint}
    (c : KWA3OrdinaryStep.OrdinaryCutoff Ω U (1/3)) (hc : KWHremLocal363.CutoffP3 Qstar c.chi)
    (hb : Ω⊆Q0box k) (hi : U⊆Ω) (hK : IsCompact K) (hKU : K⊆U)
    {u : MState k} (hu : u∈XlamS1 k lam) (hV : Vanishes k U (PhysLm0 k u)) (μ : ℝ) :
    WeightedHolderOn K μ (1/3) (T268 k u) := by
  obtain ⟨d,hd,ho,_,_,he⟩ := physical_germ c hc hb hu hV
  let W := Slab ∩ Metric.thickening d U
  have hKW : K⊆W := fun p hp => ⟨(hb (hi (hKU hp))).2,Metric.self_subset_thickening hd U (hKU hp)⟩
  obtain ⟨C,hC,hv,hD⟩ := compact_weighted hK ho hKW inter_subset_left (smooth_local hIR hu ho inter_subset_left he) μ
  have read (p : Point) (hp : p∈K) : normalizedField μ (T268 k u) p=normalizedField μ (lift k u) p :=
    congrArg ((p 3)^(-μ) • ·) (KWC388.lift_eq_T268 k u (hb (hi (hKU hp)))).symm
  exact ⟨C,hC,fun p hp => read p hp ▸ hv p hp,fun p hp q hq hd' => by rw [read p hp,read q hq];exact hD p hp q hq hd'⟩

theorem interior_halfAt (hIR : ImpCutRegStatements773.InteriorRegularity4)
    {k N : ℕ} {lam : ℝ} (hlam : lam≤ -(1/2:ℝ)) {Ω : ℕ → Set Point}
    {Qstar : Set KWTargetApproximation.BoundaryPoint} (hnest : ∀ n, Ω (n+1) ⊆ Ω n)
    (c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3))
    (hc : ∀ n, KWHremLocal363.CutoffP3 Qstar (c n).chi) (hb : ∀ n<N, Ω n⊆Q0box k)
    (hK : ∀ n<N, IsCompact (Ω (n+1))) :
    ∃ H : MSource k →ₗ[ℝ] MState k, MWClause1 k H lam ∧ (∀ s, H s∈XlamS1 k lam) ∧
      (∀ x : Input3Period.X k, H (Input3Period.IF k (Input3Period.L k x))=Input3Period.IX k x) ∧
      (∀ s∈energyRange k lam, PhysLm0 k (H s)=s) ∧
      ∀ χ, KWFinal233.HalfAt lam Ω N (KWHalfB303.Brem k (PhysLm0 k) H χ
        (KWSplit310.remCut (fun j x => flatten ((c j).chi x)))) := by
  apply halfAt_of_germ hlam hnest c hc hb
  intro n hn μ _ _ z hz hV
  exact interior_gain hIR (c n) (hc n) (hb n hn) (hnest n) (hK n hn) Subset.rfl hz hV μ

end Input3RemoteFlag
