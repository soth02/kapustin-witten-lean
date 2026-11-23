import Input3RemoteAmbientSection
import Input3CutTrueOperator
open Set KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWOneSided419 KWL0321 KWCut443
open Input3Period MWLitLprimePhysicalLinearMap772
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFlag

/-- In the whole open chart the actual 772 differential expression of an energy
state agrees pointwise with the original 321 raw coordinate operator. -/
theorem pointwise_operator {k : ℕ} {lam : ℝ} {u : MState k} (hu : u∈XlamS1 k lam)
    {q : Point} (hq : q∈Q0box k) :
    unpack (lphysSlab (lift k u) q)=lift k (PhysLm0 k u) q := by
  classical
  have hd : u∈DomT k := hu.2.1
  have he : EqOn (lift k u) (T268 k u) (Q0box k) := fun _ hp => KWC388.lift_eq_T268 k u hp
  rw [Input3AllPeriodSeparation.cartesian_congr he hq,←Input3RawSymbol.physical_eq _ ((hd _ hq).differentiableAt ((KWMW268Seam.Q0box_open k).mem_nhds hq))]
  rw [lift,dif_pos (Q0box_y hq)]
  change _=PhysLm pstdLin k u (proj k q _)
  rw [PhysLm_eq pstdLin k hd]
  change _=(if chart k _∈Q0box k then Pstd (corrOf (T268 k u)) (chart k _) else 0)
  rw [KWMW268N.chart_proj k hq,if_pos hq]

/-- The neighborhood can be taken entirely inside the open chart even as the
included inner patch approaches the floor, since the ordinary cutoff already
vanishes off its outer patch on the positive half-space. -/
theorem chart_buffer {k : ℕ} {Ω U : Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint}
    (c : KWA3OrdinaryStep.OrdinaryCutoff Ω U (1/3)) (hc : KWHremLocal363.CutoffP3 Qstar c.chi)
    (hb : Ω⊆Q0box k) : ∃ d : ℝ, 0<d ∧ ∀ p∈U, ∀ q∈Slab, dist q p<d → q∈Q0box k := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc.2.1 hc.1 (by simp)
  refine ⟨1/((L:ℝ)+1),by positivity,?_⟩
  intro p hp q hq hd
  apply hb
  by_contra hn
  have e := hL.dist_le_mul q p
  rw [c.supported q hq.1 hn,c.equals_one p hp,Real.dist_eq] at e
  norm_num at e
  have hx : dist q p * ((L:ℝ)+1)<1 := (lt_div_iff₀ (by positivity)).mp hd
  nlinarith [dist_nonneg (x:=q) (y:=p)]

/-- On a true open set containing all of the positive-height patch, the lift is
differentiable everywhere and solves the unscaled homogeneous Cartesian PDE.
The radius is uniform along the patch, including arbitrarily small heights. -/
theorem physical_germ {k : ℕ} {lam : ℝ} {Ω U : Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint}
    (c : KWA3OrdinaryStep.OrdinaryCutoff Ω U (1/3)) (hc : KWHremLocal363.CutoffP3 Qstar c.chi)
    (hb : Ω⊆Q0box k) {u : MState k} (hu : u∈XlamS1 k lam) (hV : Vanishes k U (PhysLm0 k u)) :
    ∃ d : ℝ, 0<d ∧
      let W := Slab ∩ Metric.thickening d U
      IsOpen W ∧ W⊆Q0box k ∧ DifferentiableOn ℝ (lift k u) W ∧ EqOn (lphysSlab (lift k u)) 0 W := by
  obtain ⟨a,ha,A⟩ := chart_buffer c hc hb
  obtain ⟨b,hb',B⟩ := hV
  let d := min a b
  refine ⟨d,lt_min ha hb',Slab_open.inter Metric.isOpen_thickening,?_,hu.1.mono inter_subset_left,?_⟩
  · rintro q ⟨hq,hq'⟩
    obtain ⟨p,hp,hd⟩ := Metric.mem_thickening_iff.mp hq'
    exact A p hp q hq (hd.trans_le (min_le_left ..))
  · rintro q ⟨hq,hq'⟩
    obtain ⟨p,hp,hd⟩ := Metric.mem_thickening_iff.mp hq'
    have hQ := A p hp q hq (hd.trans_le (min_le_left ..))
    apply unpack.injective
    rw [pointwise_operator hu hQ,B p hp q hq (hd.trans_le (min_le_right ..)),Pi.zero_apply,map_zero]

end Input3RemoteFlag
