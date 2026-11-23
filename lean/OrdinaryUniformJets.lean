import OrdinaryTransitionRegion
import ScalarResidualInput

/-! Uniform actual scalar remainder and first/second derivative estimates on
the ordinary transition set. The scalar jet input remains an explicit import. -/
noncomputable section
namespace KWOrdinaryUniformJets
open KWTargetPerturbation KWTargetApproximation KWTargetOrdinaryBound
open KWTargetScalarResidualInput KWOrdinaryTransitionRegion

/-- The constants and thin height precede every boundary point and height.
No field/source estimate is a hypothesis or conclusion of this scalar bridge. -/
theorem uniform_jets (d : Data) (hd : ValidData d) (beta : ℝ) (hb : 0≤beta)
    (hj : ThinScalarJets d beta) :
    ∃eta : ℝ, 0<eta ∧ eta<d.Y ∧ ∃C : ℝ, 0≤C ∧
      ∀q∈ordinaryRegion d, ∀y : ℝ, 0<y → y<eta →
        |ordinaryRemainder d q y|≤C*y^beta ∧
        (∀i : Fin 3, y*|gradientError d (extendPoint q y) i|≤C*y^beta) ∧
        (∀i j : Fin 3, y^2*|hessianError d (extendPoint q y) i j|≤C*y^beta) := by
  obtain ⟨c,hc,_hc1,B,hB,hjets⟩ := hj
  have hr : 0<d.r1 := hd.2.1
  have ht := thin_height_bounds d hd c hc
  refine ⟨thinHeight d c,ht.1,ht.2.1,B/d.r1^beta,
    div_nonneg hB (Real.rpow_nonneg hr.le _),?_⟩
  intro q hq y hy hthin
  have hdist := root_distance_lower d hd q hq
  have hpos := hr.trans_le hdist
  have hsmall : y<c*rootDistance d q :=
    (hthin.trans ht.2.2).trans_le (mul_le_mul_of_nonneg_left hdist hc.le)
  have hh := hjets q y hy hsmall
  have hratio : y/rootDistance d q≤y/d.r1 := div_le_div_of_nonneg_left hy.le hr hdist
  have hpow := Real.rpow_le_rpow (div_pos hy hpos).le hratio hb
  have hmajor : B*(y/rootDistance d q)^beta≤(B/d.r1^beta)*y^beta := by
    calc
      _ ≤ B*(y/d.r1)^beta := mul_le_mul_of_nonneg_left hpow hB
      _ = _ := by rw [Real.div_rpow hy.le hr.le]; ring
  exact ⟨hh.1.trans hmajor,fun i => (hh.2.1 i).trans hmajor,
    fun i j => (hh.2.2 i j).trans hmajor⟩

end KWOrdinaryUniformJets
