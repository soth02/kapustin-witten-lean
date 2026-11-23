import A3RotationSmooth
import ActualRemainderJets
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace KWA3ScalarCompactJets
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryBound KWTargetScalarResidualInput KWActualRemainderJets
open Set Metric

theorem root_distance_continuous (d : Data) : Continuous (rootDistance d) := by
  unfold rootDistance planarDistance
  fun_prop

theorem root_distance_positive (d : Data) (q : BoundaryPoint)
    (hq : q ∈ ordinaryBoundary d) : 0 < rootDistance d q := by
  change 0 < boundaryModulus d q at hq
  rw [modulus_product] at hq
  have h0 := Real.sqrt_nonneg ((q 1-center d 0)^2+(q 2)^2)
  have h1 := Real.sqrt_nonneg ((q 1-center d 1)^2+(q 2)^2)
  change 0 < min (planarDistance d 0 q) (planarDistance d 1 q)
  change 0 ≤ planarDistance d 0 q at h0
  change 0 ≤ planarDistance d 1 q at h1
  apply lt_min <;> nlinarith

theorem compact_root_distance_lower (d : Data) (K : Set BoundaryPoint)
    (hK : IsCompact K) (ho : K ⊆ ordinaryBoundary d) :
    ∃ delta : ℝ, 0 < delta ∧ ∀ q ∈ K, delta ≤ rootDistance d q := by
  by_cases he : K.Nonempty
  · obtain ⟨q,hq,hmin⟩ := hK.exists_isMinOn he (root_distance_continuous d).continuousOn
    exact ⟨rootDistance d q,root_distance_positive d q (ho hq),fun r hr => hmin hr⟩
  · exact ⟨1,zero_lt_one,fun q hq => False.elim (he ⟨q,hq⟩)⟩

/-- An arbitrary compact ordinary window has a compact buffer still avoiding
the roots. No fixed project transition window is substituted for this set. -/
theorem compact_ordinary_buffer (d : Data) (K : Set BoundaryPoint)
    (hK : IsCompact K) (ho : K ⊆ ordinaryBoundary d) :
    ∃ r : ℝ, 0 < r ∧ IsCompact (cthickening r K) ∧
      cthickening r K ⊆ ordinaryBoundary d := by
  obtain ⟨r,hr,hro⟩ := hK.exists_cthickening_subset_open
    (KWA3RotationSmooth.ordinary_open d) ho
  obtain ⟨t,ht,htc⟩ := hK.exists_isCompact_cthickening
  refine ⟨min r t,lt_min hr ht,?_,?_⟩
  · exact htc.of_isClosed_subset isClosed_cthickening
      (cthickening_mono (min_le_right r t) K)
  · exact (cthickening_mono (min_le_left r t) K).trans hro

/-- Actual scalar value and canonical first and second jets on an arbitrary
compact ordinary window, supplied directly by the named finite scalar import. -/
theorem compact_scalar_jets (d : Data) (beta : ℝ) (hb : 0 ≤ beta)
    (hj : ThinScalarJets d beta) (K : Set BoundaryPoint)
    (hK : IsCompact K) (ho : K ⊆ ordinaryBoundary d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ eta : ℝ, 0 < eta ∧
      ∀ p : Point, boundaryPoint p ∈ K → 0 < p 3 → p 3 < eta →
        |scalarRemainder d p| ≤ C*(p 3)^beta ∧
        (∀ i : Fin 3, p 3*|gradientError d p i| ≤ C*(p 3)^beta) ∧
        (∀ i j : Fin 3, (p 3)^2*|hessianError d p i j| ≤ C*(p 3)^beta) := by
  obtain ⟨c,hc,_hc1,B,hB,hjets⟩ := hj
  obtain ⟨delta,hd,hlower⟩ := compact_root_distance_lower d K hK ho
  refine ⟨B/delta^beta,div_nonneg hB (Real.rpow_nonneg hd.le _),c*delta,
    mul_pos hc hd,?_⟩
  intro p hp hy hsmall
  have hdist := hlower _ hp
  have hpos := hd.trans_le hdist
  have hthin : p 3 < c*rootDistance d (boundaryPoint p) :=
    hsmall.trans_le (mul_le_mul_of_nonneg_left hdist hc.le)
  have hjp := hjets (boundaryPoint p) (p 3) hy hthin
  have he : extendPoint (boundaryPoint p) (p 3) = p := by
    ext i; fin_cases i <;> rfl
  rw [he] at hjp
  have hmajor : B*(p 3/rootDistance d (boundaryPoint p))^beta ≤
      (B/delta^beta)*(p 3)^beta := by
    calc
      _ ≤ B*(p 3/delta)^beta := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (div_pos hy hpos).le
          (div_le_div_of_nonneg_left hy.le hd hdist) hb) hB
      _ = _ := by rw [Real.div_rpow hy.le hd.le]; ring
  rw [scalar_remainder_eq d p hy (ho hp)]
  exact ⟨hjp.1.trans hmajor,fun i => (hjp.2.1 i).trans hmajor,
    fun i j => (hjp.2.2 i j).trans hmajor⟩

end KWA3ScalarCompactJets
