import A3StaticGraph
import A2CompletedQuadratic

noncomputable section
namespace KWA3CoreCoerciveUniqueness
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3EnergyCarrier KWA3OutputL2 KWA3StaticCore KWA3StaticGraph KWA2CoreSobolev
open Set Filter
open scoped Topology

/-- Only the lower bound on actual compact interior static fields. -/
def CoreLowerBound (d : Data) (hs : ScalarSmooth d) (nu C : ℝ) : Prop :=
  ∀ u : Correction, ∀ hu : Core u,
    ‖coreElement nu u hu‖ ≤ C * ‖staticCoreOutput d hs nu u hu‖

theorem closed_graph_lower_bound (d : Data) (hs : ScalarSmooth d) (nu C : ℝ)
    (hc : CoreLowerBound d hs nu C) (X : EnergyCarrier nu) (f : OutputL2)
    (hg : (X,f) ∈ closedGraph d hs nu) : ‖X‖ ≤ C * ‖f‖ := by
  obtain ⟨u,hu,ht⟩ := graph_sequence d hs nu X f hg
  apply le_of_tendsto_of_tendsto
    (continuous_fst.norm.continuousAt.tendsto.comp ht)
    ((continuous_const.mul continuous_snd.norm).continuousAt.tendsto.comp ht)
  exact Filter.Eventually.of_forall (fun n => hc (u n) (hu n))

/-- Two actual static-graph solutions with the same forcing agree by norm
absorption. Neither an inverse nor an annihilator assumption is used. -/
theorem graph_uniqueness (d : Data) (hs : ScalarSmooth d) (nu C K r : ℝ)
    (hc : CoreLowerBound d hs nu C) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (D : EnergyCarrier nu →L[ℝ] OutputL2)
    (Q : EnergyCarrier nu →L[ℝ] EnergyCarrier nu →L[ℝ] OutputL2)
    (hQ : ∀ X Y, ‖Q X X-Q Y Y‖ ≤ K*(‖X‖+‖Y‖)*‖X-Y‖)
    (hsmall : C*(‖D‖+2*K*r) < 1)
    (f : OutputL2) (X Y : EnergyCarrier nu) (hX : ‖X‖ ≤ r) (hY : ‖Y‖ ≤ r)
    (hgX : (X,(-f-Q X X)-D X) ∈ closedGraph d hs nu)
    (hgY : (Y,(-f-Q Y Y)-D Y) ∈ closedGraph d hs nu) : X=Y := by
  have hg := (closedGraph d hs nu).sub_mem hgX hgY
  have hco := closed_graph_lower_bound d hs nu C hc (X-Y)
    (((-f-Q X X)-D X)-((-f-Q Y Y)-D Y)) hg
  have he : (((-f-Q X X)-D X)-((-f-Q Y Y)-D Y)) =
      -(Q X X-Q Y Y)-D (X-Y) := by rw [map_sub]; abel
  rw [he] at hco
  have hnorm : ‖-(Q X X-Q Y Y)-D (X-Y)‖ ≤
      (‖D‖+2*K*r)*‖X-Y‖ := by
    calc
      _ ≤ ‖Q X X-Q Y Y‖+‖D (X-Y)‖ := by
        simpa only [norm_neg] using norm_sub_le (-(Q X X-Q Y Y)) (D (X-Y))
      _ ≤ K*(‖X‖+‖Y‖)*‖X-Y‖+‖D‖*‖X-Y‖ :=
        add_le_add (hQ X Y) (D.le_opNorm (X-Y))
      _ ≤ (‖D‖+2*K*r)*‖X-Y‖ := by
        have hh : K*(‖X‖+‖Y‖) ≤ 2*K*r := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_right hh (norm_nonneg (X-Y))]
  have hfinal := hco.trans (mul_le_mul_of_nonneg_left hnorm hC)
  have hz : ‖X-Y‖=0 := by nlinarith [norm_nonneg (X-Y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

end KWA3CoreCoerciveUniqueness
