import KnotBoundaryBridge

/-! Direct consumption of the explicit linear knot collar estimate.
The supplied inequalities concern the scalar and its actual derivatives;
this file proves their uniform-limit and field-reconstruction consequences.
It does not obtain the estimate from the scalar PDE. -/
noncomputable section
namespace KWTargetKnotRates
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary
open KWStaticKWReconstruction
open Filter Set
open scoped Topology

/-- Constants may depend on the root and compact time interval. One common
constant and radius threshold controls the scalar value and all three
weighted actual-gradient errors, over the whole positive hemisphere. -/
def KnotsEstimate (d : Data) : Prop :=
  ∀ j : Fin 2, ∀ l u : ℝ, l ≤ u →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ eta : ℝ, 0 < eta ∧
      ∀ r : ℝ, 0 < r → r < eta →
        ∀ q ∈ Icc l u ×ˢ hemisphere,
          |U d (knotPoint d j r q)-knotScalar d j (knotPoint d j r q)| ≤ C*r ∧
          ∀ k : Fin 3,
            |(r*q.2 2)*(gradient (U d) k (knotPoint d j r q)-
              gradient (knotScalar d j) k (knotPoint d j r q))| ≤ C*r

private theorem uniform_linear_decay {α : Type*} (f : ℝ → α → ℝ) (S : Set α)
    (C eta : ℝ) (heta : 0 < eta)
    (hbound : ∀ r : ℝ, 0 < r → r < eta → ∀ q ∈ S, |f r q| ≤ C*r) :
    TendstoUniformlyOn f (fun _ => 0) (𝓝[>] 0) S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro epsilon hepsilon
  have ht : Tendsto (fun r : ℝ => C*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuousAt_const.mul continuousAt_id :
      ContinuousAt (fun r : ℝ => C*r) 0).tendsto.mono_left nhdsWithin_le_nhds)
  have hs := ht.eventually (eventually_lt_nhds hepsilon)
  have hr : ∀ᶠ r : ℝ in 𝓝[>] 0, r < eta :=
    (eventually_lt_nhds heta).filter_mono nhdsWithin_le_nhds
  filter_upwards [hs,hr,self_mem_nhdsWithin] with r hs hr hpos q hq
  simpa [Real.dist_eq,abs_sub_comm] using (hbound r hpos hr q hq).trans_lt hs

/-- Both scalar uniform limits, and hence the actual static K1 field limit,
are derived from the explicit inequalities. No angular compactness or lower
bound on the positive height direction is imposed. -/
theorem estimate_implies_K1 (d : Data) (ha : 0 < d.a) (h : KnotsEstimate d) :
    K1 d 0 (staticBackground d) := by
  apply KWTargetKnotBoundary.K1_of_scalar_limits d ha
  · intro j l u hlu
    obtain ⟨C,hC,eta,heta,hbound⟩ := h j l u hlu
    apply uniform_linear_decay _ _ C eta heta
    intro r hpos hr q hq
    exact (hbound r hpos hr q hq).1
  · intro j l u hlu k
    obtain ⟨C,hC,eta,heta,hbound⟩ := h j l u hlu
    apply uniform_linear_decay _ _ C eta heta
    intro r hpos hr q hq
    exact (hbound r hpos hr q hq).2 k

end KWTargetKnotRates
