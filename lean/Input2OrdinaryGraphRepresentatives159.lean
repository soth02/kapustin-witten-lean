import Input2SupportedGraphApproximation151
set_option autoImplicit false
open MeasureTheory Filter Set KWSeamm280 KWSzaHtail258
open scoped Topology ContDiff ENNReal
namespace Input2OrdinaryGraphRepresentatives159
theorem supported_graph_representatives_l2
  (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
  (u : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain)
  (K : Set X3) (hK : IsCompact K)
  (hKpos : K ⊆ {x : X3 | 0 < x 2})
  (hu : ∀ᵐ x ∂muX, x ∉ K →
    ((u : Carrier muX) : X3 → CValue) x = 0)
  (chi : X3 → ℝ) (hchi : ContDiff ℝ ∞ chi)
  (hc : HasCompactSupport chi)
  (hpos : tsupport chi ⊆ {x : X3 | 0 < x 2})
  (hone : ∀ x ∈ K, chi x = 1) :
  ∃ v : ℕ → KWHx612.testSpace,
    (∀ n, tsupport ((v n).val) ⊆ tsupport chi ∧
      MemLp ((v n).val) 2 muX ∧
      MemLp (KWHx608.action603 d (v n).val) 2 muX) ∧
    Tendsto (fun n => eLpNorm (fun x =>
      (v n).val x - ((u : Carrier muX) : X3 → CValue) x) 2 muX)
      atTop (𝓝 (0 : ℝ≥0∞)) ∧
    Tendsto (fun n => eLpNorm (fun x =>
      KWHx608.action603 d (v n).val x -
        ((LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX) :
          X3 → CValue) x) 2 muX)
      atTop (𝓝 (0 : ℝ≥0∞)) := by
  obtain ⟨v, hsupp, h1, h2⟩ :=
    Input2SupportedGraphApproximation151.supported_graph_approximation
      d hs u K hK hKpos hu chi hchi hc hpos hone
  -- a.e. value laws of the two actual Lp classes (accepted 786 and R5)
  have hrep1 : ∀ n, ((KWHx644.testEquiv (v n) : Carrier muX) : X3 → CValue)
      =ᵐ[muX] (v n).val := fun n =>
    Input2SupportedGraphApproximation151.testEquiv_ae (v n)
  have hrep2 : ∀ n,
      ((KWHx644.T_d d hs (KWHx644.testEquiv (v n)) : Carrier muX) : X3 → CValue)
      =ᵐ[muX] KWHx608.action603 d (v n).val := fun n =>
    KWHx644.T_d_rep d hs (v n)
  -- raw eLpNorm errors are the edist of the actual classes (Lp.edist_def)
  have he1 : ∀ n, eLpNorm (fun x =>
      (v n).val x - ((u : Carrier muX) : X3 → CValue) x) 2 muX =
      edist (KWHx644.testEquiv (v n) : Carrier muX) (u : Carrier muX) := by
    intro n
    rw [Lp.edist_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hrep1 n] with x hx
    simp only [Pi.sub_apply, hx]
  have he2 : ∀ n, eLpNorm (fun x =>
      KWHx608.action603 d (v n).val x -
        ((LinearPMap.adjoint (KWHx644.T_d d hs) u : Carrier muX) :
          X3 → CValue) x) 2 muX =
      edist (KWHx644.T_d d hs (KWHx644.testEquiv (v n)))
        (LinearPMap.adjoint (KWHx644.T_d d hs) u) := by
    intro n
    rw [Lp.edist_def]
    refine eLpNorm_congr_ae ?_
    filter_upwards [hrep2 n] with x hx
    simp only [Pi.sub_apply, hx]
  refine ⟨v, fun n => ⟨hsupp n, ?_, ?_⟩, ?_, ?_⟩
  · exact (Lp.memLp (KWHx644.testEquiv (v n) : Carrier muX)).ae_eq (hrep1 n)
  · exact (Lp.memLp (KWHx644.T_d d hs (KWHx644.testEquiv (v n)))).ae_eq (hrep2 n)
  · simp_rw [he1]
    exact tendsto_iff_edist_tendsto_0.mp h1
  · simp_rw [he2]
    exact tendsto_iff_edist_tendsto_0.mp h2
end Input2OrdinaryGraphRepresentatives159
