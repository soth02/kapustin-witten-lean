import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Controls513
set_option autoImplicit false
noncomputable section
namespace KWExtract516
open Filter Set KWCoordinateLaplacian KWMinimumTarget KWLimit513
open scoped Topology ContDiff

theorem jet_finiteDimensional (j : ℕ) :
    FiniteDimensional ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin j => Point) ℝ) := by
  induction j with
  | zero => exact (continuousMultilinearCurryFin0 ℝ Point ℝ).toLinearEquiv.symm.finiteDimensional
  | succ j ih =>
    letI := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) => Point) ℝ).toLinearEquiv.symm.finiteDimensional

theorem compact_subsequence {X E : Type*} [MetricSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [ProperSpace E] (f : ℕ → X → E)
    (C : ℝ) (hb : ∀ n x, ‖f n x‖ ≤ C)
    (he : ∀ eps : ℝ, 0 < eps → ∃ delta : ℝ, 0 < delta ∧
      ∀ n p q, dist p q < delta → dist (f n p) (f n q) < eps) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧ ∃ g : X → E,
      Continuous g ∧ TendstoUniformly (fun k => f (phi k)) g atTop := by
  have hc : Equicontinuous f := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro eps heps
    obtain ⟨delta, hd, hdelta⟩ := he eps heps
    exact ⟨delta, hd, fun y hy n => hdelta n x y (by simpa only [dist_comm] using hy)⟩
  let F : ℕ → BoundedContinuousFunction X E := fun n => BoundedContinuousFunction.mkOfCompact
    ⟨f n, hc.continuous n⟩
  have hA : Equicontinuous ((↑) : Set.range F → X → E) := by
    intro x
    rw [Metric.equicontinuousAt_iff]
    intro eps heps
    obtain ⟨delta, hd, hdelta⟩ := he eps heps
    refine ⟨delta, hd, ?_⟩
    intro y hy a
    obtain ⟨n, hn⟩ := a.property
    simpa only [← hn] using hdelta n x y (by simpa only [dist_comm] using hy)
  have hcompact := BoundedContinuousFunction.arzela_ascoli
    (Metric.closedBall (0 : E) C) (isCompact_closedBall _ _) (Set.range F)
    (by
      intro a x ha
      obtain ⟨n, rfl⟩ := ha
      simpa only [Metric.mem_closedBall, dist_zero_right] using hb n x) hA
  obtain ⟨g, hg, phi, hphi, hlim⟩ := hcompact.tendsto_subseq
    (fun n => subset_closure (Set.mem_range_self n))
  exact ⟨phi, hphi, g, g.continuous,
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim⟩

theorem compact_jet_subsequence (v : ℕ → Point → ℝ) (hb : LocalC2Bounds v)
    (K : Set Point) (hK : IsCompact K) (hKH : K ⊆ scalarHalfSpace)
    (j : ℕ) (hj : j ≤ 2) :
    ∃ phi : ℕ → ℕ, StrictMono phi ∧
      ∃ g : K → ContinuousMultilinearMap ℝ (fun _ : Fin j => Point) ℝ,
        Continuous g ∧ TendstoUniformly
          (fun k (p : K) => iteratedFDeriv ℝ j (v (phi k)) p) g atTop := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI := jet_finiteDimensional j
  obtain ⟨N, hreg, hbound, heq⟩ := hb K hK hKH
  obtain ⟨C, hC⟩ := hbound j hj
  obtain ⟨phi, hphi, g, hg, hlim⟩ := compact_subsequence
    (fun n (p : K) => iteratedFDeriv ℝ j (v (n + N)) p) C
    (fun n p => hC (n + N) (by omega) p p.property)
    (by
      intro eps heps
      obtain ⟨delta, hd, hdelta⟩ := heq j hj eps heps
      exact ⟨delta, hd, fun n p q hpq =>
        hdelta (n + N) (by omega) p p.property q q.property hpq⟩)
  exact ⟨fun k => phi k + N, fun a b hab => Nat.add_lt_add_right (hphi hab) N,
    g, hg, hlim⟩

theorem value_witness : LocalC2Bounds (fun (_ : ℕ) (_ : Point) => (1 : ℝ)) ∧
    C2Limit (fun (_ : ℕ) (_ : Point) => (1 : ℝ)) id (fun _ => 1) :=
  ⟨constant_bounds 1, constant_limit 1⟩
end KWExtract516
