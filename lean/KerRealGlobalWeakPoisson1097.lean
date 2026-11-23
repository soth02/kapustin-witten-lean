import KerRealLocalCandidatePairing1093
import KerRealConditionalD7Assembly1073
set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open KWA3StaticSlices MeasureTheory
open scoped ContDiff
namespace KerRealGlobalWeakPoisson1097
theorem global_weak_poisson_representative
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g r : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega)
    (hweak : ∀ phi : SpatialPoint → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) phi → HasCompactSupport phi →
      tsupport phi ⊆ Omega →
      (∫ y : SpatialPoint, g y * KerRealWeakPoisson1019.lap908 phi y) =
        ∫ y : SpatialPoint, r y * phi y) :
    ∃ gs : SpatialPoint → ℝ,
      (∀ z ∉ Omega, gs z = 0) ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
      (∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → gs z = g z) ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ Omega →
        Integrable (fun z => gs z * phi z) volume ∧
        Integrable (fun z => g z * phi z) volume ∧
        (∫ z : SpatialPoint, gs z * phi z) = ∫ z : SpatialPoint, g z * phi z) ∧
      (∀ k : SpatialPoint → ℝ, (∀ z ∉ Omega, k z = 0) →
        ContDiffOn ℝ (∞ : WithTop ℕ∞) k Omega →
        (∀ᵐ z : SpatialPoint ∂volume, z ∈ Omega → k z = g z) → k = gs) := by
  have hloc : ∀ x0 ∈ Omega, ∃ (U : Set SpatialPoint) (h : SpatialPoint → ℝ),
      x0 ∈ U ∧ IsOpen U ∧ U ⊆ Omega ∧ ContDiffOn ℝ (∞ : WithTop ℕ∞) h U ∧
      (∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ U →
        (∫ z : SpatialPoint, h z * phi z) = ∫ z : SpatialPoint, g z * phi z) := by
    intro x0 hx0
    obtain ⟨_, _, a0, chi, N, ha0, h4a0, _, _, _, _, _, _, _, hpack⟩ :=
      KerRealLocalSmoothCandidate1090.local_smooth_candidate Omega hOmega g r hg hr x0 hx0
    have hG_smooth := (hpack.2.2.2.2.2 a0 ha0 le_rfl).2.2.2.1
    have hpair := KerRealLocalCandidatePairing1093.local_candidate_pairing
      Omega hOmega g r hg hr hweak x0 a0 ha0 h4a0
      (Omega.indicator (fun z => chi z * r z)) hpack.1 hpack.2.1 hpack.2.2.2.1 a0 ha0 le_rfl
    refine ⟨Metric.ball x0 a0, _, Metric.mem_ball_self ha0, Metric.isOpen_ball, ?_,
      hG_smooth.contDiffOn, fun phi hphi hphiC hphiU => (hpair phi hphi hphiC hphiU).2.2⟩
    exact Metric.ball_subset_closedBall.trans
      ((Metric.closedBall_subset_closedBall (by linarith : a0 ≤ 4 * a0)).trans h4a0)
  exact KerRealConditionalD7Assembly1073.conditional_d7 Omega hOmega g hg hloc

theorem weak_poisson_representative1097 (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g r : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega)
    (hweak : ∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
      HasCompactSupport phi → tsupport phi ⊆ Omega →
      (∫ z, g z * KerRealWeakPoisson1019.lap908 phi z) = ∫ z, r z * phi z) :
    ∃ gs : SpatialPoint → ℝ, ContDiffOn ℝ (∞ : WithTop ℕ∞) gs Omega ∧
      ∀ phi : SpatialPoint → ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) phi →
        HasCompactSupport phi → tsupport phi ⊆ Omega →
        (∫ z, gs z * phi z) = ∫ z, g z * phi z := by
  rcases global_weak_poisson_representative Omega hOmega g r hg hr hweak with
    ⟨gs, _, hgs_smooth, _, hgs_pair, _⟩
  exact ⟨gs, hgs_smooth, fun phi hphi hphiC hphiO => (hgs_pair phi hphi hphiC hphiO).2.2⟩
end KerRealGlobalWeakPoisson1097
