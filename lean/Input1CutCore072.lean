import CoreDifferential717
import Input1Localization043
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717
open scoped ContDiff Topology
noncomputable section
namespace Input1CutCore072

theorem cut_extension_contDiff (G : Space → V)
    (hG : ContDiffOn ℝ ∞ G {x : Space | 0 < x 2})
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (ε : ℝ) (hε : 0 < ε)
    (hθ0 : ∀ s : ℝ, s ≤ ε → θ s = 0) :
    ContDiff ℝ ∞ (fun x : Space => θ (x 2) • G x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have hc : ContDiff ℝ ∞ (fun x : Space => x 2) :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)).contDiff
  by_cases hx : 0 < x 2
  · exact ((hθ.comp hc).contDiffAt).smul
      (hG.contDiffAt ((isOpen_lt continuous_const
        (show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds hx))
  · have he : x 2 < ε := lt_of_le_of_lt (le_of_not_gt hx) hε
    apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
    have hn : ∀ᶠ y : Space in nhds x, y 2 < ε :=
      (isOpen_lt (show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)).continuous
        continuous_const).mem_nhds he
    filter_upwards [hn] with y hy
    simp [hθ0 (y 2) hy.le]

set_option maxHeartbeats 600000 in
theorem cut_core (G : Space → V)
    (hG : ContDiffOn ℝ ∞ G {x : Space | 0 < x 2})
    (θ : ℝ → ℝ) (hθ : ContDiff ℝ ∞ θ) (ε : ℝ) (hε : 0 < ε)
    (hθ0 : ∀ s : ℝ, s ≤ ε → θ s = 0) :
    ∃ eta : Core, (∀ p : Sphere, eta.val p = θ (p.val 2) • G p.val) ∧
      ∀ (p : Sphere) (j : Fin 3), 0 < p.val 2 →
        nablaS eta p j =
          θ (p.val 2) • (fderiv ℝ G p.val (tangentProjection p (sigma j)) +
            diagonalAd (connection p (tangentProjection p (sigma j))) (G p.val)) +
          (deriv θ (p.val 2) * (tangentProjection p (sigma j)) 2) • G p.val := by
  have hF := cut_extension_contDiff G hG θ hθ ε hε hθ0
  let f : Sphere → V := fun p => θ (p.val 2) • G p.val
  have hs : tsupport f ⊆ {p : Sphere | ε ≤ tau p} := by
    apply closure_minimal
    · intro p hp
      by_contra hn
      have hz := hθ0 (p.val 2) (le_of_lt (lt_of_not_ge hn))
      exact hp (by simp [f, hz])
    · exact isClosed_le continuous_const continuous_tau
  let eta : Core := ⟨f, ⟨⟨_, hF, fun _ => rfl⟩,
    HasCompactSupport.of_compactSpace _, fun p hp => lt_of_lt_of_le hε (hs hp)⟩⟩
  refine ⟨eta, fun _ => rfl, ?_⟩
  intro p j hp
  rw [nablaS_with_any_extension eta hF (fun _ => rfl)]
  have hg : DifferentiableAt ℝ G p.val :=
    (hG.contDiffAt ((isOpen_lt continuous_const
      (show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds hp)).differentiableAt
      (by simp)
  have hpj : HasFDerivAt (fun x : Space => x 2)
      (show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)) p.val :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt
  have ht := (hθ.differentiable (by simp) (p.val 2)).hasDerivAt.comp_hasFDerivAt
    p.val hpj
  have hd := ht.smul hg.hasFDerivAt
  have hder := hd.fderiv
  simp only [Function.comp_def] at hder
  rw [hder]
  change θ (p.val 2) • fderiv ℝ G p.val (tangentProjection p (sigma j)) +
    (deriv θ (p.val 2) * (tangentProjection p (sigma j)) 2) • G p.val +
    diagonalAd (connection p (tangentProjection p (sigma j))) (θ (p.val 2) • G p.val) = _
  rw [Input1Localization043.ad_smul, smul_add]
  abel

end Input1CutCore072
