import A3HeightCoefficientBounds
import A3HeightSourceRescale

noncomputable section
namespace KWA3LocalizedCoefficient
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetScalarImport KWA3ConstantPrincipalRows KWA3HeightCoefficientBounds
open KWA3HeightForcingLp KWA3HeightSourceRescale KWA3EuclideanCoordinates
open Set Metric

/-- An explicit compact enlargement of a bounded boundary window. -/
def enlargedBoundaryWindow (R H : ℝ) : Set BoundaryPoint :=
  closedBall 0 (R+H/4)

theorem enlargedBoundaryWindow_compact (R H : ℝ) :
    IsCompact (enlargedBoundaryWindow R H) := isCompact_closedBall _ _

theorem boundaryPoint_norm_le (p : Point) : ‖boundaryPoint p‖ ≤ ‖p‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  fin_cases i <;> exact norm_le_pi_norm p _

theorem boundaryPoint_add_smul (p z : Point) (h : ℝ) :
    boundaryPoint (p+h • z) = boundaryPoint p+h • boundaryPoint z := by
  ext i
  fin_cases i <;> rfl

/-- All actual evaluation points from all normalized balls lie in one compact
boundary window and one height cap selected before centers and amplitudes. -/
theorem compact_window_localization (K : Set BoundaryPoint) (hK : IsCompact K)
    (H : ℝ) (hH : 0 ≤ H) :
    ∃ R : ℝ, 0 ≤ R ∧ K ⊆ closedBall 0 R ∧ ∀ p ∈ halfSpace,
      boundaryPoint p ∈ K → p 3 ≤ H → ∀ z ∈ normalizedBall,
        boundaryPoint (p+(p 3) • z) ∈ enlargedBoundaryWindow R H ∧
        (p+(p 3) • z) 3 ≤ (5/4 : ℝ)*H ∧
        0 < (p+(p 3) • z) 3 ∧ p 3 ≤ 2*(p+(p 3) • z) 3 := by
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (continuousOn_id : ContinuousOn (fun q : BoundaryPoint => q) K)
  let R := max B 0
  have hR : 0 ≤ R := le_max_right _ _
  have hKR : K ⊆ closedBall 0 R := by
    intro q hq
    simpa only [mem_closedBall,dist_zero_right] using (hB q hq).trans (le_max_left _ _)
  refine ⟨R,hR,hKR,?_⟩
  intro p hp hpK hpH z hz
  have hh : 0 < p 3 := hp
  have hzn : ‖z‖ < (1/4 : ℝ) := by
    simpa only [mem_ball,dist_zero_right] using euclideanBall_subset_ball 0 (1/4) hz
  have hzB : ‖boundaryPoint z‖ ≤ (1/4 : ℝ) := (boundaryPoint_norm_le z).trans hzn.le
  have hpn : ‖boundaryPoint p‖ ≤ R := by
    simpa only [mem_closedBall,dist_zero_right] using hKR hpK
  have hwindow : boundaryPoint (p+(p 3) • z) ∈ enlargedBoundaryWindow R H := by
    rw [enlargedBoundaryWindow,mem_closedBall,dist_zero_right,boundaryPoint_add_smul]
    calc
      _ ≤ ‖boundaryPoint p‖+‖p 3 • boundaryPoint z‖ := norm_add_le _ _
      _ = ‖boundaryPoint p‖+p 3*‖boundaryPoint z‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos hh]
      _ ≤ R+H/4 := by nlinarith [norm_nonneg (boundaryPoint z)]
  have hz3 : |z 3| < (1/4 : ℝ) :=
    (show |z 3| ≤ ‖z‖ from norm_le_pi_norm z 3).trans_lt hzn
  obtain ⟨hq,hlo⟩ := rescaled_height_bounds p z hp hz
  refine ⟨hwindow,?_,hq,?_⟩
  · change p 3+p 3*z 3 ≤ (5/4 : ℝ)*H
    nlinarith [mul_le_mul_of_nonneg_left (abs_lt.mp hz3).2.le hh.le]
  · nlinarith

/-- The actual coefficient estimate now assumes only a compact window for
the CENTER. Membership of every evaluation point is proved, not assumed. -/
theorem localized_rescaled_coefficient (d : Data) (hd : ValidData d) (hI : I0 d)
    (K : Set BoundaryPoint) (hK : IsCompact K) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ∀ p ∈ halfSpace, boundaryPoint p ∈ K → p 3 ≤ H →
        ∀ z ∈ normalizedBall,
          ‖p 3 • physicalCoefficient (approximation d s) (p+(p 3) • z)‖ ≤ C := by
  obtain ⟨R,hR,hKR,hpoints⟩ := compact_window_localization K hK H hH
  obtain ⟨C,hC,rho,hrho,hb⟩ := compact_rescaled_coefficient d hd hI
    (enlargedBoundaryWindow R H) (enlargedBoundaryWindow_compact R H) ((5/4 : ℝ)*H)
  refine ⟨C,hC,rho,hrho,?_⟩
  intro s hs p hp hpK hpH z hz
  obtain ⟨hwindow,hcap,hq,hscale⟩ := hpoints p hp hpK hpH z hz
  exact hb s hs _ hq hwindow hcap (p 3) hp.le hscale

end KWA3LocalizedCoefficient
