import KerRealRadialSpatialSupport1054
import KerRealReflectedLaplacian1063
import KerRealPoissonTestProducts1050
import KerRealScaledWeightedMass1063
import KerRealNamedPotentialIdentity1063
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices KerRealRadialSolve1027 KerRealRadialLaplacian1025
open KerRealWeakPoisson1019 MeasureTheory Set
open scoped ContDiff
namespace KerRealFiniteWeakRadialTest1067

theorem contDiff_radialP (H : ℝ → ℝ) (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) (R : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (radialP H R) := by
  have hAc : Continuous (radialA H) := (contDiff_radialA H hH).continuous
  rw [contDiff_infty_iff_deriv, deriv_radialP H hH R]
  exact ⟨fun s => (hAc.integral_hasStrictDerivAt R s).hasDerivAt.differentiableAt,
    contDiff_radialA H hH⟩

theorem ode_radialP (H : ℝ → ℝ) (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) (R s : ℝ) :
    4 * s * deriv (deriv (radialP H R)) s + 6 * deriv (radialP H R) s = H s := by
  rw [deriv_radialP H hH R]
  exact ode_radialA H (hH.of_le one_le_infty) s

theorem lap908_radialP_radialQ (H : ℝ → ℝ) (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H)
    (R : ℝ) (z : SpatialPoint) :
    lap908 (fun q : SpatialPoint => radialP H R (radialQ q)) z = H (radialQ z) := by
  have hP2 : ContDiff ℝ 2 (radialP H R) := by
    simpa using contDiff_infty.mp (contDiff_radialP H hH R) 2
  rw [lap908_radial (radialP H R) hP2 z]
  linear_combination ode_radialP H hH R (radialQ z)

theorem lap908_translated_radialP (H : ℝ → ℝ) (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H)
    (R : ℝ) (x y : SpatialPoint) :
    lap908 (fun q : SpatialPoint => radialP H R (radialQ (x - q))) y =
      H (radialQ (x - y)) := by
  rw [KerRealReflectedLaplacian1063.lap908_reflect_translate
    (fun q : SpatialPoint => radialP H R (radialQ q)) x y,
    lap908_radialP_radialQ H hH R (x - y)]

theorem contDiff_radialQ : ContDiff ℝ (∞ : WithTop ℕ∞) radialQ := by
  unfold radialQ
  exact ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2

theorem contDiff_translated_radialP (H : ℝ → ℝ) (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H)
    (R : ℝ) (x : SpatialPoint) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : SpatialPoint => radialP H R (radialQ (x - y))) :=
  (contDiff_radialP H hH R).comp (contDiff_radialQ.comp (contDiff_const.sub contDiff_id))

theorem hasCompactSupport_translated_radialP
    (H : ℝ → ℝ) (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H)
    (R : ℝ) (hR : 0 < R) (hsupp : ∀ t : ℝ, R ≤ t → H t = 0)
    (hmass : (∫ t in (0 : ℝ)..R, Real.sqrt t * H t) = 0)
    (x : SpatialPoint) :
    HasCompactSupport (fun y : SpatialPoint => radialP H R (radialQ (x - y))) :=
  (KerRealRadialSpatialSupport1054.radialP_spatial_compact_support
    H hH R hR hsupp hmass).2.comp_homeomorph (Homeomorph.subLeft x)

theorem tsupport_translated_radialP_subset_closedBall
    (H : ℝ → ℝ) (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H)
    (R : ℝ) (hR : 0 < R) (hsupp : ∀ t : ℝ, R ≤ t → H t = 0)
    (hmass : (∫ t in (0 : ℝ)..R, Real.sqrt t * H t) = 0)
    (x : SpatialPoint) :
    tsupport (fun y : SpatialPoint => radialP H R (radialQ (x - y))) ⊆
      Metric.closedBall x (Real.sqrt R) := by
  have htsupp_eq :
      tsupport (fun y : SpatialPoint => radialP H R (radialQ (x - y))) =
        (fun y : SpatialPoint => x - y) ⁻¹'
          tsupport (fun z : SpatialPoint => radialP H R (radialQ z)) := by
    change closure (Function.support ((fun z : SpatialPoint => radialP H R (radialQ z)) ∘
      ⇑(Homeomorph.subLeft x))) = _
    rw [Function.support_comp_eq_preimage, ← (Homeomorph.subLeft x).preimage_closure]
    rfl
  intro y hy
  rw [htsupp_eq] at hy
  have hz : radialQ (x - y) ≤ R :=
    (KerRealRadialSpatialSupport1054.radialP_spatial_compact_support
      H hH R hR hsupp hmass).1 hy
  rw [Metric.mem_closedBall, dist_pi_le_iff (Real.sqrt_nonneg R)]
  intro j
  have hj := KerRealRadialSpatialSupport1054.coord_mem_Icc_of_radialQ_le hR.le hz j
  rw [Real.dist_eq, abs_sub_comm]
  exact abs_le.mpr ⟨hj.1, hj.2⟩

theorem finite_weak_radial_test
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g r : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega)
    (hweak : ∀ phi : SpatialPoint → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) phi → HasCompactSupport phi →
      tsupport phi ⊆ Omega →
      (∫ y : SpatialPoint, g y * lap908 phi y) = ∫ y : SpatialPoint, r y * phi y)
    (H : ℝ → ℝ) (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H)
    (R : ℝ) (hR : 0 < R) (hsupp : ∀ t : ℝ, R ≤ t → H t = 0)
    (hmass : (∫ t in (0 : ℝ)..R, Real.sqrt t * H t) = 0)
    (x : SpatialPoint) (hball : Metric.closedBall x (Real.sqrt R) ⊆ Omega) :
    let phi : SpatialPoint → ℝ := fun y => radialP H R (radialQ (x-y))
    ContDiff ℝ (∞ : WithTop ℕ∞) phi ∧ HasCompactSupport phi ∧
      tsupport phi ⊆ Omega ∧
      (∀ y : SpatialPoint, lap908 phi y = H (radialQ (x-y))) ∧
      Integrable (fun y : SpatialPoint => g y * H (radialQ (x-y))) ∧
      Integrable (fun y : SpatialPoint => r y * phi y) ∧
      ((∫ y : SpatialPoint, g y * H (radialQ (x-y))) =
        ∫ y : SpatialPoint, r y * phi y) := by
  dsimp only
  set phi : SpatialPoint → ℝ := fun y => radialP H R (radialQ (x - y))
  have hphi_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) phi :=
    contDiff_translated_radialP H hH R x
  have hphi_comp : HasCompactSupport phi :=
    hasCompactSupport_translated_radialP H hH R hR hsupp hmass x
  have hphi_Omega : tsupport phi ⊆ Omega :=
    (tsupport_translated_radialP_subset_closedBall H hH R hR hsupp hmass x).trans hball
  have hlap : ∀ y : SpatialPoint, lap908 phi y = H (radialQ (x - y)) :=
    lap908_translated_radialP H hH R x
  have hprod := KerRealPoissonTestProducts1050.r1_test_products1045
    Omega hOmega g r hg hr phi hphi_smooth hphi_comp hphi_Omega
  have hmul_eq :
      (fun y : SpatialPoint => g y * H (radialQ (x - y))) =
        (fun y : SpatialPoint => g y * lap908 phi y) := by
    funext y
    rw [hlap y]
  have hint_gH : Integrable (fun y : SpatialPoint => g y * H (radialQ (x - y))) := by
    rw [hmul_eq]
    exact hprod.2.2.2.1
  have hint_rphi : Integrable (fun y : SpatialPoint => r y * phi y) :=
    hprod.2.2.2.2.1
  have hint_eq :
      (∫ y : SpatialPoint, g y * H (radialQ (x - y))) =
        ∫ y : SpatialPoint, r y * phi y := by
    rw [show (∫ y : SpatialPoint, g y * H (radialQ (x - y))) =
        ∫ y : SpatialPoint, g y * lap908 phi y from congrArg (∫ y : SpatialPoint, · y) hmul_eq]
    exact hweak phi hphi_smooth hphi_comp hphi_Omega
  exact ⟨hphi_smooth, hphi_comp, hphi_Omega, hlap, hint_gH, hint_rphi, hint_eq⟩

end KerRealFiniteWeakRadialTest1067
