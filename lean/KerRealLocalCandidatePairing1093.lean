import KerRealLocalSmoothCandidate1090
import KerRealScaledWeakConvolution1089
import KerRealLocalKernelSampling1088
import KerRealLocalKernelSampling1088Consumer
import KerRealPotentialWordConvergence1086
import KerRealNormalizedTestPairing1087
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices MeasureTheory
open scoped ContDiff
namespace KerRealLocalCandidatePairing1093

/-- For `x ∈ Metric.ball x0 a0` and `epsilon ≤ a0` with `Metric.closedBall x0 (4 * a0) ⊆ Omega`,
the closed ball `Metric.closedBall x epsilon` lies inside `Omega`. -/
theorem inner_ball_closedBall_subset_omega
    (Omega : Set SpatialPoint) (x0 : SpatialPoint) (a0 : ℝ) (ha0 : 0 < a0)
    (h4a0 : Metric.closedBall x0 (4 * a0) ⊆ Omega)
    (epsilon : ℝ) (hea : epsilon ≤ a0)
    (x : SpatialPoint) (hx : x ∈ Metric.ball x0 a0) :
    Metric.closedBall x epsilon ⊆ Omega := by
  intro y hy
  apply h4a0
  rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have hdecomp : y - x0 = (y - x) + (x - x0) := (sub_add_sub_cancel y x x0).symm
  rw [hdecomp]
  have htri : ‖(y - x) + (x - x0)‖ ≤ ‖y - x‖ + ‖x - x0‖ := norm_add_le (y - x) (x - x0)
  linarith

/-- On `Metric.ball x0 a0`, for any `0 < a ≤ a0`, the raw mollifier integrand and integral with
`h a t = (a ^ 3)⁻¹ * profile1045 (t / a ^ 2) / 1` agree with those of the `3 * a0`-truncated
source `gK = (Metric.closedBall x0 (3 * a0)).indicator g`. -/
theorem raw_eq_truncated_mollifier_on_ball
    (g : SpatialPoint → ℝ) (x0 : SpatialPoint) (a0 : ℝ) (ha0 : 0 < a0)
    (a : ℝ) (ha : 0 < a) (haa0 : a ≤ a0)
    (x : SpatialPoint) (hx : x ∈ Metric.ball x0 a0) :
    let b : ℝ → ℝ := KerRealPoissonProfile1050.profile1045
    let K : Set SpatialPoint := Metric.closedBall x0 (3 * a0)
    let gK : SpatialPoint → ℝ := K.indicator g
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / (1 : ℝ)
    (∀ z : SpatialPoint,
      h a (KerRealRadialLaplacian1025.radialQ z) * g (x - z) =
        h a (KerRealRadialLaplacian1025.radialQ z) * gK (x - z)) ∧
    ((∫ z : SpatialPoint, h a (KerRealRadialLaplacian1025.radialQ z) * g (x - z)) =
      ∫ z : SpatialPoint, h a (KerRealRadialLaplacian1025.radialQ z) * gK (x - z)) := by
  intro b K gK h
  have hbuf : ∀ z : SpatialPoint,
      KerRealRadialLaplacian1025.radialQ z ≤ a ^ 2 → x - z ∈ K := by
    intro z hz
    have hnorm_z : ‖z‖ ≤ a :=
      KerRealScaledProfileSmooth1057.norm_le_of_radialQ_le_sq (le_of_lt ha) hz
    have hx_norm : ‖x - x0‖ < a0 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hdecomp : x - z - x0 = (x - x0) - z := sub_right_comm x z x0
    rw [hdecomp]
    have htri : ‖(x - x0) - z‖ ≤ ‖x - x0‖ + ‖z‖ := norm_sub_le (x - x0) z
    linarith
  have hraw := KerRealLocalMollifierSmooth1064.raw_truncated_product K g a ha x hbuf
  have hpt : ∀ z : SpatialPoint,
      h a (KerRealRadialLaplacian1025.radialQ z) * g (x - z) =
        h a (KerRealRadialLaplacian1025.radialQ z) * gK (x - z) := by
    intro z
    dsimp only [h, b, gK]
    rw [div_one]
    exact hraw z
  refine ⟨hpt, ?_⟩
  exact congrArg (fun f : SpatialPoint → ℝ => ∫ z : SpatialPoint, f z) (funext hpt)

/-- First discriminator (Written 1034 Theorem 4.2): on `Metric.ball x0 a0`, for `0 < delta ≤ epsilon ≤ a0`,
the two-scale truncated mollifier difference `U x - U_delta x` equals the cutoff potential
convolution `V_delta x = ∫ z, K_delta z * F (x - z)`. -/
theorem finite_weak_equation_on_ball
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g r : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega)
    (hweak : ∀ phi : SpatialPoint → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) phi → HasCompactSupport phi →
      tsupport phi ⊆ Omega →
      (∫ y : SpatialPoint, g y * KerRealWeakPoisson1019.lap908 phi y) =
        ∫ y : SpatialPoint, r y * phi y)
    (x0 : SpatialPoint) (a0 : ℝ) (ha0 : 0 < a0)
    (h4a0 : Metric.closedBall x0 (4 * a0) ⊆ Omega)
    (F : SpatialPoint → ℝ) (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hFC : HasCompactSupport F)
    (hFr : Set.EqOn F r (Metric.ball x0 (3 * a0)))
    (epsilon delta : ℝ) (he : 0 < epsilon) (hea : epsilon ≤ a0)
    (hd : 0 < delta) (hde : delta ≤ epsilon)
    (x : SpatialPoint) (hx : x ∈ Metric.ball x0 a0) :
    let b : ℝ → ℝ := KerRealPoissonProfile1050.profile1045
    let K : Set SpatialPoint := Metric.closedBall x0 (3 * a0)
    let gK : SpatialPoint → ℝ := K.indicator g
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / (1 : ℝ)
    let U : SpatialPoint → ℝ := fun x =>
      ∫ z : SpatialPoint, h epsilon (KerRealRadialLaplacian1025.radialQ z) * gK (x - z)
    let U_delta : SpatialPoint → ℝ := fun x =>
      ∫ z : SpatialPoint, h delta (KerRealRadialLaplacian1025.radialQ z) * gK (x - z)
    let K_delta : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
        (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
    let V_delta : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, K_delta z * F (x - z)
    U x - U_delta x = V_delta x := by
  intro b K gK h U U_delta K_delta V_delta
  have hguards := KerRealPoissonProfile1050.profile1045_guards
  have hb : ContDiff ℝ (∞ : WithTop ℕ∞) b := hguards.1
  have hbnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t := fun t _ => (hguards.2.1 t).1
  have hbzero : 0 < b 0 := hguards.2.2.1
  have hbsupport : ∀ t : ℝ, 1 ≤ t → b t = 0 := hguards.2.2.2
  have hball : Metric.closedBall x epsilon ⊆ Omega :=
    inner_ball_closedBall_subset_omega Omega x0 a0 ha0 h4a0 epsilon hea x hx
  have hswc := (KerRealScaledWeakConvolution1089.scaled_weak_convolution
    Omega hOmega g r hg hr hweak b hb hbnonneg hbzero hbsupport
    1 epsilon delta one_pos he hd hde x hball).2.2.2
  have hraw_e := (raw_eq_truncated_mollifier_on_ball g x0 a0 ha0 epsilon he hea x hx).2
  have hraw_d := (raw_eq_truncated_mollifier_on_ball g x0 a0 ha0 delta hd (hde.trans hea) x hx).2
  have hker := KerRealLocalKernelSampling1088Consumer.actual_kernels_integrable_and_support
    b hb hbnonneg hbzero hbsupport 1 epsilon delta one_pos he hd hde
  have htrans := (KerRealLocalKernelSampling1088.integrable_and_integral_wordSource_transfer
    he hea hF hFC hker.1 hker.2.1 [] hFr hx).2.2
  dsimp only [U, U_delta, V_delta]
  rw [← hraw_e, ← hraw_d, hswc]
  exact htrans

/-- Written 1034 Lemma 5.1 (Common Collar): `K = Metric.closedBall x0 (3 * a0)` is a common
compact collar in `Omega` for every compactly supported test `phi` with
`tsupport phi ⊆ Metric.ball x0 a0`. -/
theorem common_collar_of_tsupport_subset_ball
    (Omega : Set SpatialPoint) (x0 : SpatialPoint) (a0 : ℝ) (ha0 : 0 < a0)
    (h4a0 : Metric.closedBall x0 (4 * a0) ⊆ Omega)
    (phi : SpatialPoint → ℝ) (hphiW : tsupport phi ⊆ Metric.ball x0 a0) :
    let K : Set SpatialPoint := Metric.closedBall x0 (3 * a0)
    IsCompact K ∧ K ⊆ Omega ∧ tsupport phi ⊆ Omega ∧
      (∀ s ∈ tsupport phi, ∀ w : SpatialPoint, ‖w‖ ≤ 2 * a0 → s + w ∈ K) := by
  intro K
  have hK : IsCompact K := ProperSpace.isCompact_closedBall x0 (3 * a0)
  have hKO : K ⊆ Omega :=
    (Metric.closedBall_subset_closedBall (by linarith : 3 * a0 ≤ 4 * a0)).trans h4a0
  have hphiO : tsupport phi ⊆ Omega :=
    (hphiW.trans (Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by linarith : a0 ≤ 4 * a0)))).trans h4a0
  refine ⟨hK, hKO, hphiO, ?_⟩
  intro s hs w hw
  have hs_ball : s ∈ Metric.ball x0 a0 := hphiW hs
  rw [Metric.mem_ball, dist_eq_norm] at hs_ball
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hdecomp : s + w - x0 = (s - x0) + w := add_sub_right_comm s w x0
  rw [hdecomp]
  have htri : ‖(s - x0) + w‖ ≤ ‖s - x0‖ + ‖w‖ := norm_add_le (s - x0) w
  linarith

/-- Any continuous function multiplied by a smooth compactly supported test `phi` is Bochner
integrable on `volume`. -/
theorem integrable_continuous_mul_test
    (f phi : SpatialPoint → ℝ) (hf : Continuous f)
    (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi) (hphiC : HasCompactSupport phi) :
    Integrable (fun x : SpatialPoint => f x * phi x) volume :=
  KerRealPoissonTestProducts1050.integrable_mul_of_tsupport_subset1050
    Set.univ isOpen_univ f phi (hf.locallyIntegrable.locallyIntegrableOn Set.univ)
    hphi.continuous hphiC (Set.subset_univ _)

/-- Source-side pairing convergence on `nhdsWithin 0 (Set.Ioi 0)`: using the finite weak equation
on `Metric.ball x0 a0` and uniform potential convergence (`1086` at `A = {[]}`), the normalized
mollifier pairing `∫ x, v delta x * phi x` tends to `∫ x, G x * phi x` as `delta → 0+`. -/
theorem source_side_pairing_tendsto
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g r : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega)
    (hweak : ∀ phi : SpatialPoint → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) phi → HasCompactSupport phi →
      tsupport phi ⊆ Omega →
      (∫ y : SpatialPoint, g y * KerRealWeakPoisson1019.lap908 phi y) =
        ∫ y : SpatialPoint, r y * phi y)
    (x0 : SpatialPoint) (a0 : ℝ) (ha0 : 0 < a0)
    (h4a0 : Metric.closedBall x0 (4 * a0) ⊆ Omega)
    (F : SpatialPoint → ℝ) (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hFC : HasCompactSupport F)
    (hFr : Set.EqOn F r (Metric.ball x0 (3 * a0)))
    (epsilon : ℝ) (he : 0 < epsilon) (hea : epsilon ≤ a0)
    (phi : SpatialPoint → ℝ) (hphi : ContDiff ℝ (∞ : WithTop ℕ∞) phi)
    (hphiC : HasCompactSupport phi) (hphiW : tsupport phi ⊆ Metric.ball x0 a0) :
    let b : ℝ → ℝ := KerRealPoissonProfile1050.profile1045
    let m : ℝ := ∫ z : SpatialPoint, b (KerRealRadialLaplacian1025.radialQ z)
    let K : Set SpatialPoint := Metric.closedBall x0 (3 * a0)
    let gK : SpatialPoint → ℝ := K.indicator g
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / (1 : ℝ)
    let J : ℝ := ∫ t in (0 : ℝ)..1, Real.sqrt t * b t
    let L : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * (1 : ℝ) * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    let U : SpatialPoint → ℝ := fun x =>
      ∫ z : SpatialPoint, h epsilon (KerRealRadialLaplacian1025.radialQ z) * gK (x - z)
    let V : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, L z * F (x - z)
    let G : SpatialPoint → ℝ := fun x => (U x - V x) / m
    let rho : ℝ → SpatialPoint → ℝ := fun a z => (a ^ 3)⁻¹ *
      b (KerRealRadialLaplacian1025.radialQ z / a ^ 2)
    let v : ℝ → SpatialPoint → ℝ := fun a x =>
      ∫ z : SpatialPoint, (rho a z / m) * g (x - z)
    Integrable (fun x => G x * phi x) volume ∧
      Filter.Tendsto (fun a : ℝ => ∫ x : SpatialPoint, v a x * phi x)
        (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (nhds (∫ x : SpatialPoint, G x * phi x)) := by
  intro b m K gK h J L U V G rho v
  have hguards := KerRealPoissonProfile1050.profile1045_guards
  have hb : ContDiff ℝ (∞ : WithTop ℕ∞) b := hguards.1
  have hbnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t := fun t _ => (hguards.2.1 t).1
  have hbzero : 0 < b 0 := hguards.2.2.1
  have hbsupport : ∀ t : ℝ, 1 ≤ t → b t = 0 := hguards.2.2.2
  have hm_pos : 0 < m := KerRealLocalSmoothCandidate1090.fixed_profile_integrable_and_pos.2
  have hgK : Integrable gK volume :=
    (KerRealLocalSmoothCandidate1090.truncated_source_integrable Omega g hg x0 a0 ha0 h4a0).2
  have hU_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) U :=
    (KerRealLocalSmoothCandidate1090.mollified_truncated_source_regular gK hgK epsilon he).2
  have hV_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) V :=
    (KerRealLocalSmoothCandidate1090.limiting_potential_source_regular F hF hFC epsilon he).2
  have hG_cand :=
    KerRealLocalSmoothCandidate1090.normalized_candidate_smooth_and_mul_eq
      U V hU_smooth hV_smooth m hm_pos
  have hG_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) G := hG_cand.1
  have hG_int : Integrable (fun x => G x * phi x) volume :=
    integrable_continuous_mul_test G phi hG_smooth.continuous hphi hphiC
  have hUV_int : Integrable (fun x => (U x - V x) * phi x) volume :=
    integrable_continuous_mul_test (fun x => U x - V x) phi
      (hU_smooth.continuous.sub hV_smooth.continuous) hphi hphiC
  have hphi_int : Integrable (fun x => (1 : ℝ) * phi x) volume :=
    integrable_continuous_mul_test (fun _ => 1) phi continuous_const hphi hphiC
  have hphi_abs_int : Integrable (fun x => |phi x|) volume := by
    have h := hphi_int.norm
    have hpt : (fun x : SpatialPoint => ‖(1 : ℝ) * phi x‖) = fun x => |phi x| := by
      funext x
      rw [one_mul, Real.norm_eq_abs]
    rwa [hpt] at h
  have hcollar_all := common_collar_of_tsupport_subset_ball Omega x0 a0 ha0 h4a0 phi hphiW
  have hcollar := hcollar_all.2.2.2
  refine ⟨hG_int, ?_⟩
  rw [Metric.tendsto_nhds]
  intro eps heps
  have hI_nonneg : 0 ≤ ∫ x : SpatialPoint, |phi x| :=
    integral_nonneg (fun x => abs_nonneg (phi x))
  have hminv_pos : 0 < m⁻¹ := inv_pos.mpr hm_pos
  have hdenom_pos : 0 < m⁻¹ * (∫ x : SpatialPoint, |phi x|) + 1 := by
    have hmul_nonneg : 0 ≤ m⁻¹ * (∫ x : SpatialPoint, |phi x|) :=
      mul_nonneg (le_of_lt hminv_pos) hI_nonneg
    linarith
  let tau : ℝ := eps / (m⁻¹ * (∫ x : SpatialPoint, |phi x|) + 1)
  have htau_pos : 0 < tau := div_pos heps hdenom_pos
  have hword := KerRealPotentialWordConvergence1086.finite_limit_word_uniform
    b hb hbnonneg hbzero hbsupport 1 epsilon one_pos he F hF hFC
    ({[]} : Finset (List (Fin 3))) tau htau_pos
  rcases hword with ⟨d, hd_pos, hd_bound⟩
  have hmem : Set.Ioo (0 : ℝ) (min epsilon d) ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Ioo_mem_nhdsGT (lt_min he hd_pos)
  filter_upwards [hmem] with delta hdelta
  have hd0 : 0 < delta := hdelta.1
  have hde_lt : delta < epsilon := (lt_min_iff.mp hdelta.2).1
  have hde : delta ≤ epsilon := le_of_lt hde_lt
  have hdd : delta < d := (lt_min_iff.mp hdelta.2).2
  let U_delta : SpatialPoint → ℝ := fun x =>
    ∫ z : SpatialPoint, h delta (KerRealRadialLaplacian1025.radialQ z) * gK (x - z)
  let K_delta : SpatialPoint → ℝ := fun z =>
    KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
      (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
  let V_delta : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, K_delta z * F (x - z)
  have hUd_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) U_delta :=
    (KerRealLocalSmoothCandidate1090.mollified_truncated_source_regular gK hgK delta hd0).2
  have hUd_int : Integrable (fun x => U_delta x * phi x) volume :=
    integrable_continuous_mul_test U_delta phi hUd_smooth.continuous hphi hphiC
  have hv_eq : (∫ x : SpatialPoint, v delta x * phi x) =
      m⁻¹ * ∫ x : SpatialPoint, U_delta x * phi x := by
    have hnorm := (KerRealNormalizedTestPairing1087.normalized_pairing_integrable_and_integral_eq
      g phi delta).2.2
    dsimp only [v, rho, b, m] at hnorm ⊢
    rw [hnorm]
    congr 1
    have htrunc : (fun x : SpatialPoint =>
        (∫ z : SpatialPoint, (delta ^ 3)⁻¹ *
          KerRealPoissonProfile1050.profile1045 (KerRealRadialLaplacian1025.radialQ z / delta ^ 2) *
          g (x - z)) * phi x) =
        fun x : SpatialPoint => U_delta x * phi x := by
      funext x
      have hrw := KerRealLocalTruncationPairing1070.raw_u_mul_phi_eq_truncated
        g phi a0 ha0 K hcollar delta hd0 (hde.trans hea) x
      dsimp only [K] at hrw
      rw [hrw]
      congr 1
      dsimp only [U_delta, h, b, gK, K]
      congr 1
      funext z
      rw [div_one]
    exact congrArg (fun f : SpatialPoint → ℝ => ∫ x : SpatialPoint, f x) htrunc
  have hG_eq : (∫ x : SpatialPoint, G x * phi x) =
      m⁻¹ * ∫ x : SpatialPoint, (U x - V x) * phi x := by
    have hpt : (fun x : SpatialPoint => G x * phi x) =
        fun x : SpatialPoint => m⁻¹ * ((U x - V x) * phi x) := by
      funext x
      dsimp only [G]
      ring
    rw [hpt, integral_const_mul]
  have hdiff_int : Integrable (fun x => (U_delta x - (U x - V x)) * phi x) volume := by
    have hpt : (fun x : SpatialPoint => (U_delta x - (U x - V x)) * phi x) =
        fun x : SpatialPoint => U_delta x * phi x - (U x - V x) * phi x := by
      funext x
      ring
    rw [hpt]
    exact hUd_int.sub hUV_int
  have hsub_int : (∫ x : SpatialPoint, U_delta x * phi x) -
      (∫ x : SpatialPoint, (U x - V x) * phi x) =
      ∫ x : SpatialPoint, (U_delta x - (U x - V x)) * phi x := by
    rw [← integral_sub hUd_int hUV_int]
    congr 1
    funext x
    ring
  have hpt_bound : ∀ x : SpatialPoint,
      |(U_delta x - (U x - V x)) * phi x| ≤ tau * |phi x| := by
    intro x
    by_cases hphix : phi x = 0
    · simp [hphix]
    · have hx_supp : x ∈ tsupport phi := subset_tsupport phi hphix
      have hx_ball : x ∈ Metric.ball x0 a0 := hphiW hx_supp
      have hfeq := finite_weak_equation_on_ball
        Omega hOmega g r hg hr hweak x0 a0 ha0 h4a0 F hF hFC hFr
        epsilon delta he hea hd0 hde x hx_ball
      dsimp only [b, K, gK, h] at hfeq
      have hdiff_eq : U_delta x - (U x - V x) = V x - V_delta x := by
        linarith
      have hword_x := hd_bound delta hd0 hde hdd [] (Finset.mem_singleton_self []) x
      change |V_delta x - V x| < tau at hword_x
      have habs_le : |U_delta x - (U x - V x)| ≤ tau := by
        rw [hdiff_eq, abs_sub_comm]
        exact le_of_lt hword_x
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right habs_le (abs_nonneg (phi x))
  have hint_le : |∫ x : SpatialPoint, (U_delta x - (U x - V x)) * phi x| ≤
      tau * ∫ x : SpatialPoint, |phi x| := by
    have h1 : |∫ x : SpatialPoint, (U_delta x - (U x - V x)) * phi x| ≤
        ∫ x : SpatialPoint, ‖(U_delta x - (U x - V x)) * phi x‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm
        (fun x : SpatialPoint => (U_delta x - (U x - V x)) * phi x)
    have h2 : (∫ x : SpatialPoint, ‖(U_delta x - (U x - V x)) * phi x‖) ≤
        ∫ x : SpatialPoint, tau * |phi x| := by
      apply integral_mono hdiff_int.norm (hphi_abs_int.const_mul tau)
      intro x
      dsimp only
      rw [Real.norm_eq_abs]
      exact hpt_bound x
    rw [integral_const_mul] at h2
    exact h1.trans h2
  rw [Real.dist_eq, hv_eq, hG_eq, ← mul_sub, hsub_int, abs_mul, abs_of_pos hminv_pos]
  have hmul_le : m⁻¹ * |∫ x : SpatialPoint, (U_delta x - (U x - V x)) * phi x| ≤
      tau * (m⁻¹ * ∫ x : SpatialPoint, |phi x|) := by
    have h := mul_le_mul_of_nonneg_left hint_le (le_of_lt hminv_pos)
    linarith
  have hstrict : tau * (m⁻¹ * ∫ x : SpatialPoint, |phi x|) < eps := by
    have hlt : tau * (m⁻¹ * ∫ x : SpatialPoint, |phi x|) <
        tau * (m⁻¹ * (∫ x : SpatialPoint, |phi x|) + 1) := by
      nlinarith [htau_pos]
    have heq : tau * (m⁻¹ * (∫ x : SpatialPoint, |phi x|) + 1) = eps :=
      div_mul_cancel₀ eps (ne_of_gt hdenom_pos)
    linarith
  exact lt_of_le_of_lt hmul_le hstrict

theorem local_candidate_pairing
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g r : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega)
    (hweak : ∀ phi : SpatialPoint → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) phi → HasCompactSupport phi →
      tsupport phi ⊆ Omega →
      (∫ y : SpatialPoint, g y * KerRealWeakPoisson1019.lap908 phi y) =
        ∫ y : SpatialPoint, r y * phi y)
    (x0 : SpatialPoint) (a0 : ℝ) (ha0 : 0 < a0)
    (h4a0 : Metric.closedBall x0 (4*a0) ⊆ Omega)
    (F : SpatialPoint → ℝ) (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hFC : HasCompactSupport F)
    (hFr : Set.EqOn F r (Metric.ball x0 (3*a0)))
    (epsilon : ℝ) (he : 0 < epsilon) (hea : epsilon ≤ a0) :
    let b : ℝ → ℝ := KerRealPoissonProfile1050.profile1045
    let m : ℝ := ∫ z : SpatialPoint, b (KerRealRadialLaplacian1025.radialQ z)
    let K : Set SpatialPoint := Metric.closedBall x0 (3*a0)
    let gK : SpatialPoint → ℝ := K.indicator g
    let h : ℝ → ℝ → ℝ := fun a t => (a^3)⁻¹ * b (t/a^2) / (1:ℝ)
    let J : ℝ := ∫ t in (0:ℝ)..1, Real.sqrt t * b t
    let L : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon^2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon^2),
          J/(4*(1:ℝ)*t*Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    let U : SpatialPoint → ℝ := fun x =>
      ∫ z : SpatialPoint, h epsilon (KerRealRadialLaplacian1025.radialQ z) * gK (x-z)
    let V : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, L z * F (x-z)
    let G : SpatialPoint → ℝ := fun x => (U x - V x)/m
    ∀ phi : SpatialPoint → ℝ,
      ContDiff ℝ (∞ : WithTop ℕ∞) phi → HasCompactSupport phi →
      tsupport phi ⊆ Metric.ball x0 a0 →
      Integrable (fun x => G x * phi x) volume ∧
      Integrable (fun x => g x * phi x) volume ∧
      (∫ x : SpatialPoint, G x * phi x) = ∫ x : SpatialPoint, g x * phi x := by
  intro b m K gK h J L U V G phi hphi hphiC hphiW
  have hcollar_all := common_collar_of_tsupport_subset_ball Omega x0 a0 ha0 h4a0 phi hphiW
  have hsource := source_side_pairing_tendsto
    Omega hOmega g r hg hr hweak x0 a0 ha0 h4a0 F hF hFC hFr epsilon he hea
    phi hphi hphiC hphiW
  have htest := KerRealNormalizedTestPairing1087.normalized_test_pairing_tendsto
    Omega hOmega g hg phi hphi hphiC hcollar_all.2.2.1 a0 ha0 K
    hcollar_all.1 hcollar_all.2.1 hcollar_all.2.2.2
  haveI : Filter.NeBot (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := nhdsWithin_Ioi_neBot le_rfl
  refine ⟨hsource.1, htest.2.1, ?_⟩
  exact tendsto_nhds_unique hsource.2 htest.2.2.2
end KerRealLocalCandidatePairing1093
