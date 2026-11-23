import Input1DiskSquareTransfer1579
set_option autoImplicit false
open KWKerRealSourceBindCore717 Input1UpperGraphGeometry1547
open scoped ContDiff
namespace Input1DiskCoreLocal059

/-! Core localization of a disk-smooth field (planner unit input1/059/FO2-CORELOC059).

Construction (frozen route, constants simplified and disclosed in RESULT.md):
* `a := max r (1/2)` (so `r ≤ a`, `0 < a < 1`; this replaces the WLOG `0 < r` case split),
  `rho := (1 + a)/2`, `c := (1 - rho)/2 > 0` (the frozen `delta` is `2c = 1 - rho`).
* `chi : ContDiffBump (0 : E)` with `rIn = a`, `rOut = rho`; `K z := chi z • H z` is smooth on `E`.
* `s t := smoothTransition (t / c - 1)` cuts off the lower part of the sphere (`s = 0` for `t ≤ c`,
  `s = 1` for `t ≥ 2c`).
* `F q := s (q 2) • K (planar q)`; `xi.val p := F p.val`. -/

/-- The planar projection `Space → E`, `q ↦ (q 0, q 1)`; on the sphere it is `diskCoordinates`. -/
noncomputable def planar (q : Space) : E :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![q 0, q 1]

theorem planar_val (p : Sphere) : planar p.val = diskCoordinates p := rfl

theorem planar_contDiff : ContDiff ℝ ∞ planar := by
  have h0 : ContDiff ℝ ∞ (fun q : Space => q 0) :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj (0 : Fin 3)).contDiff
  have h1 : ContDiff ℝ ∞ (fun q : Space => q 1) :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj (1 : Fin 3)).contDiff
  have hv : ContDiff ℝ ∞ (fun q : Space => (![q 0, q 1] : Fin 2 → ℝ)) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · simpa using h0
    · simpa using h1
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp hv

theorem B_open : IsOpen B := isOpen_lt continuous_norm continuous_const

theorem diskCoordinates_norm_sq (p : Sphere) :
    ‖diskCoordinates p‖ ^ 2 = p.val 0 ^ 2 + p.val 1 ^ 2 := by
  have h0 : (diskCoordinates p) 0 = p.val 0 := rfl
  have h1 : (diskCoordinates p) 1 = p.val 1 := rfl
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two, h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

/-- Smoothness of the disk-localized field `chi • H` on all of `E`. -/
theorem localized_contDiff (H : E → V) (hH : ContDiffOn ℝ ∞ H B) (chi : ContDiffBump (0 : E))
    (hrho : chi.rOut < 1) : ContDiff ℝ ∞ (fun z : E => chi z • H z) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ B
  · exact (chi.contDiff.contDiffAt).smul (hH.contDiffAt (B_open.mem_nhds hz))
  · have hz1 : chi.rOut < ‖z‖ := by
      have : ¬ ‖z‖ < 1 := hz
      linarith [not_lt.mp this]
    have hev : (fun w : E => chi w • H w) =ᶠ[nhds z] fun _ => (0 : V) := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz1] with w hw
      have hw' : chi.rOut < ‖w‖ := hw
      have hc : chi w = 0 := chi.zero_of_le_dist (by rw [dist_zero_right]; exact le_of_lt hw')
      simp [hc]
    exact contDiffAt_const.congr_of_eventuallyEq hev

theorem core_of_disk_smooth (H : E → V) (hH : ContDiffOn ℝ ∞ H B)
    (r : ℝ) (hr1 : r < 1) :
    ∃ xi : Core, ∀ p : Sphere, p ∈ upper → ‖diskCoordinates p‖ < r →
      xi.val p = H (diskCoordinates p) := by
  -- constants
  set a : ℝ := max r (1 / 2) with ha_def
  have har : r ≤ a := le_max_left _ _
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_right r (1 / 2))
  have ha1 : a < 1 := max_lt hr1 (by norm_num)
  set rho : ℝ := (1 + a) / 2 with hrho_def
  have harho : a < rho := by rw [hrho_def]; linarith
  have hrho1 : rho < 1 := by rw [hrho_def]; linarith
  set c : ℝ := (1 - rho) / 2 with hc_def
  have hc0 : 0 < c := by rw [hc_def]; linarith
  -- (1) the disk bump
  let chi : ContDiffBump (0 : E) := ⟨a, rho, ha0, harho⟩
  have hchi_out : chi.rOut = rho := rfl
  have hchi_in : chi.rIn = a := rfl
  -- (2) the localized field
  let K : E → V := fun z => chi z • H z
  have hK : ContDiff ℝ ∞ K := localized_contDiff H hH chi (by rw [hchi_out]; exact hrho1)
  -- (3) the height cutoff
  let s : ℝ → ℝ := fun t => Real.smoothTransition (t / c - 1)
  have hs : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp ((contDiff_id.div_const c).sub contDiff_const)
  -- (4) the ambient field
  let F : Space → V := fun q => s (q 2) • K (planar q)
  have h2 : ContDiff ℝ ∞ (fun q : Space => q 2) :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)).contDiff
  have hF : ContDiff ℝ ∞ F := (hs.comp h2).smul (hK.comp planar_contDiff)
  -- (5) the Core section
  have hsupp : tsupport (fun p : Sphere => F p.val) ⊆ {p | c ≤ tau p} := by
    apply closure_minimal
    · intro p hp
      by_contra hlt
      have ht : tau p < c := lt_of_not_ge hlt
      have hneg : p.val 2 / c - 1 ≤ 0 := by
        have : p.val 2 / c < 1 := (div_lt_one hc0).mpr ht
        linarith
      have hs0 : s (p.val 2) = 0 := Real.smoothTransition.zero_of_nonpos hneg
      exact hp (by simp [F, hs0])
    · exact isClosed_le continuous_const continuous_tau
  have hcore : IsCore (fun p : Sphere => F p.val) := by
    refine ⟨⟨F, hF, fun _ => rfl⟩, HasCompactSupport.of_compactSpace _, ?_⟩
    intro p hp
    have h := hsupp hp
    change c ≤ tau p at h
    change 0 < tau p
    linarith
  refine ⟨⟨fun p : Sphere => F p.val, hcore⟩, ?_⟩
  -- (6) agreement on the cap
  intro p hp hpr
  have ht : 0 < p.val 2 := hp
  have hsq := sphere_squares p
  have hn := diskCoordinates_norm_sq p
  have hnn : 0 ≤ ‖diskCoordinates p‖ := norm_nonneg _
  have hlt : ‖diskCoordinates p‖ < rho := by linarith
  have hplane : p.val 0 ^ 2 + p.val 1 ^ 2 < rho ^ 2 := by
    rw [← hn]; nlinarith
  have hheight : 2 * c ≤ p.val 2 := by
    rw [hc_def]
    nlinarith
  have hs1 : s (p.val 2) = 1 := by
    apply Real.smoothTransition.one_of_one_le
    have : 2 ≤ p.val 2 / c := (le_div_iff₀ hc0).mpr (by linarith)
    linarith
  have hchi1 : chi (diskCoordinates p) = 1 := by
    apply chi.one_of_mem_closedBall
    rw [Metric.mem_closedBall, dist_zero_right, hchi_in]
    linarith
  show F p.val = H (diskCoordinates p)
  simp only [F, K, planar_val, hs1, hchi1, one_smul]

end Input1DiskCoreLocal059
