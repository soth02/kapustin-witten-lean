import KerRealRemovableCRBridge829
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices KerRealRemovableCRBridge829
open scoped ContDiff Topology
namespace KerRealLocalForcingCutoff854

/-- The closed horizontal cylinder stays strictly inside the original Pi ball. -/
theorem cylinder_in_ball (r : ℝ) (p : SpatialPoint)
    (hp0 : p 0 = r) (hp1 : p 1 = 0) (ε : ℝ) (hε : 0 < ε)
    (a : ℂ) (t : ℝ) (ha : ‖a‖ ≤ 4 * (ε / 8))
    (ht : t ∈ Set.Ioo (p 2 - ε / 4) (p 2 + ε / 4)) :
    embed r a t ∈ Metric.ball p ε := by
  rw [Metric.mem_ball, dist_pi_lt_iff hε]
  intro j
  fin_cases j
  · change dist (r + a.re) (p 0) < ε
    rw [hp0, Real.dist_eq]
    have h := Complex.abs_re_le_norm a
    have heq : r + a.re - r = a.re := by ring
    rw [heq]
    linarith
  · change dist a.im (p 1) < ε
    rw [hp1, Real.dist_eq, sub_zero]
    have h := Complex.abs_im_le_norm a
    linarith
  · change dist t (p 2) < ε
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]

/-- Locality at an open inner cylinder and an open exterior zero collar. -/
theorem localized_smooth (R : ℝ) (hR : 0 < R) (J : Set ℝ) (hJ : IsOpen J)
    (g : ℂ × ℝ → ℂ)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g
      {u : ℂ × ℝ | ‖u.1‖ < 4 * R ∧ u.2 ∈ J})
    (χ : ContDiffBump (0 : ℂ)) (hχ : χ.rOut = 3 * R) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun u : ℂ × ℝ => (χ u.1 : ℂ) * g u)
      {u | u.2 ∈ J} := by
  have hW : IsOpen {u : ℂ × ℝ | ‖u.1‖ < 4 * R ∧ u.2 ∈ J} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter (hJ.preimage continuous_snd)
  intro u hu
  by_cases hi : ‖u.1‖ < 4 * R
  · have hc : ContDiff ℝ (∞ : WithTop ℕ∞) (fun v : ℂ × ℝ => (χ v.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (χ.contDiff.comp contDiff_fst)
    exact (hc.contDiffAt.mul (hg.contDiffAt (hW.mem_nhds ⟨hi, hu⟩))).contDiffWithinAt
  · have hout : 3 * R < ‖u.1‖ := by linarith
    have hn : ∀ᶠ v : ℂ × ℝ in 𝓝 u, 3 * R < ‖v.1‖ :=
      (isOpen_lt continuous_const continuous_fst.norm).mem_nhds hout
    have heq : (fun v : ℂ × ℝ => (χ v.1 : ℂ) * g v) =ᶠ[𝓝 u] (fun _ => 0) := by
      filter_upwards [hn] with v hv
      have hz : χ v.1 = 0 := χ.zero_of_le_dist (by simpa [hχ, dist_zero_right] using hv.le)
      simp only [hz, Complex.ofReal_zero, zero_mul]
    exact (contDiffAt_const.congr_of_eventuallyEq heq).contDiffWithinAt

theorem supported_forcing_on_cylinder
    (U : Set SpatialPoint) (hU : IsOpen U) (r : ℝ) (p : SpatialPoint)
    (hp : p ∈ U) (hp0 : p 0 = r) (hp1 : p 1 = 0)
    (g : ℂ × ℝ → ℂ)
    (hg : ContDiffOn ℝ (∞ : WithTop ℕ∞) g
      {u | embed r u.1 u.2 ∈ U}) :
    ∃ R : ℝ, 0 < R ∧ ∃ J : Set ℝ, IsOpen J ∧ p 2 ∈ J ∧
      (∀ a : ℂ, ∀ t : ℝ, ‖a‖ ≤ 4 * R → t ∈ J → embed r a t ∈ U) ∧
      ∃ q : ℂ × ℝ → ℂ,
        ContDiffOn ℝ (∞ : WithTop ℕ∞) q {u | u.2 ∈ J} ∧
        (∀ a : ℂ, ∀ t : ℝ, ‖a‖ ≤ 2 * R → t ∈ J → q (a,t) = g (a,t)) ∧
        (∀ a : ℂ, ∀ t : ℝ, t ∈ J → 3 * R ≤ ‖a‖ → q (a,t) = 0) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p hp
  let R : ℝ := ε / 8
  have hR : 0 < R := by dsimp [R]; positivity
  let J := Set.Ioo (p 2 - ε / 4) (p 2 + ε / 4)
  have hJ : IsOpen J := isOpen_Ioo
  have hpJ : p 2 ∈ J := by constructor <;> dsimp [J] <;> linarith
  have hcyl : ∀ a : ℂ, ∀ t : ℝ, ‖a‖ ≤ 4 * R → t ∈ J → embed r a t ∈ U := by
    intro a t ha ht
    exact hball (cylinder_in_ball r p hp0 hp1 ε hε a t ha ht)
  let χ : ContDiffBump (0 : ℂ) := ⟨2 * R, 3 * R, by positivity, by linarith⟩
  refine ⟨R, hR, J, hJ, hpJ, hcyl, (fun u => (χ u.1 : ℂ) * g u), ?_, ?_, ?_⟩
  · apply localized_smooth R hR J hJ g _ χ rfl
    exact hg.mono (fun u hu => hcyl u.1 u.2 hu.1.le hu.2)
  · intro a t ha _
    have hone : χ a = 1 := χ.one_of_mem_closedBall (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using ha)
    simp only [hone, Complex.ofReal_one, one_mul]
  · intro a t _ ha
    have hzero : χ a = 0 := χ.zero_of_le_dist (by
      simpa only [dist_zero_right] using ha)
    simp only [hzero, Complex.ofReal_zero, zero_mul]
end KerRealLocalForcingCutoff854
