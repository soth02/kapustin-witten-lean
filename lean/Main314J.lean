import Comparison311J
import S2Bound311
import Probe311J

set_option autoImplicit false
noncomputable section
open Set Filter KWP7Ball459 KWIdent482 KWNamed454
open KWTargetApproximation KWCoordinateLaplacian KWEnergyStepC3AK083N361
open KWEnergyStepC3F012Drop420 KWJoinComparison311
open scoped Topology

namespace KWF405Join314

/-- The S2 model and the sign/flat model are identical even at totalized values. -/
theorem same_model (d : Data) (j : Fin 2) (q : Point) :
    KWF405S2Bound150.m d j q = KWF405Model150.m d j q :=
  KWF405Join311Probe.model_identity d j q

theorem height_coords (X : Space) : (coords X).2.2 = X 2 := rfl

/-- Literal guarded polynomial quotient; no radius or ScalarData premise is needed. -/
theorem quotient_identity (d : Data) (j : Fin 2) (q : Point)
    (hz : zeta (center d j) q ≠ 0) :
    (zc q ^ 2 - (d.a : ℂ)^2) / zeta (center d j) q =
      zc q + (center d j : ℂ) := by
  have hp : (center d j : ℂ)^2 = (d.a : ℂ)^2 := by
    exact_mod_cast KWF405S2Bound150.center_sq d j
  have he : zeta (center d j) q = zc q - (center d j : ℂ) := by
    apply Complex.ext <;> simp [zeta, zc]
  apply (div_eq_iff hz).2
  rw [he, ← hp]
  ring

/-- One S2 witness precedes both centers and every query point. All F405 guards persist. -/
theorem f405_of_scalarData (d : KWTargetApproximation.Data)
    (hd : KWTargetApproximation.ValidData d) (hs : KWMinimumTarget.ScalarData d) :
    ∃ M : ℝ, 0 ≤ M ∧ KWEnergyStepC3F012Drop420.F405 d M := by
  obtain ⟨M,hM,_,hbound⟩ := KWF405S2Bound150.same_witness d hd hs.2.2.1
  have hA : 0 ≤ Mp M := (Mp_pos hM).le
  refine ⟨M,hM,?_⟩
  intro j
  let c : Space := vec (center d j,0,0)
  let W : Space → ℝ := KWDifference167.w d j ∘ coords
  have hc : c 2 = 0 := by simp [c, vec]
  have hdomain : coords ⁻¹' KWDifference167.U d j = upperBall c d.a := by
    ext X
    change (0 < (coords X).2.2 ∧ Rp (center d j) (coords X) < d.a) ↔
      (0 < X 2 ∧ ‖X-c‖ < d.a)
    rw [height_coords, KWS3Flat164.radius_coords]
  have hsub : upperBall c d.a ⊆ Metric.ball c d.a := by
    intro X hX
    simpa only [Metric.mem_ball, dist_eq_norm] using hX.2
  obtain ⟨h,hh⟩ := PoissonC1304.exists_C1 d.a c (Mp M) hd.1 hc hA
  have hWreg : ContDiffOn ℝ 2 W (upperBall c d.a) := by
    have hw := KWDifference167.euclidean_c2 d hd hs.1 j
    rw [hdomain] at hw
    exact hw
  have hWbound : ∀ X ∈ upperBall c d.a, |W X| ≤ Mp M := by
    intro X hX
    have hr : Rp (center d j) (coords X) ≤ d.a := by
      rw [KWS3Flat164.radius_coords]
      exact hX.2.le
    have hy : 0 < (coords X).2.2 := by rw [height_coords]; exact hX.1
    exact hbound j (coords X) hy hr
  have hnonneg : ∀ X ∈ upperBall c d.a, 0 ≤ h X :=
    fun X hX => hh.2.2.2.2.1 X (hsub hX) hX.1
  have hhcap : ∀ xi : Space, 0 < xi 2 → ‖xi-c‖ = d.a →
      Tendsto h (𝓝[Metric.ball c d.a] xi) (𝓝 (Mp M)) := by
    intro xi hy hr
    have hsph : xi ∈ Metric.sphere c d.a := by
      simpa only [Metric.mem_sphere, dist_eq_norm] using hr
    have ht := hh.2.2.2.2.2 xi hsph hy.ne'
    simpa [PoissonC161.sign, not_lt.mpr hy.le, hy] using ht
  have hflat : ∀ xi : Space, xi 2 = 0 → 0 < ‖xi-c‖ → ‖xi-c‖ ≤ d.a →
      Tendsto W (𝓝[upperBall c d.a] xi) (𝓝 0) := by
    intro xi hy hr hra
    exact KWS3Flat164.c3_flat d hd hs.2.2.2 j xi hy hr hra
  have hcap : ∀ xi : Space, 0 < xi 2 → ‖xi-c‖ = d.a → ∀ e : ℝ, 0 < e →
      ∀ᶠ X in 𝓝[upperBall c d.a] xi, |W X| ≤ Mp M + e := by
    intro xi _ _ e he
    filter_upwards [self_mem_nhdsWithin] with X hX
    exact (hWbound X hX).trans (by linarith)
  have hsign : ∀ X ∈ upperBall c d.a,
      (0 < W X → 0 ≤ lap W X) ∧
      (W X < 0 → 0 ≤ lap (fun Z => -W Z) X) := by
    intro X hX
    have hu : X ∈ coords ⁻¹' KWDifference167.U d j := by
      rw [hdomain]
      exact hX
    exact KWDifference167.c3_sign_literal d hd hs.1 hs.2.1 j X hu
  have hcompare : ∀ X ∈ upperBall c d.a, |W X| ≤ h X :=
    (KWJoinComparison311.contract_C3 c d.a (Mp M) (Mp M) hd.1 hc hA hA h W
      hh.1 hh.2.1 hnonneg hhcap hWreg hWbound hflat hcap hsign).2
  intro q hy hz hr
  have hXradius : ‖vec q-c‖ = Rp (center d j) q := by
    have he := KWS3Flat164.radius_coords (center d j) (vec q)
    rw [coords_vec] at he
    exact he.symm
  have hXheight : (vec q) 2 = q.2.2 := by simp [vec]
  have hX : vec q ∈ upperBall c d.a := by
    refine ⟨?_,?_⟩
    · rw [hXheight]; exact hy
    · rw [hXradius]
      exact hr.trans_lt (by linarith [hd.1])
  have hg := OpenGradient161.c2_contract h c d.a (Mp M) hd.1 hA hc
    hh.1 hh.2.1 (fun X hX => (hh.2.2.1 X hX).1)
    (fun X hX => (hh.2.2.1 X hX).2) hh.2.2.2.1 hh.2.2.2.2.1
    (vec q) (by rw [hXheight]; exact hy.le) (by rw [hXradius]; exact hr)
  have hA8 : d.scalar q - Real.log ‖(zc q ^ 2 - (d.a : ℂ)^2) / zeta (center d j) q‖
      - Real.log (q.2.2 * Rp (center d j) q) = W (vec q) := by
    rw [quotient_identity d j q hz]
    simp only [W, Function.comp_apply, coords_vec, KWDifference167.w, KWF405Model150.m]
    ring
  rw [hA8]
  have hgR : h (vec q) ≤ 6 * Mp M * Rp (center d j) q / d.a := by
    simpa only [hXradius] using hg.2.1.trans hg.2.2
  exact (hcompare (vec q) hX).trans hgR

/-- Compile the output at the unchanged datum in the literal Main715 consumer. -/
theorem literal_consumer (d : Data) (hd : ValidData d) (hs : KWMinimumTarget.ScalarData d) :
    KWEnergyStepC3S10Lean298.P_knot d :=
  KWS10Reexport715.P_knot_from_685 d hd hs (f405_of_scalarData d hd hs)

end KWF405Join314
