import KerRealRadialSolve1027
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealInteriorSourceCutoff1063
open scoped BigOperators

/-- Inner plateau radius `R₁ = 7 a₀ / 2` of Written 1032 Lemma 2.2. -/
noncomputable def cutoffR1 (a0 : ℝ) : ℝ := 7 * a0 / 2

/-- Outer support radius `R₂ = 15 a₀ / 4` of Written 1032 Lemma 2.2. -/
noncomputable def cutoffR2 (a0 : ℝ) : ℝ := 15 * a0 / 4

/-- Coordinate factor `smoothTransition (((R₂² - (zⱼ - x₀ⱼ)²) / (R₂² - R₁²)))` of the product cutoff. -/
noncomputable def cutoffCoord (x0 : SpatialPoint) (a0 : ℝ) (j : Fin 3) (z : SpatialPoint) : ℝ :=
  Real.smoothTransition
    (((cutoffR2 a0) ^ 2 - (z j - x0 j) ^ 2) / ((cutoffR2 a0) ^ 2 - (cutoffR1 a0) ^ 2))

/-- Product plateau cutoff `χ(z) = ∏ j : Fin 3, cutoffCoord x₀ a₀ j z` of Written 1032 Lemma 2.2. -/
noncomputable def productCutoff (x0 : SpatialPoint) (a0 : ℝ) (z : SpatialPoint) : ℝ :=
  ∏ j : Fin 3, cutoffCoord x0 a0 j z

theorem cutoffR1_pos {a0 : ℝ} (ha0 : 0 < a0) : 0 < cutoffR1 a0 := by
  unfold cutoffR1
  linarith

theorem cutoffR2_pos {a0 : ℝ} (ha0 : 0 < a0) : 0 < cutoffR2 a0 := by
  unfold cutoffR2
  linarith

/-- Strict radius separation `3 a₀ < R₁ < R₂ < 4 a₀` for `a₀ > 0`. -/
theorem cutoff_radii_lt {a0 : ℝ} (ha0 : 0 < a0) :
    3 * a0 < cutoffR1 a0 ∧ cutoffR1 a0 < cutoffR2 a0 ∧ cutoffR2 a0 < 4 * a0 := by
  unfold cutoffR1 cutoffR2
  refine ⟨by linarith, by linarith, by linarith⟩

theorem cutoff_denom_eq (a0 : ℝ) :
    (cutoffR2 a0) ^ 2 - (cutoffR1 a0) ^ 2 = (29 / 16) * a0 ^ 2 := by
  unfold cutoffR1 cutoffR2
  ring

theorem cutoff_denom_pos {a0 : ℝ} (ha0 : 0 < a0) :
    0 < (cutoffR2 a0) ^ 2 - (cutoffR1 a0) ^ 2 := by
  rw [cutoff_denom_eq]
  positivity

theorem cutoffCoord_contDiff (x0 : SpatialPoint) (a0 : ℝ) (j : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (cutoffCoord x0 a0 j) := by
  unfold cutoffCoord
  have htr : ContDiff ℝ (∞ : WithTop ℕ∞) Real.smoothTransition :=
    Real.smoothTransition.contDiff (n := ⊤)
  have harg : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun z : SpatialPoint =>
        (((cutoffR2 a0) ^ 2 - (z j - x0 j) ^ 2) / ((cutoffR2 a0) ^ 2 - (cutoffR1 a0) ^ 2))) :=
    (contDiff_const.sub (((contDiff_apply ℝ ℝ j).sub contDiff_const).pow 2)).div_const _
  exact htr.comp harg

theorem productCutoff_contDiff (x0 : SpatialPoint) (a0 : ℝ) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (productCutoff x0 a0) := by
  unfold productCutoff
  exact contDiff_prod fun j _ => cutoffCoord_contDiff x0 a0 j

theorem cutoffCoord_nonneg (x0 : SpatialPoint) (a0 : ℝ) (j : Fin 3) (z : SpatialPoint) :
    0 ≤ cutoffCoord x0 a0 j z :=
  Real.smoothTransition.nonneg _

theorem cutoffCoord_le_one (x0 : SpatialPoint) (a0 : ℝ) (j : Fin 3) (z : SpatialPoint) :
    cutoffCoord x0 a0 j z ≤ 1 :=
  Real.smoothTransition.le_one _

theorem productCutoff_bounds (x0 : SpatialPoint) (a0 : ℝ) (z : SpatialPoint) :
    0 ≤ productCutoff x0 a0 z ∧ productCutoff x0 a0 z ≤ 1 := by
  unfold productCutoff
  exact ⟨Finset.prod_nonneg fun j _ => cutoffCoord_nonneg x0 a0 j z,
    Finset.prod_le_one (fun j _ => cutoffCoord_nonneg x0 a0 j z)
      (fun j _ => cutoffCoord_le_one x0 a0 j z)⟩

theorem cutoffCoord_eq_one_of_abs_le (x0 : SpatialPoint) {a0 : ℝ} (ha0 : 0 < a0)
    (j : Fin 3) {z : SpatialPoint} (hz : |z j - x0 j| ≤ cutoffR1 a0) :
    cutoffCoord x0 a0 j z = 1 := by
  unfold cutoffCoord
  apply Real.smoothTransition.one_of_one_le
  rw [one_le_div (cutoff_denom_pos ha0)]
  have hb := abs_le.mp hz
  have hsq : (z j - x0 j) ^ 2 ≤ (cutoffR1 a0) ^ 2 := by
    nlinarith [hb.1, hb.2]
  linarith

theorem productCutoff_eq_one_on_ball (x0 : SpatialPoint) {a0 : ℝ} (ha0 : 0 < a0) :
    Set.EqOn (productCutoff x0 a0) (fun _ => 1) (Metric.ball x0 (cutoffR1 a0)) := by
  intro z hz
  unfold productCutoff
  have hdist : ‖z - x0‖ ≤ cutoffR1 a0 := by
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp hz).le
  have hcoord : ∀ j : Fin 3, |z j - x0 j| ≤ cutoffR1 a0 := by
    intro j
    have hj := (pi_norm_le_iff_of_nonneg (cutoffR1_pos ha0).le).mp hdist j
    simpa [Pi.sub_apply, Real.norm_eq_abs] using hj
  exact Finset.prod_eq_one fun j _ => cutoffCoord_eq_one_of_abs_le x0 ha0 j (hcoord j)

theorem closedBall_three_subset_ball_cutoffR1 (x0 : SpatialPoint) {a0 : ℝ} (ha0 : 0 < a0) :
    Metric.closedBall x0 (3 * a0) ⊆ Metric.ball x0 (cutoffR1 a0) := by
  intro z hz
  rw [Metric.mem_ball]
  exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (cutoff_radii_lt ha0).1

theorem cutoffCoord_eq_zero_of_lt_abs (x0 : SpatialPoint) {a0 : ℝ} (ha0 : 0 < a0)
    (j : Fin 3) {z : SpatialPoint} (hz : cutoffR2 a0 < |z j - x0 j|) :
    cutoffCoord x0 a0 j z = 0 := by
  unfold cutoffCoord
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : (cutoffR2 a0) ^ 2 ≤ (z j - x0 j) ^ 2 := by
    rcases lt_abs.mp hz with h1 | h1 <;> nlinarith [cutoffR2_pos ha0]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (cutoff_denom_pos ha0).le

theorem support_productCutoff_subset_closedBall_R2 (x0 : SpatialPoint) {a0 : ℝ} (ha0 : 0 < a0) :
    Function.support (productCutoff x0 a0) ⊆ Metric.closedBall x0 (cutoffR2 a0) := by
  intro z hz
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (cutoffR2_pos ha0).le]
  intro j
  rw [Pi.sub_apply, Real.norm_eq_abs]
  by_contra hlt
  push_neg at hlt
  have hzero : cutoffCoord x0 a0 j z = 0 := cutoffCoord_eq_zero_of_lt_abs x0 ha0 j hlt
  have hprod : productCutoff x0 a0 z = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hzero
  exact hz hprod

theorem tsupport_productCutoff_subset_R2 (x0 : SpatialPoint) {a0 : ℝ} (ha0 : 0 < a0) :
    tsupport (productCutoff x0 a0) ⊆ Metric.closedBall x0 (cutoffR2 a0) :=
  closure_minimal (support_productCutoff_subset_closedBall_R2 x0 ha0) Metric.isClosed_closedBall

theorem tsupport_productCutoff_subset (x0 : SpatialPoint) {a0 : ℝ} (ha0 : 0 < a0) :
    tsupport (productCutoff x0 a0) ⊆ Metric.closedBall x0 (4 * a0) :=
  (tsupport_productCutoff_subset_R2 x0 ha0).trans
    (Metric.closedBall_subset_closedBall (cutoff_radii_lt ha0).2.2.le)

theorem hasCompactSupport_productCutoff (x0 : SpatialPoint) {a0 : ℝ} (ha0 : 0 < a0) :
    HasCompactSupport (productCutoff x0 a0) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall x0 (4 * a0))
    (isClosed_tsupport _) (tsupport_productCutoff_subset x0 ha0)

theorem support_indicator_cutoff_mul_subset
    (Omega : Set SpatialPoint) (chi r : SpatialPoint → ℝ) :
    Function.support (Omega.indicator (fun z => chi z * r z)) ⊆ Function.support chi := by
  rw [Set.support_indicator]
  exact Set.inter_subset_right.trans (Function.support_mul_subset_left chi r)

theorem tsupport_indicator_cutoff_mul_subset
    (Omega : Set SpatialPoint) (chi r : SpatialPoint → ℝ) :
    tsupport (Omega.indicator (fun z => chi z * r z)) ⊆ tsupport chi :=
  closure_mono (support_indicator_cutoff_mul_subset Omega chi r)

theorem hasCompactSupport_indicator_cutoff_mul
    (Omega : Set SpatialPoint) (chi r : SpatialPoint → ℝ) (hchi : HasCompactSupport chi) :
    HasCompactSupport (Omega.indicator (fun z => chi z * r z)) :=
  hchi.mono (support_indicator_cutoff_mul_subset Omega chi r)

theorem contDiff_indicator_cutoff_mul
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega) (chi r : SpatialPoint → ℝ)
    (hchi : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hsupp : tsupport chi ⊆ Omega)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (Omega.indicator (fun z => chi z * r z)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p ∈ Omega
  · have hprod : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => chi z * r z) Omega :=
      hchi.contDiffOn.mul hr
    have hat : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun z => chi z * r z) p :=
      hprod.contDiffAt (hOmega.mem_nhds hp)
    have hev : Omega.indicator (fun z => chi z * r z) =ᶠ[nhds p] (fun z => chi z * r z) :=
      Filter.mem_of_superset (hOmega.mem_nhds hp) fun z hz => Set.indicator_of_mem hz _
    exact hat.congr_of_eventuallyEq hev
  · have hp_not : p ∉ tsupport chi := fun h => hp (hsupp h)
    have hchi_zero : chi =ᶠ[nhds p] 0 := not_mem_tsupport_iff_eventuallyEq.mp hp_not
    have hev0 : Omega.indicator (fun z => chi z * r z) =ᶠ[nhds p] (fun _ => (0 : ℝ)) := by
      refine hchi_zero.mono fun z hz => ?_
      change chi z = 0 at hz
      exact Set.indicator_apply_eq_zero.mpr fun _ => by rw [hz, zero_mul]
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev0

theorem indicator_cutoff_mul_congr
    (Omega : Set SpatialPoint) (chi r1 r2 : SpatialPoint → ℝ) (h : Set.EqOn r1 r2 Omega) :
    Omega.indicator (fun z => chi z * r1 z) = Omega.indicator (fun z => chi z * r2 z) :=
  Set.indicator_congr fun z hz => by rw [h hz]

theorem interior_source_cutoff
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (x0 : SpatialPoint) (hx0 : x0 ∈ Omega) (r : SpatialPoint → ℝ)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega) :
    ∃ (a0 : ℝ) (chi : SpatialPoint → ℝ) (N : Set SpatialPoint),
      0 < a0 ∧ Metric.closedBall x0 (4 * a0) ⊆ Omega ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) chi ∧ (∀ z, 0 ≤ chi z ∧ chi z ≤ 1) ∧
      HasCompactSupport chi ∧ tsupport chi ⊆ Metric.closedBall x0 (4 * a0) ∧
      IsOpen N ∧ Metric.closedBall x0 (3 * a0) ⊆ N ∧ Set.EqOn chi (fun _ => 1) N ∧
      (let F := Omega.indicator (fun z => chi z * r z)
       ContDiff ℝ (∞ : WithTop ℕ∞) F ∧ HasCompactSupport F ∧ tsupport F ⊆ tsupport chi) := by
  obtain ⟨rho, hrho, hball⟩ := Metric.isOpen_iff.mp hOmega x0 hx0
  let a0 : ℝ := rho / 8
  have ha0 : 0 < a0 := by dsimp [a0]; linarith
  have h4a0 : Metric.closedBall x0 (4 * a0) ⊆ Omega := by
    intro z hz
    apply hball
    rw [Metric.mem_ball]
    have hz' := Metric.mem_closedBall.mp hz
    dsimp [a0] at hz'
    linarith
  refine ⟨a0, productCutoff x0 a0, Metric.ball x0 (cutoffR1 a0), ha0, h4a0,
    productCutoff_contDiff x0 a0, productCutoff_bounds x0 a0,
    hasCompactSupport_productCutoff x0 ha0, tsupport_productCutoff_subset x0 ha0,
    Metric.isOpen_ball, closedBall_three_subset_ball_cutoffR1 x0 ha0,
    productCutoff_eq_one_on_ball x0 ha0, ?_⟩
  dsimp only
  refine ⟨contDiff_indicator_cutoff_mul Omega hOmega (productCutoff x0 a0) r
      (productCutoff_contDiff x0 a0) ((tsupport_productCutoff_subset x0 ha0).trans h4a0) hr,
    hasCompactSupport_indicator_cutoff_mul Omega (productCutoff x0 a0) r
      (hasCompactSupport_productCutoff x0 ha0),
    tsupport_indicator_cutoff_mul_subset Omega (productCutoff x0 a0) r⟩
end KerRealInteriorSourceCutoff1063
