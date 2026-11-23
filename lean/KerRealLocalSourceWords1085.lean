import KerRealInteriorSourceCutoff1063
import KerRealDerivativeSourceValues1080
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices MeasureTheory Set
open KerRealDerivativeSourceValues1080
open scoped ContDiff
namespace KerRealLocalSourceWords1085

/-- On the closed ball `Metric.closedBall x0 (3 * a0)`, the localized source
`Omega.indicator (fun z => chi z * r z)` agrees with `r`. -/
theorem indicator_cutoff_mul_eqOn_closedBall
    (Omega : Set SpatialPoint) (x0 : SpatialPoint) (a0 : ℝ) (ha0 : 0 < a0)
    (h4a0 : Metric.closedBall x0 (4 * a0) ⊆ Omega)
    (chi : SpatialPoint → ℝ) (N : Set SpatialPoint)
    (h3a0_N : Metric.closedBall x0 (3 * a0) ⊆ N)
    (hchi_N : Set.EqOn chi (fun _ => 1) N)
    (r : SpatialPoint → ℝ) :
    Set.EqOn (Omega.indicator (fun z => chi z * r z)) r (Metric.closedBall x0 (3 * a0)) := by
  intro z hz
  have hz4 : z ∈ Metric.closedBall x0 (4 * a0) :=
    Metric.closedBall_subset_closedBall (by linarith) hz
  have hzOmega : z ∈ Omega := h4a0 hz4
  have hzN : z ∈ N := h3a0_N hz
  rw [Set.indicator_of_mem hzOmega, hchi_N hzN, one_mul]

/-- On the open ball `Metric.ball x0 (3 * a0)`, the localized source
`Omega.indicator (fun z => chi z * r z)` agrees with `r`. -/
theorem indicator_cutoff_mul_eqOn_ball
    (Omega : Set SpatialPoint) (x0 : SpatialPoint) (a0 : ℝ) (ha0 : 0 < a0)
    (h4a0 : Metric.closedBall x0 (4 * a0) ⊆ Omega)
    (chi : SpatialPoint → ℝ) (N : Set SpatialPoint)
    (h3a0_N : Metric.closedBall x0 (3 * a0) ⊆ N)
    (hchi_N : Set.EqOn chi (fun _ => 1) N)
    (r : SpatialPoint → ℝ) :
    Set.EqOn (Omega.indicator (fun z => chi z * r z)) r (Metric.ball x0 (3 * a0)) :=
  (indicator_cutoff_mul_eqOn_closedBall Omega x0 a0 ha0 h4a0 chi N h3a0_N hchi_N r).mono
    Metric.ball_subset_closedBall

/-- The coordinate-update map `t ↦ Function.update p j t` tends to `p` as `t → p j`. -/
theorem tendsto_update_self (p : SpatialPoint) (j : Fin 3) :
    Filter.Tendsto (Function.update p j) (nhds (p j)) (nhds p) := by
  have hc := (hasDerivAt_update p j (p j)).continuousAt.tendsto
  rwa [Function.update_eq_self j p] at hc

/-- For `p ∈ Metric.ball x0 R` and `j : Fin 3`, the coordinate-update slice
`Function.update p j t` lies in `Metric.ball x0 R` for `t` in a neighborhood of `p j`. -/
theorem eventually_update_mem_ball
    (x0 : SpatialPoint) (R : ℝ) {p : SpatialPoint} (hp : p ∈ Metric.ball x0 R) (j : Fin 3) :
    ∀ᶠ t : ℝ in nhds (p j), Function.update p j t ∈ Metric.ball x0 R :=
  (tendsto_update_self p j).eventually (Metric.isOpen_ball.mem_nhds hp)

/-- If `f` and `g` agree on `Metric.ball x0 R`, then for every `p ∈ Metric.ball x0 R` and
`j : Fin 3`, their coordinate-update slices through `p` are eventually equal near `p j`. -/
theorem slice_eventuallyEq_of_eqOn_ball
    {f g : SpatialPoint → ℝ} {x0 : SpatialPoint} {R : ℝ}
    (heq : Set.EqOn f g (Metric.ball x0 R))
    {p : SpatialPoint} (hp : p ∈ Metric.ball x0 R) (j : Fin 3) :
    (fun t : ℝ => g (Function.update p j t)) =ᶠ[nhds (p j)]
      (fun t : ℝ => f (Function.update p j t)) :=
  (eventually_update_mem_ball x0 R hp j).mono fun _ ht => (heq ht).symm

/-- One-step genuine coordinate-derivative transfer on `Metric.ball x0 R` before word induction:
if `f` is globally smooth and `Set.EqOn f g (Metric.ball x0 R)`, then at every
`p ∈ Metric.ball x0 R` and `j : Fin 3`, the coordinate-update slice of `g` has genuine
`HasDerivAt` at `p j` with derivative `KWA3StaticSlices.spatialCoordDeriv f p j`. -/
theorem hasDerivAt_update_of_eqOn_ball
    {f g : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    {x0 : SpatialPoint} {R : ℝ} (heq : Set.EqOn f g (Metric.ball x0 R))
    {p : SpatialPoint} (hp : p ∈ Metric.ball x0 R) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => g (Function.update p j t))
      (KWA3StaticSlices.spatialCoordDeriv f p j) (p j) :=
  (hasDerivAt_update_spatialCoordDeriv f hf j p).congr_of_eventuallyEq
    (slice_eventuallyEq_of_eqOn_ball heq hp j)

/-- One-step local agreement of `KWA3StaticSlices.spatialCoordDeriv` on `Metric.ball x0 R`. -/
theorem spatialCoordDeriv_eqOn_ball
    {f g : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    {x0 : SpatialPoint} {R : ℝ} (heq : Set.EqOn f g (Metric.ball x0 R))
    (j : Fin 3) :
    Set.EqOn (fun p => KWA3StaticSlices.spatialCoordDeriv f p j)
      (fun p => KWA3StaticSlices.spatialCoordDeriv g p j) (Metric.ball x0 R) := by
  intro p hp
  exact (hasDerivAt_update_of_eqOn_ball hf heq hp j).deriv.symm

/-- Word-induction local agreement (Written 1032 Lemma 3.1): if `F` is globally smooth and
compactly supported and agrees with `r` on `Metric.ball x0 R`, then for every finite word
`w : List (Fin 3)`, `wordSource w F` and `wordSource w r` agree on `Metric.ball x0 R`. -/
theorem wordSource_eqOn_ball
    {F r : SpatialPoint → ℝ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hF_comp : HasCompactSupport F)
    {x0 : SpatialPoint} {R : ℝ} (heq0 : Set.EqOn F r (Metric.ball x0 R))
    (w : List (Fin 3)) :
    Set.EqOn (wordSource w F) (wordSource w r) (Metric.ball x0 R) := by
  induction w with
  | nil => exact heq0
  | cons j w ih =>
      exact spatialCoordDeriv_eqOn_ball (word_source_regular F hF hF_comp w).1 ih j

/-- Genuine coordinate-slice derivative of `wordSource w r` at every `p ∈ Metric.ball x0 R`
and every `j : Fin 3`, transferred from `wordSource w F` by eventual slice equality. -/
theorem hasDerivAt_update_wordSource_of_eqOn_ball
    {F r : SpatialPoint → ℝ} (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hF_comp : HasCompactSupport F)
    {x0 : SpatialPoint} {R : ℝ} (heq0 : Set.EqOn F r (Metric.ball x0 R))
    (w : List (Fin 3)) {p : SpatialPoint} (hp : p ∈ Metric.ball x0 R) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => wordSource w r (Function.update p j t))
      (wordSource (j :: w) F p) (p j) :=
  ((word_source_regular F hF hF_comp w).2.2 j p).congr_of_eventuallyEq
    (slice_eventuallyEq_of_eqOn_ball (wordSource_eqOn_ball hF hF_comp heq0 w) hp j)

theorem interior_source_word_agreement
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (x0 : SpatialPoint) (hx0 : x0 ∈ Omega) (r : SpatialPoint → ℝ)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega) :
    ∃ (a0 : ℝ) (chi : SpatialPoint → ℝ) (N : Set SpatialPoint),
      0 < a0 ∧ Metric.closedBall x0 (4 * a0) ⊆ Omega ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) chi ∧ (∀ z, 0 ≤ chi z ∧ chi z ≤ 1) ∧
      HasCompactSupport chi ∧ tsupport chi ⊆ Metric.closedBall x0 (4 * a0) ∧
      IsOpen N ∧ Metric.closedBall x0 (3 * a0) ⊆ N ∧ Set.EqOn chi (fun _ => 1) N ∧
      (let F := Omega.indicator (fun z => chi z * r z)
       ContDiff ℝ (∞ : WithTop ℕ∞) F ∧ HasCompactSupport F ∧ tsupport F ⊆ tsupport chi ∧
       (∀ w : List (Fin 3), Set.EqOn (wordSource w F) (wordSource w r)
         (Metric.ball x0 (3 * a0))) ∧
       ∀ (w : List (Fin 3)) (p : SpatialPoint), p ∈ Metric.ball x0 (3 * a0) →
         ∀ j : Fin 3, HasDerivAt
           (fun t : ℝ => wordSource w r (Function.update p j t))
           (wordSource (j :: w) F p) (p j)) := by
  obtain ⟨a0, chi, N, ha0, h4a0, hchi_smooth, hchi_bounds, hchi_comp, hchi_supp,
    hN_open, h3a0_N, hchi_N, hF_smooth, hF_comp, hF_supp⟩ :=
    KerRealInteriorSourceCutoff1063.interior_source_cutoff Omega hOmega x0 hx0 r hr
  have heq0 : Set.EqOn (Omega.indicator (fun z => chi z * r z)) r (Metric.ball x0 (3 * a0)) :=
    indicator_cutoff_mul_eqOn_ball Omega x0 a0 ha0 h4a0 chi N h3a0_N hchi_N r
  refine ⟨a0, chi, N, ha0, h4a0, hchi_smooth, hchi_bounds, hchi_comp, hchi_supp,
    hN_open, h3a0_N, hchi_N, ?_⟩
  dsimp only
  exact ⟨hF_smooth, hF_comp, hF_supp,
    fun w => wordSource_eqOn_ball hF_smooth hF_comp heq0 w,
    fun w p hp j => hasDerivAt_update_wordSource_of_eqOn_ball hF_smooth hF_comp heq0 w hp j⟩

end KerRealLocalSourceWords1085
