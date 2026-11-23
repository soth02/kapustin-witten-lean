import KerRealLocalSourceWords1085
import KerRealSpatialPotentialL1Passage1075
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices MeasureTheory
open KerRealDerivativeSourceValues1080
open scoped ContDiff
namespace KerRealLocalKernelSampling1088

/-- On `SpatialPoint = Fin 3 → ℝ`, each coordinate square `z j ^ 2` is bounded above by the
sum-of-squares radial quadratic form `KerRealRadialLaplacian1025.radialQ z`. -/
theorem coord_sq_le_radialQ (z : SpatialPoint) (j : Fin 3) :
    z j ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z :=
  Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ j)

/-- If `0 < epsilon` and `radialQ z < epsilon ^ 2`, then each coordinate norm `‖z j‖` is bounded
above by `epsilon`. -/
theorem coord_norm_le_of_radialQ_lt_sq {epsilon : ℝ} (he : 0 < epsilon) {z : SpatialPoint}
    (hQ : KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2) (j : Fin 3) :
    ‖z j‖ ≤ epsilon := by
  rw [Real.norm_eq_abs]
  exact le_trans (Real.abs_le_sqrt (coord_sq_le_radialQ z j))
    (le_of_lt ((Real.sqrt_lt' he).mpr hQ))

/-- On the Pi supremum norm carrier `SpatialPoint = Fin 3 → ℝ`, `0 < epsilon` and
`radialQ z < epsilon ^ 2` imply `‖z‖ ≤ epsilon` by bounding each coordinate square by `radialQ z`. -/
theorem norm_le_of_radialQ_lt_sq {epsilon : ℝ} (he : 0 < epsilon) {z : SpatialPoint}
    (hQ : KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2) :
    ‖z‖ ≤ epsilon :=
  (pi_norm_le_iff_of_nonneg (le_of_lt he)).2 (coord_norm_le_of_radialQ_lt_sq he hQ)

/-- Strict Pi supremum norm bound `‖z‖ < epsilon` when `0 < epsilon` and
`radialQ z < epsilon ^ 2`. -/
theorem norm_lt_of_radialQ_lt_sq {epsilon : ℝ} (he : 0 < epsilon) {z : SpatialPoint}
    (hQ : KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2) :
    ‖z‖ < epsilon :=
  KerRealEuclideanInverseRadius1056.norm_lt_of_radialQ_lt_sq he hQ

/-- Translation inclusion into the inner plateau ball: if `0 < epsilon`, `epsilon ≤ a0`,
`x ∈ Metric.ball x0 a0`, and `radialQ z < epsilon ^ 2`, then `x - z ∈ Metric.ball x0 (3 * a0)`. -/
theorem sub_mem_ball_three_of_radialQ_lt_sq
    {x0 x z : SpatialPoint} {a0 epsilon : ℝ}
    (he : 0 < epsilon) (hea : epsilon ≤ a0)
    (hx : x ∈ Metric.ball x0 a0)
    (hQ : KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2) :
    x - z ∈ Metric.ball x0 (3 * a0) := by
  have ha0 : 0 < a0 := lt_of_lt_of_le he hea
  have hxz : ‖x - x0‖ < a0 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hx
  have hz : ‖z‖ ≤ epsilon := norm_le_of_radialQ_lt_sq he hQ
  rw [Metric.mem_ball, dist_eq_norm, sub_right_comm x z x0]
  have htri : ‖x - x0 - z‖ ≤ ‖x - x0‖ + ‖z‖ := norm_sub_le (x - x0) z
  linarith

/-- Pointwise weighted source-word substitution everywhere in `z : SpatialPoint`:
if `K z = 0` whenever `epsilon ^ 2 ≤ radialQ z` and `wordSource w F` agrees with `wordSource w r`
on `Metric.ball x0 (3 * a0)`, then for every `x ∈ Metric.ball x0 a0` and every `z : SpatialPoint`,
`K z * wordSource w F (x - z) = K z * wordSource w r (x - z)`. -/
theorem weighted_wordSource_eq_of_radialQ_support
    {x0 : SpatialPoint} {a0 epsilon : ℝ}
    (he : 0 < epsilon) (hea : epsilon ≤ a0)
    {F r K : SpatialPoint → ℝ} (w : List (Fin 3))
    (hwords : Set.EqOn (wordSource w F) (wordSource w r) (Metric.ball x0 (3 * a0)))
    (hsuppK : ∀ z, epsilon ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → K z = 0)
    {x : SpatialPoint} (hx : x ∈ Metric.ball x0 a0) (z : SpatialPoint) :
    K z * wordSource w F (x - z) = K z * wordSource w r (x - z) := by
  by_cases hQ : epsilon ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z
  · rw [hsuppK z hQ, zero_mul, zero_mul]
  · have hQ_lt : KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 := lt_of_not_ge hQ
    have hmem : x - z ∈ Metric.ball x0 (3 * a0) :=
      sub_mem_ball_three_of_radialQ_lt_sq he hea hx hQ_lt
    rw [hwords hmem]

/-- Genuine Bochner integrability of the weighted translated cutoff word
`z ↦ K z * wordSource w F (x - z)` from `Integrable K volume` and smooth compact support of `F`. -/
theorem integrable_mul_translated_wordSource
    {F K : SpatialPoint → ℝ}
    (hF_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hF_comp : HasCompactSupport F)
    (hK : Integrable K volume)
    (w : List (Fin 3)) (x : SpatialPoint) :
    Integrable (fun z : SpatialPoint => K z * wordSource w F (x - z)) volume := by
  obtain ⟨hw_smooth, hw_comp, _hw_deriv⟩ :=
    KerRealDerivativeSourceValues1080.word_source_regular F hF_smooth hF_comp w
  obtain ⟨M, hM⟩ := hw_comp.exists_bound_of_continuous hw_smooth.continuous
  have hcont : Continuous (fun z : SpatialPoint => wordSource w F (x - z)) :=
    hw_smooth.continuous.comp (continuous_const.sub continuous_id)
  have hbdd : ∃ C : ℝ, ∀ z : SpatialPoint, ‖wordSource w F (x - z)‖ ≤ C :=
    ⟨M, fun z => hM (x - z)⟩
  have hprod : Integrable (fun z : SpatialPoint => wordSource w F (x - z) * K z) volume :=
    hK.bdd_mul hcont.aestronglyMeasurable hbdd
  have heq : (fun z : SpatialPoint => K z * wordSource w F (x - z)) =
      (fun z : SpatialPoint => wordSource w F (x - z) * K z) := by
    funext z
    exact mul_comm (K z) (wordSource w F (x - z))
  rwa [heq]

/-- Combined pointwise equality, integrability transfer, and integral equality between the cutoff
extension `F` and the original source `r` under `radialQ` support of `K`. -/
theorem integrable_and_integral_wordSource_transfer
    {x0 : SpatialPoint} {a0 epsilon : ℝ}
    (he : 0 < epsilon) (hea : epsilon ≤ a0)
    {F r K : SpatialPoint → ℝ}
    (hF_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hF_comp : HasCompactSupport F)
    (hK : Integrable K volume)
    (hsuppK : ∀ z, epsilon ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → K z = 0)
    (w : List (Fin 3))
    (hwords : Set.EqOn (wordSource w F) (wordSource w r) (Metric.ball x0 (3 * a0)))
    {x : SpatialPoint} (hx : x ∈ Metric.ball x0 a0) :
    (∀ z, K z * wordSource w F (x - z) = K z * wordSource w r (x - z)) ∧
    Integrable (fun z => K z * wordSource w r (x - z)) volume ∧
    (∫ z, K z * wordSource w r (x - z)) = ∫ z, K z * wordSource w F (x - z) := by
  have hpt : ∀ z, K z * wordSource w F (x - z) = K z * wordSource w r (x - z) :=
    weighted_wordSource_eq_of_radialQ_support he hea w hwords hsuppK hx
  have hfun : (fun z => K z * wordSource w r (x - z)) =
      (fun z => K z * wordSource w F (x - z)) := by
    funext z
    exact (hpt z).symm
  have hintF : Integrable (fun z => K z * wordSource w F (x - z)) volume :=
    integrable_mul_translated_wordSource hF_smooth hF_comp hK w x
  refine ⟨hpt, ?_, ?_⟩
  · rwa [hfun]
  · rw [hfun]

theorem interior_kernel_word_sampling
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
       ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ a0 →
       ∀ (K : SpatialPoint → ℝ), Integrable K volume →
         (∀ z, epsilon ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → K z = 0) →
       ∀ (w : List (Fin 3)) (x : SpatialPoint), x ∈ Metric.ball x0 a0 →
         (∀ z, K z * wordSource w F (x-z) = K z * wordSource w r (x-z)) ∧
         Integrable (fun z => K z * wordSource w r (x-z)) volume ∧
         (∫ z, K z * wordSource w r (x-z)) = ∫ z, K z * wordSource w F (x-z)) := by
  obtain ⟨a0, chi, N, ha0, h4a0, hchi_smooth, hchi_bounds, hchi_comp, hchi_supp,
    hN_open, h3a0_N, hchi_N, hF_pack⟩ :=
    KerRealLocalSourceWords1085.interior_source_word_agreement Omega hOmega x0 hx0 r hr
  dsimp only at hF_pack ⊢
  rcases hF_pack with ⟨hF_smooth, hF_comp, hF_supp, hwords, _hderiv⟩
  refine ⟨a0, chi, N, ha0, h4a0, hchi_smooth, hchi_bounds, hchi_comp, hchi_supp,
    hN_open, h3a0_N, hchi_N, hF_smooth, hF_comp, hF_supp, ?_⟩
  intro epsilon he hea K hK hsuppK w x hx
  exact integrable_and_integral_wordSource_transfer he hea hF_smooth hF_comp hK hsuppK w
    (hwords w) hx

end KerRealLocalKernelSampling1088
