import KerRealLocalSourceWords1085
import KerRealBoundedMollifierConvolution1062
import KerRealLimitWordDerivatives1083
import KerRealNormalizedTestPairing1087
import KerRealLocalMollifierSmooth1064
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices MeasureTheory
open scoped ContDiff
namespace KerRealLocalSmoothCandidate1090

/-- The fixed profile composition `z ↦ profile1045 (radialQ z)` is genuinely integrable on
`SpatialPoint = Fin 3 → ℝ`, and its integral `m = ∫ z, profile1045 (radialQ z)` is strictly positive,
derived from `KerRealNormalizedTestPairing1087.scaled_mass_eq_fixed_mass_and_pos` at scale `a = 1`. -/
theorem fixed_profile_integrable_and_pos :
    let b : ℝ → ℝ := KerRealPoissonProfile1050.profile1045
    let m : ℝ := ∫ z : SpatialPoint, b (KerRealRadialLaplacian1025.radialQ z)
    Integrable (fun z : SpatialPoint => b (KerRealRadialLaplacian1025.radialQ z)) volume ∧
    0 < m := by
  intro b m
  have h1 := KerRealNormalizedTestPairing1087.scaled_mass_eq_fixed_mass_and_pos 1 one_pos
  have hfun :
      (fun z : SpatialPoint => b (KerRealRadialLaplacian1025.radialQ z)) =
        (fun z : SpatialPoint => ((1 : ℝ) ^ 3)⁻¹ *
          b (KerRealRadialLaplacian1025.radialQ z / (1 : ℝ) ^ 2)) := by
    funext z
    dsimp [b]
    norm_num
  refine ⟨?_, KerRealNormalizedTestPairing1087.fixed_mass_pos⟩
  rw [hfun]
  exact h1.1

/-- For any open `Omega`, `g` with `LocallyIntegrableOn g Omega volume`, `x0 : SpatialPoint`,
and `a0 : ℝ` with `Metric.closedBall x0 (4 * a0) ⊆ Omega`, the compact closed ball
`K = Metric.closedBall x0 (3 * a0)` is contained in `Omega` (when `0 < a0`), and its indicator
truncation `gK = K.indicator g` is genuinely globally integrable without any exterior assumption on `g`. -/
theorem truncated_source_integrable
    (Omega : Set SpatialPoint) (g : SpatialPoint → ℝ)
    (hg : LocallyIntegrableOn g Omega volume)
    (x0 : SpatialPoint) (a0 : ℝ) (ha0 : 0 < a0)
    (h4a0 : Metric.closedBall x0 (4 * a0) ⊆ Omega) :
    let K : Set SpatialPoint := Metric.closedBall x0 (3 * a0)
    let gK : SpatialPoint → ℝ := K.indicator g
    K ⊆ Omega ∧ Integrable gK volume := by
  intro K gK
  have hK : IsCompact K := isCompact_closedBall x0 (3 * a0)
  have hKO : K ⊆ Omega := (Metric.closedBall_subset_closedBall (by linarith)).trans h4a0
  exact ⟨hKO, (integrable_indicator_iff hK.measurableSet).2 (hg.integrableOn_compact_subset hKO hK)⟩

/-- Folding the `c = 1` profile kernel `h epsilon (radialQ z) = (epsilon ^ 3)⁻¹ * b (radialQ z / epsilon ^ 2) / 1`
to the `1062` kernel `rho_epsilon z = (epsilon ^ 3)⁻¹ * b (radialQ z / epsilon ^ 2)`:
for `0 < epsilon` and `Integrable gK volume`, the translated product is genuinely integrable at every
center `x` and its convolution integral `U` is globally `C^∞`. -/
theorem mollified_truncated_source_regular
    (gK : SpatialPoint → ℝ) (hgK : Integrable gK volume)
    (epsilon : ℝ) (heps : 0 < epsilon) :
    let b : ℝ → ℝ := KerRealPoissonProfile1050.profile1045
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / (1 : ℝ)
    let U : SpatialPoint → ℝ := fun x =>
      ∫ z : SpatialPoint, h epsilon (KerRealRadialLaplacian1025.radialQ z) * gK (x - z)
    (∀ x : SpatialPoint,
      Integrable (fun z => h epsilon (KerRealRadialLaplacian1025.radialQ z) * gK (x - z)) volume) ∧
    ContDiff ℝ (∞ : WithTop ℕ∞) U := by
  intro b h U
  have h1062 :=
    KerRealBoundedMollifierConvolution1062.bounded_mollifier_convolution epsilon heps gK hgK
  have hprod (x : SpatialPoint) :
      (fun z : SpatialPoint => h epsilon (KerRealRadialLaplacian1025.radialQ z) * gK (x - z)) =
        (fun z : SpatialPoint =>
          ((epsilon ^ 3)⁻¹ * b (KerRealRadialLaplacian1025.radialQ z / epsilon ^ 2)) * gK (x - z)) := by
    funext z
    dsimp [h]
    rw [div_one]
  have hU :
      U = (fun x : SpatialPoint =>
        ∫ z : SpatialPoint,
          ((epsilon ^ 3)⁻¹ * b (KerRealRadialLaplacian1025.radialQ z / epsilon ^ 2)) * gK (x - z)) := by
    funext x
    exact congrArg (fun f : SpatialPoint → ℝ => ∫ z : SpatialPoint, f z) (hprod x)
  refine ⟨fun x => ?_, ?_⟩
  · rw [hprod x]
    exact (h1062.1 x).1
  · rw [hU]
    exact h1062.2

/-- Specialization of `KerRealLimitWordDerivatives1083.limit_word_identity` to `b = profile1045`,
`c = 1`, `epsilon > 0`, smooth compactly supported `F`, and the empty word `w = []`:
every-center integrability of `z ↦ L z * F (x - z)` and global `C^∞` smoothness of `V`. -/
theorem limiting_potential_source_regular
    (F : SpatialPoint → ℝ) (hF_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) F)
    (hF_comp : HasCompactSupport F)
    (epsilon : ℝ) (heps : 0 < epsilon) :
    let b : ℝ → ℝ := KerRealPoissonProfile1050.profile1045
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / (1 : ℝ)
    let J : ℝ := ∫ t in (0 : ℝ)..1, Real.sqrt t * b t
    let L : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * (1 : ℝ) * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    let V : SpatialPoint → ℝ := fun x => ∫ z : SpatialPoint, L z * F (x - z)
    (∀ x : SpatialPoint, Integrable (fun z => L z * F (x - z)) volume) ∧
    ContDiff ℝ (∞ : WithTop ℕ∞) V := by
  intro b h J L V
  have hprof := KerRealPoissonProfile1050.profile1045_guards
  have h1083 :
      ContDiff ℝ (∞ : WithTop ℕ∞) V ∧
      (∀ x : SpatialPoint,
        Integrable (fun z => L z * F (x - z)) volume ∧
        V x = ∫ z, L z * F (x - z)) ∧
      ∀ (j : Fin 3) (x : SpatialPoint),
        HasDerivAt (fun t : ℝ => V (Function.update x j t))
          (∫ z, L z * KerRealDerivativeSourceValues1080.wordSource [j] F (x - z)) (x j) :=
    KerRealLimitWordDerivatives1083.limit_word_identity
      b hprof.1 (fun t _ => (hprof.2.1 t).1) hprof.2.2.1 hprof.2.2.2
      (1 : ℝ) epsilon one_pos heps F hF_smooth hF_comp []
  exact ⟨fun x => (h1083.2.1 x).1, h1083.1⟩

/-- For globally `C^∞` functions `U, V : SpatialPoint → ℝ` and positive mass `0 < m`,
the mass-normalized candidate `G x = (U x - V x) / m` is globally `C^∞` and satisfies
`m * G x = U x - V x` at every `x : SpatialPoint`. -/
theorem normalized_candidate_smooth_and_mul_eq
    (U V : SpatialPoint → ℝ)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) U)
    (hV : ContDiff ℝ (∞ : WithTop ℕ∞) V)
    (m : ℝ) (hm : 0 < m) :
    let G : SpatialPoint → ℝ := fun x => (U x - V x) / m
    ContDiff ℝ (∞ : WithTop ℕ∞) G ∧
    ∀ x : SpatialPoint, m * G x = U x - V x := by
  intro G
  refine ⟨(hU.sub hV).div_const m, fun x => mul_div_cancel₀ (U x - V x) hm.ne'⟩

theorem local_smooth_candidate
    (Omega : Set SpatialPoint) (hOmega : IsOpen Omega)
    (g r : SpatialPoint → ℝ) (hg : LocallyIntegrableOn g Omega volume)
    (hr : ContDiffOn ℝ (∞ : WithTop ℕ∞) r Omega)
    (x0 : SpatialPoint) (hx0 : x0 ∈ Omega) :
    let b : ℝ → ℝ := KerRealPoissonProfile1050.profile1045
    let m : ℝ := ∫ z : SpatialPoint, b (KerRealRadialLaplacian1025.radialQ z)
    Integrable (fun z : SpatialPoint => b (KerRealRadialLaplacian1025.radialQ z)) volume ∧
    0 < m ∧
    ∃ (a0 : ℝ) (chi : SpatialPoint → ℝ) (N : Set SpatialPoint),
      0 < a0 ∧ Metric.closedBall x0 (4*a0) ⊆ Omega ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) chi ∧ (∀ z, 0 ≤ chi z ∧ chi z ≤ 1) ∧
      HasCompactSupport chi ∧ tsupport chi ⊆ Metric.closedBall x0 (4*a0) ∧
      IsOpen N ∧ Metric.closedBall x0 (3*a0) ⊆ N ∧ Set.EqOn chi (fun _ => 1) N ∧
      (let F : SpatialPoint → ℝ := Omega.indicator (fun z => chi z * r z)
       let K : Set SpatialPoint := Metric.closedBall x0 (3*a0)
       let gK : SpatialPoint → ℝ := K.indicator g
       ContDiff ℝ (∞ : WithTop ℕ∞) F ∧ HasCompactSupport F ∧
       tsupport F ⊆ tsupport chi ∧ Set.EqOn F r (Metric.ball x0 (3*a0)) ∧
       Integrable gK volume ∧
       ∀ (epsilon : ℝ), 0 < epsilon → epsilon ≤ a0 →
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
         (∀ x : SpatialPoint,
           Integrable (fun z => h epsilon (KerRealRadialLaplacian1025.radialQ z) * gK (x-z)) volume ∧
           Integrable (fun z => L z * F (x-z)) volume) ∧
         ContDiff ℝ (∞ : WithTop ℕ∞) U ∧
         ContDiff ℝ (∞ : WithTop ℕ∞) V ∧
         ContDiff ℝ (∞ : WithTop ℕ∞) G ∧
         ∀ x : SpatialPoint, m * G x = U x - V x) := by
  intro b m
  have hbm := fixed_profile_integrable_and_pos
  obtain ⟨a0, chi, N, ha0, h4a0, hchi_smooth, hchi_bounds, hchi_comp, hchi_supp,
    hN_open, h3a0_N, hchi_N, hF_pack⟩ :=
    KerRealLocalSourceWords1085.interior_source_word_agreement Omega hOmega x0 hx0 r hr
  refine ⟨hbm.1, hbm.2, a0, chi, N, ha0, h4a0, hchi_smooth, hchi_bounds, hchi_comp, hchi_supp,
    hN_open, h3a0_N, hchi_N, ?_⟩
  intro F K gK
  have hF_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) F := hF_pack.1
  have hF_comp : HasCompactSupport F := hF_pack.2.1
  have hF_supp : tsupport F ⊆ tsupport chi := hF_pack.2.2.1
  have hF_eq : Set.EqOn F r (Metric.ball x0 (3 * a0)) := hF_pack.2.2.2.1 []
  have hgK : Integrable gK volume :=
    (truncated_source_integrable Omega g hg x0 a0 ha0 h4a0).2
  refine ⟨hF_smooth, hF_comp, hF_supp, hF_eq, hgK, ?_⟩
  intro epsilon heps _heps_le h J L U V G
  have hU_reg := mollified_truncated_source_regular gK hgK epsilon heps
  have hV_reg := limiting_potential_source_regular F hF_smooth hF_comp epsilon heps
  have hG_reg := normalized_candidate_smooth_and_mul_eq U V hU_reg.2 hV_reg.2 m hbm.2
  exact ⟨fun x => ⟨hU_reg.1 x, hV_reg.1 x⟩, hU_reg.2, hV_reg.2, hG_reg.1, hG_reg.2⟩

end KerRealLocalSmoothCandidate1090
