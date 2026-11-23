import KerRealFixedSourceValuePassage1078
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.Operations
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
namespace KerRealDerivativeSourceValues1080

/-- Iterated coordinate-derivative source along a finite word `w : List (Fin 3)`,
using the literal totalized slice derivative `KWA3StaticSlices.spatialCoordDeriv`. -/
noncomputable def wordSource : List (Fin 3) → (SpatialPoint → ℝ) → SpatialPoint → ℝ
  | [], f => f
  | j :: w, f => fun x => KWA3StaticSlices.spatialCoordDeriv (wordSource w f) x j

@[simp] theorem wordSource_nil (f : SpatialPoint → ℝ) :
    wordSource [] f = f := rfl

@[simp] theorem wordSource_cons (j : Fin 3) (w : List (Fin 3)) (f : SpatialPoint → ℝ) :
    wordSource (j :: w) f =
      fun x => KWA3StaticSlices.spatialCoordDeriv (wordSource w f) x j := rfl

/-- For any smooth scalar field `g : SpatialPoint → ℝ`, the coordinate slice
`s ↦ g (Function.update x j s)` has genuine derivative `fderiv ℝ g x (Pi.single j 1)` at `x j`. -/
theorem hasDerivAt_update_fderiv_single
    (g : SpatialPoint → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (j : Fin 3) (x : SpatialPoint) :
    HasDerivAt (fun s : ℝ => g (Function.update x j s))
      (fderiv ℝ g x (Pi.single j (1 : ℝ))) (x j) := by
  have hdiff : DifferentiableAt ℝ g x :=
    (hg.differentiable (by decide : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).differentiableAt
  have hupd : HasDerivAt (Function.update x j) (Pi.single j (1 : ℝ)) (x j) :=
    hasDerivAt_update x j (x j)
  have heq : x = Function.update x j (x j) := (Function.update_eq_self j x).symm
  exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq (x j) hupd heq

/-- For any smooth scalar field `g : SpatialPoint → ℝ`, the totalized coordinate slice derivative
`KWA3StaticSlices.spatialCoordDeriv g x j` equals `fderiv ℝ g x (Pi.single j 1)`. -/
theorem spatialCoordDeriv_eq_fderiv_single
    (g : SpatialPoint → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (j : Fin 3) (x : SpatialPoint) :
    KWA3StaticSlices.spatialCoordDeriv g x j =
      fderiv ℝ g x (Pi.single j (1 : ℝ)) :=
  (hasDerivAt_update_fderiv_single g hg j x).deriv

/-- For any smooth scalar field `g : SpatialPoint → ℝ`, the coordinate slice
`s ↦ g (Function.update x j s)` has genuine `HasDerivAt` at `x j` with derivative
`KWA3StaticSlices.spatialCoordDeriv g x j`. -/
theorem hasDerivAt_update_spatialCoordDeriv
    (g : SpatialPoint → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (j : Fin 3) (x : SpatialPoint) :
    HasDerivAt (fun s : ℝ => g (Function.update x j s))
      (KWA3StaticSlices.spatialCoordDeriv g x j) (x j) := by
  rw [spatialCoordDeriv_eq_fderiv_single g hg j x]
  exact hasDerivAt_update_fderiv_single g hg j x

/-- If `g : SpatialPoint → ℝ` is `C^∞`, then `x ↦ KWA3StaticSlices.spatialCoordDeriv g x j`
is `C^∞`. -/
theorem contDiff_spatialCoordDeriv
    (g : SpatialPoint → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g) (j : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun x => KWA3StaticSlices.spatialCoordDeriv g x j) := by
  have heq : (fun x => KWA3StaticSlices.spatialCoordDeriv g x j) =
      (fun x => fderiv ℝ g x (Pi.single j (1 : ℝ))) :=
    funext (fun x => spatialCoordDeriv_eq_fderiv_single g hg j x)
  rw [heq]
  have hfderiv : ContDiff ℝ (∞ : WithTop ℕ∞) (fderiv ℝ g) :=
    hg.fderiv_right (m := (∞ : WithTop ℕ∞)) (by simp)
  exact hfderiv.clm_apply contDiff_const

/-- If `g : SpatialPoint → ℝ` is `C^∞` and compactly supported, then
`x ↦ KWA3StaticSlices.spatialCoordDeriv g x j` is compactly supported. -/
theorem hasCompactSupport_spatialCoordDeriv
    (g : SpatialPoint → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hgsupp : HasCompactSupport g) (j : Fin 3) :
    HasCompactSupport (fun x => KWA3StaticSlices.spatialCoordDeriv g x j) := by
  have heq : (fun x => KWA3StaticSlices.spatialCoordDeriv g x j) =
      (fun x => fderiv ℝ g x (Pi.single j (1 : ℝ))) :=
    funext (fun x => spatialCoordDeriv_eq_fderiv_single g hg j x)
  rw [heq]
  exact hgsupp.fderiv_apply ℝ (Pi.single j (1 : ℝ))

/-- For every smooth compactly supported source `f : SpatialPoint → ℝ` and every finite word
`w : List (Fin 3)`, `wordSource w f` is globally `C^∞` and compactly supported, and every next
coordinate slice `s ↦ wordSource w f (Function.update x j s)` has a genuine `HasDerivAt` at `x j`
with derivative `wordSource (j :: w) f x`. -/
theorem word_source_regular
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfsupp : HasCompactSupport f) (w : List (Fin 3)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (wordSource w f) ∧
    HasCompactSupport (wordSource w f) ∧
    ∀ (j : Fin 3) (x : SpatialPoint),
      HasDerivAt (fun s : ℝ => wordSource w f (Function.update x j s))
        (wordSource (j :: w) f x) (x j) := by
  have hcs : ContDiff ℝ (∞ : WithTop ℕ∞) (wordSource w f) ∧
      HasCompactSupport (wordSource w f) := by
    induction w with
    | nil => exact ⟨hf, hfsupp⟩
    | cons j w ih =>
        exact ⟨contDiff_spatialCoordDeriv (wordSource w f) ih.1 j,
          hasCompactSupport_spatialCoordDeriv (wordSource w f) ih.1 ih.2 j⟩
  refine ⟨hcs.1, hcs.2, fun j x => ?_⟩
  exact hasDerivAt_update_spatialCoordDeriv (wordSource w f) hcs.1 j x

/-- For every finite family `A : Finset (List (Fin 3))` of coordinate-derivative words, there is a
single nonnegative uniform bound `M ≥ 0` chosen before `delta`, `x`, and `w ∈ A` such that every
`w ∈ A` satisfies `|wordSource w f x| ≤ M` everywhere, both translated kernel products are
genuinely integrable at every `0 < delta ≤ epsilon` and `x`, and their integral difference is
bounded by `12 * (J / (2 * c)) * delta ^ 2 * M`. -/
theorem finite_word_source_values
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfsupp : HasCompactSupport f)
    (A : Finset (List (Fin 3))) :
    ∃ M : ℝ, 0 ≤ M ∧ (∀ w ∈ A, ∀ x : SpatialPoint, |wordSource w f x| ≤ M) ∧
    ∀ delta : ℝ, 0 < delta → delta ≤ epsilon →
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
        (KerRealRadialLaplacian1025.radialQ z)
    let G : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    ∀ w ∈ A, ∀ x : SpatialPoint,
      Integrable (fun z => F z * wordSource w f (x-z)) volume ∧
      Integrable (fun z => G z * wordSource w f (x-z)) volume ∧
      |(∫ z : SpatialPoint, F z * wordSource w f (x-z) ∂volume) -
        (∫ z : SpatialPoint, G z * wordSource w f (x-z) ∂volume)| ≤
          12 * (J / (2*c)) * delta^2 * M := by
  induction A using Finset.induction_on with
  | empty =>
      refine ⟨0, le_rfl, fun w hw => (Finset.not_mem_empty w hw).elim, fun delta _ _ => ?_⟩
      dsimp only
      intro w hw
      exact (Finset.not_mem_empty w hw).elim
  | @insert w₀ s hw₀ ih =>
      obtain ⟨Ms, hMs0, hMs_bd, hMs_pass⟩ := ih
      have hreg := word_source_regular f hf hfsupp w₀
      obtain ⟨M₀, hM0_0, hM0_bd, hM0_pass⟩ :=
        KerRealFixedSourceValuePassage1078.fixed_source_value_passage
          b hb hn hb0 hsupp c epsilon hc he (wordSource w₀ f) hreg.1 hreg.2.1
      refine ⟨max M₀ Ms, le_trans hM0_0 (le_max_left M₀ Ms), ?_, ?_⟩
      · intro w hw x
        rcases Finset.mem_insert.mp hw with rfl | hws
        · exact le_trans (hM0_bd x) (le_max_left M₀ Ms)
        · exact le_trans (hMs_bd w hws x) (le_max_right M₀ Ms)
      · intro delta hd hde
        dsimp only
        have hJ0 : 0 ≤ ∫ v in (0 : ℝ)..1, Real.sqrt v * b v :=
          KerRealRadialAverageTail1065.cumulative_mass_nonneg b hn 1 zero_le_one
        have hc2 : 0 ≤ 2 * c := by linarith
        have hJc : 0 ≤ (∫ v in (0 : ℝ)..1, Real.sqrt v * b v) / (2 * c) := div_nonneg hJ0 hc2
        have hd2 : 0 ≤ delta ^ 2 := sq_nonneg delta
        have hcoeff :
            0 ≤ 12 * ((∫ v in (0 : ℝ)..1, Real.sqrt v * b v) / (2 * c)) * delta ^ 2 := by
          positivity
        intro w hw x
        rcases Finset.mem_insert.mp hw with rfl | hws
        · have hx0 := hM0_pass delta hd hde x
          dsimp only at hx0
          refine ⟨hx0.1, hx0.2.1, le_trans hx0.2.2 ?_⟩
          exact mul_le_mul_of_nonneg_left (le_max_left M₀ Ms) hcoeff
        · have hxs := hMs_pass delta hd hde w hws x
          dsimp only at hxs
          refine ⟨hxs.1, hxs.2.1, le_trans hxs.2.2 ?_⟩
          exact mul_le_mul_of_nonneg_left (le_max_right M₀ Ms) hcoeff

/-- Uniform in `x : SpatialPoint` and `w ∈ A` small-`delta` value convergence for any finite family
`A : Finset (List (Fin 3))` of coordinate-derivative sources, choosing a single positive threshold
`d > 0` before `delta`, `x`, and `w`. -/
theorem finite_word_source_uniform
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfsupp : HasCompactSupport f)
    (A : Finset (List (Fin 3))) :
    ∀ tau : ℝ, 0 < tau →
    ∃ d : ℝ, 0 < d ∧ ∀ delta : ℝ, 0 < delta → delta ≤ epsilon → delta < d →
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
        (KerRealRadialLaplacian1025.radialQ z)
    let G : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    ∀ w ∈ A, ∀ x : SpatialPoint,
      |(∫ z : SpatialPoint, F z * wordSource w f (x-z) ∂volume) -
        (∫ z : SpatialPoint, G z * wordSource w f (x-z) ∂volume)| < tau := by
  intro tau htau
  induction A using Finset.induction_on with
  | empty =>
      refine ⟨1, one_pos, fun delta _ _ _ => ?_⟩
      dsimp only
      intro w hw
      exact (Finset.not_mem_empty w hw).elim
  | @insert w₀ s hw₀ ih =>
      obtain ⟨ds, hds_pos, hds_pass⟩ := ih
      have hreg := word_source_regular f hf hfsupp w₀
      obtain ⟨d₀, hd0_pos, hd0_pass⟩ :=
        KerRealFixedSourceValuePassage1078.fixed_source_values_uniform
          b hb hn hb0 hsupp c epsilon hc he (wordSource w₀ f) hreg.1 hreg.2.1 tau htau
      refine ⟨min d₀ ds, lt_min hd0_pos hds_pos, fun delta hd hde hdd => ?_⟩
      dsimp only
      intro w hw x
      rcases Finset.mem_insert.mp hw with rfl | hws
      · exact hd0_pass delta hd hde (lt_of_lt_of_le hdd (min_le_left d₀ ds)) x
      · exact hds_pass delta hd hde (lt_of_lt_of_le hdd (min_le_right d₀ ds)) w hws x

end KerRealDerivativeSourceValues1080
