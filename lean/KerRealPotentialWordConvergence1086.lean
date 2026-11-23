import KerRealFiniteWordDerivatives1084
import KerRealLimitWordDerivatives1083
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open KerRealDerivativeSourceValues1080
open scoped ContDiff
namespace KerRealPotentialWordConvergence1086

/-- Pointwise evaluation of `KerRealFiniteWordDerivatives1084.wordSource_finite_potential_eq`
at any finite coordinate word `w : List (Fin 3)` and point `x : SpatialPoint`, identifying the
actual finite-scale potential derivative `wordSource w U x` with the translated derivative-source
integral `∫ z, F z * wordSource w f (x - z)`. -/
theorem wordSource_finite_potential_apply
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfs : HasCompactSupport f) (w : List (Fin 3)) (x : SpatialPoint) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
        (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
    let U : SpatialPoint → ℝ := fun x => ∫ z, F z * f (x - z)
    wordSource w U x = ∫ z, F z * wordSource w f (x - z) := by
  dsimp only
  exact congrFun
    (KerRealFiniteWordDerivatives1084.wordSource_finite_potential_eq
      b hb hn hb0 hsupp c epsilon delta hc he hd hde f hf hfs w)
    x

/-- First-discriminator check: specialization of `wordSource_finite_potential_eq` at the empty word
`w = []` and length-one coordinate word `w = [0]`, matching the literal finite-integral term on the
left-hand side of `KerRealLimitWordDerivatives1083.limit_word_error` and `limit_word_uniform`. -/
theorem wordSource_finite_potential_nil_and_zero
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfs : HasCompactSupport f) (x : SpatialPoint) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
        (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
    let U : SpatialPoint → ℝ := fun x => ∫ z, F z * f (x - z)
    wordSource [] U x = (∫ z, F z * wordSource [] f (x - z)) ∧
    wordSource [(0 : Fin 3)] U x = ∫ z, F z * wordSource [(0 : Fin 3)] f (x - z) := by
  dsimp only
  exact ⟨wordSource_finite_potential_apply b hb hn hb0 hsupp c epsilon delta hc he hd hde f hf hfs [] x,
    wordSource_finite_potential_apply b hb hn hb0 hsupp c epsilon delta hc he hd hde f hf hfs [(0 : Fin 3)] x⟩

theorem finite_limit_word_error
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfs : HasCompactSupport f) (A : Finset (List (Fin 3))) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let G : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    let V : SpatialPoint → ℝ := fun x => ∫ z, G z * f (x - z)
    ∃ M : ℝ, 0 ≤ M ∧ (∀ w ∈ A, ∀ x : SpatialPoint, |wordSource w f x| ≤ M) ∧
      ∀ delta : ℝ, 0 < delta → delta ≤ epsilon →
      let F : SpatialPoint → ℝ := fun z =>
        KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
          (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
      let U : SpatialPoint → ℝ := fun x => ∫ z, F z * f (x - z)
      ∀ w ∈ A, ∀ x : SpatialPoint,
        Integrable (fun z => F z * wordSource w f (x - z)) volume ∧
        |wordSource w U x - wordSource w V x| ≤
          12 * (J / (2 * c)) * delta ^ 2 * M := by
  intro h J G V
  obtain ⟨M, hM0, hM_bd, hM_err⟩ :=
    KerRealLimitWordDerivatives1083.limit_word_error
      b hb hn hb0 hsupp c epsilon hc he f hf hfs A
  refine ⟨M, hM0, hM_bd, fun delta hd hde => ?_⟩
  intro F U w hw x
  have hwx := hM_err delta hd hde w hw x
  refine ⟨hwx.1, ?_⟩
  have heq : wordSource w U x = ∫ z, F z * wordSource w f (x - z) :=
    wordSource_finite_potential_apply b hb hn hb0 hsupp c epsilon delta hc he hd hde f hf hfs w x
  rw [heq]
  exact hwx.2

theorem finite_limit_word_uniform
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfs : HasCompactSupport f) (A : Finset (List (Fin 3))) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let G : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    let V : SpatialPoint → ℝ := fun x => ∫ z, G z * f (x - z)
    ∀ tau : ℝ, 0 < tau → ∃ d : ℝ, 0 < d ∧
      ∀ delta : ℝ, 0 < delta → delta ≤ epsilon → delta < d →
      let F : SpatialPoint → ℝ := fun z =>
        KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
          (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
      let U : SpatialPoint → ℝ := fun x => ∫ z, F z * f (x - z)
      ∀ w ∈ A, ∀ x : SpatialPoint,
        |wordSource w U x - wordSource w V x| < tau := by
  intro h J G V tau htau
  obtain ⟨d, hd0, hd_unif⟩ :=
    KerRealLimitWordDerivatives1083.limit_word_uniform
      b hb hn hb0 hsupp c epsilon hc he f hf hfs A tau htau
  refine ⟨d, hd0, fun delta hd hde hdd => ?_⟩
  intro F U w hw x
  have heq : wordSource w U x = ∫ z, F z * wordSource w f (x - z) :=
    wordSource_finite_potential_apply b hb hn hb0 hsupp c epsilon delta hc he hd hde f hf hfs w x
  rw [heq]
  exact hd_unif delta hd hde hdd w hw x

end KerRealPotentialWordConvergence1086
