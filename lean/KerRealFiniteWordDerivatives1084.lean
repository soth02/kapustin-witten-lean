import KerRealFiniteSourceDifferentiation1082
import KerRealDerivativeSourceValues1080
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open KerRealDerivativeSourceValues1080
open scoped ContDiff
namespace KerRealFiniteWordDerivatives1084

/-- One-step finite-scale convolution regularity and coordinate differentiation for the derivative
source `wordSource w f` along an arbitrary finite word `w : List (Fin 3)`, instantiated from
`KerRealDerivativeSourceValues1080.word_source_regular` and
`KerRealFiniteSourceDifferentiation1082`. -/
theorem finite_word_source_step
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfs : HasCompactSupport f) (w : List (Fin 3)) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
        (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
    let Uw : SpatialPoint → ℝ := fun x => ∫ z, F z * wordSource w f (x - z)
    ContDiff ℝ (∞ : WithTop ℕ∞) Uw ∧
    (∀ x : SpatialPoint,
      Integrable (fun z => F z * wordSource w f (x - z)) volume) ∧
    ∀ (j : Fin 3) (x : SpatialPoint),
      Integrable (fun z => F z * wordSource (j :: w) f (x - z)) volume ∧
      HasDerivAt (fun t : ℝ => Uw (Function.update x j t))
        (∫ z, F z * wordSource (j :: w) f (x - z)) (x j) ∧
      spatialCoordDeriv Uw x j = ∫ z, F z * wordSource (j :: w) f (x - z) := by
  dsimp only
  have hreg := word_source_regular f hf hfs w
  refine ⟨KerRealFiniteSourceDifferentiation1082.finite_source_smooth
      b hb hn hb0 hsupp c epsilon delta hc he hd hde (wordSource w f) hreg.1 hreg.2.1,
    fun x => (KerRealFiniteSourceDifferentiation1082.finite_source_hasFDerivAt
      b hb hn hb0 hsupp c epsilon delta hc he hd hde (wordSource w f) hreg.1 hreg.2.1 x).1,
    fun j x => KerRealFiniteSourceDifferentiation1082.finite_source_coord_derivative
      b hb hn hb0 hsupp c epsilon delta hc he hd hde (wordSource w f) hreg.1 hreg.2.1 x j⟩

/-- Length-one coordinate-word integral identity (`w = [j]`) for the finite-scale potential `U`,
together with genuine integrability and slice `HasDerivAt` at `w = []`. -/
theorem finite_length_one_identity
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfs : HasCompactSupport f) (j : Fin 3) (x : SpatialPoint) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
        (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
    let U : SpatialPoint → ℝ := fun x => ∫ z, F z * f (x - z)
    Integrable (fun z => F z * wordSource [j] f (x - z)) volume ∧
    HasDerivAt (fun t : ℝ => U (Function.update x j t))
      (∫ z, F z * wordSource [j] f (x - z)) (x j) ∧
    wordSource [j] U x = ∫ z, F z * wordSource [j] f (x - z) := by
  dsimp only
  exact (finite_word_source_step b hb hn hb0 hsupp c epsilon delta hc he hd hde f hf hfs []).2.2 j x

/-- Equality of total functions `wordSource w U = fun x => ∫ z, F z * wordSource w f (x - z)`
for every finite coordinate word `w : List (Fin 3)`, proved by induction on `w`. -/
theorem wordSource_finite_potential_eq
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfs : HasCompactSupport f) (w : List (Fin 3)) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
        (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
    let U : SpatialPoint → ℝ := fun x => ∫ z, F z * f (x - z)
    wordSource w U = fun x => ∫ z, F z * wordSource w f (x - z) := by
  dsimp only
  induction w with
  | nil => rfl
  | cons j w ih =>
      funext x
      rw [wordSource_cons, ih]
      exact ((finite_word_source_step
        b hb hn hb0 hsupp c epsilon delta hc he hd hde f hf hfs w).2.2 j x).2.2

theorem finite_word_identity
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfs : HasCompactSupport f) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
        (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
    let U : SpatialPoint → ℝ := fun x => ∫ z, F z * f (x - z)
    ∀ w : List (Fin 3),
      ContDiff ℝ (∞ : WithTop ℕ∞) (wordSource w U) ∧
      (∀ x : SpatialPoint,
        Integrable (fun z => F z * wordSource w f (x - z)) volume ∧
        wordSource w U x = ∫ z, F z * wordSource w f (x - z)) ∧
      ∀ (j : Fin 3) (x : SpatialPoint),
        HasDerivAt (fun t : ℝ => wordSource w U (Function.update x j t))
          (∫ z, F z * wordSource (j :: w) f (x - z)) (x j) := by
  dsimp only
  intro w
  have heq := wordSource_finite_potential_eq
    b hb hn hb0 hsupp c epsilon delta hc he hd hde f hf hfs w
  dsimp only at heq
  have hstep := finite_word_source_step
    b hb hn hb0 hsupp c epsilon delta hc he hd hde f hf hfs w
  dsimp only at hstep
  rw [heq]
  refine ⟨hstep.1, fun x => ⟨hstep.2.1 x, rfl⟩, fun j x => (hstep.2.2 j x).2.1⟩

end KerRealFiniteWordDerivatives1084
