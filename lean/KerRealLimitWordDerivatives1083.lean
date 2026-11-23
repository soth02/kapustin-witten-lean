import KerRealPotentialSourceSmoothness1079
import KerRealDerivativeSourceValues1080
set_option autoImplicit false
noncomputable section
open MeasureTheory KWA3StaticSlices
open KerRealDerivativeSourceValues1080
open scoped ContDiff
namespace KerRealLimitWordDerivatives1083

/-- Generic directional evaluation of `fderiv ℝ (fun y => ∫ z, G z * g (y - z)) x v`
for any locally integrable kernel `G : SpatialPoint → ℝ` and smooth compactly supported
source `g : SpatialPoint → ℝ`. -/
theorem locallyIntegrable_source_fderiv_apply
    (G : SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (g : SpatialPoint → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hgs : HasCompactSupport g) (x v : SpatialPoint) :
    fderiv ℝ (fun y : SpatialPoint => ∫ z, G z * g (y - z)) x v =
      ∫ z, G z * (fderiv ℝ g (x - z) v) := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [(KerRealPotentialSourceSmoothness1079.locallyIntegrable_source_hasFDerivAt
    G hGloc g hg hgs x).2.2.fderiv]
  exact KerRealPotentialSourceSmoothness1079.convolution_lsmul_precompR_apply G hGloc
    (fderiv ℝ g) (hgs.fderiv ℝ) (hg1.continuous_fderiv le_rfl) x v

/-- Evaluation of `fderiv ℝ (fun y => ∫ z, G z * g (y - z)) x` on the unit coordinate basis
vector `Pi.single j 1`, rewritten in terms of `spatialCoordDeriv g (x - z) j`. -/
theorem locallyIntegrable_source_fderiv_single
    (G : SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (g : SpatialPoint → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hgs : HasCompactSupport g) (j : Fin 3) (x : SpatialPoint) :
    fderiv ℝ (fun y : SpatialPoint => ∫ z, G z * g (y - z)) x (Pi.single j (1 : ℝ)) =
      ∫ z, G z * KWA3StaticSlices.spatialCoordDeriv g (x - z) j := by
  rw [locallyIntegrable_source_fderiv_apply G hGloc g hg hgs x (Pi.single j (1 : ℝ))]
  have hfun :
      (fun z : SpatialPoint => G z * (fderiv ℝ g (x - z) (Pi.single j (1 : ℝ)))) =
        (fun z : SpatialPoint => G z * KWA3StaticSlices.spatialCoordDeriv g (x - z) j) := by
    funext z
    rw [spatialCoordDeriv_eq_fderiv_single g hg j (x - z)]
  exact congrArg (fun k : SpatialPoint → ℝ => ∫ z, k z) hfun

/-- For any locally integrable kernel `G : SpatialPoint → ℝ` and smooth compactly supported
source `g : SpatialPoint → ℝ`, the coordinate slice
`t ↦ (fun y => ∫ z, G z * g (y - z)) (Function.update x j t)` has genuine derivative
`∫ z, G z * KWA3StaticSlices.spatialCoordDeriv g (x - z) j` at `x j`. -/
theorem locallyIntegrable_source_hasDerivAt_update
    (G : SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (g : SpatialPoint → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hgs : HasCompactSupport g) (j : Fin 3) (x : SpatialPoint) :
    HasDerivAt
      (fun t : ℝ => (fun y : SpatialPoint => ∫ z, G z * g (y - z)) (Function.update x j t))
      (∫ z, G z * KWA3StaticSlices.spatialCoordDeriv g (x - z) j)
      (x j) := by
  have hsmooth : ContDiff ℝ (∞ : WithTop ℕ∞) (fun y : SpatialPoint => ∫ z, G z * g (y - z)) :=
    KerRealPotentialSourceSmoothness1079.locallyIntegrable_source_smooth G hGloc g hg hgs
  rw [← locallyIntegrable_source_fderiv_single G hGloc g hg hgs j x]
  exact hasDerivAt_update_fderiv_single (fun y : SpatialPoint => ∫ z, G z * g (y - z)) hsmooth j x

/-- Pointwise one-step coordinate-derivative identity for the convolution of a locally
integrable kernel `G` with a smooth compactly supported source `g`. -/
theorem locallyIntegrable_source_spatialCoordDeriv_eq
    (G : SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (g : SpatialPoint → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hgs : HasCompactSupport g) (j : Fin 3) (x : SpatialPoint) :
    KWA3StaticSlices.spatialCoordDeriv (fun y : SpatialPoint => ∫ z, G z * g (y - z)) x j =
      ∫ z, G z * KWA3StaticSlices.spatialCoordDeriv g (x - z) j :=
  (locallyIntegrable_source_hasDerivAt_update G hGloc g hg hgs j x).deriv

/-- Length-one word identity for the convolution of a locally integrable kernel `G` with any
smooth compactly supported source `g : SpatialPoint → ℝ`. -/
theorem locallyIntegrable_wordSource_singleton_eq
    (G : SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (g : SpatialPoint → ℝ) (hg : ContDiff ℝ (∞ : WithTop ℕ∞) g)
    (hgs : HasCompactSupport g) (j : Fin 3) :
    wordSource [j] (fun y : SpatialPoint => ∫ z, G z * g (y - z)) =
      fun x : SpatialPoint => ∫ z, G z * wordSource [j] g (x - z) := by
  funext x
  exact locallyIntegrable_source_spatialCoordDeriv_eq G hGloc g hg hgs j x

/-- All-word total-function identity for the convolution of a locally integrable kernel `G`
with a smooth compactly supported source `f`: for every finite word `w : List (Fin 3)`,
`wordSource w (fun x => ∫ z, G z * f (x - z)) = fun x => ∫ z, G z * wordSource w f (x - z)`. -/
theorem locallyIntegrable_wordSource_convolution_eq
    (G : SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfs : HasCompactSupport f) (w : List (Fin 3)) :
    wordSource w (fun x : SpatialPoint => ∫ z, G z * f (x - z)) =
      fun x : SpatialPoint => ∫ z, G z * wordSource w f (x - z) := by
  induction w with
  | nil => rfl
  | cons j w ih =>
      have hreg := word_source_regular f hf hfs w
      change wordSource [j] (wordSource w (fun x : SpatialPoint => ∫ z, G z * f (x - z))) =
        fun x : SpatialPoint => ∫ z, G z * wordSource [j] (wordSource w f) (x - z)
      rw [ih]
      exact locallyIntegrable_wordSource_singleton_eq G hGloc (wordSource w f) hreg.1 hreg.2.1 j

/-- Generic all-word derivative identification for any locally integrable kernel `G` and smooth
compactly supported source `f`: for every finite word `w : List (Fin 3)`, `wordSource w V` is
globally `C^∞`, `z ↦ G z * wordSource w f (x - z)` is genuinely integrable with integral
`wordSource w V x`, and every next coordinate slice has genuine `HasDerivAt` at `x j` with
derivative `∫ z, G z * wordSource (j :: w) f (x - z)`. -/
theorem locallyIntegrable_limit_word_identity
    (G : SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfs : HasCompactSupport f) :
    let V : SpatialPoint → ℝ := fun x => ∫ z, G z * f (x - z)
    ∀ w : List (Fin 3),
      ContDiff ℝ (∞ : WithTop ℕ∞) (wordSource w V) ∧
      (∀ x : SpatialPoint,
        Integrable (fun z => G z * wordSource w f (x - z)) volume ∧
        wordSource w V x = ∫ z, G z * wordSource w f (x - z)) ∧
      ∀ (j : Fin 3) (x : SpatialPoint),
        HasDerivAt (fun t : ℝ => wordSource w V (Function.update x j t))
          (∫ z, G z * wordSource (j :: w) f (x - z)) (x j) := by
  intro V w
  have hreg := word_source_regular f hf hfs w
  have heq : wordSource w V = fun x : SpatialPoint => ∫ z, G z * wordSource w f (x - z) :=
    locallyIntegrable_wordSource_convolution_eq G hGloc f hf hfs w
  refine ⟨?_, ?_, ?_⟩
  · rw [heq]
    exact KerRealPotentialSourceSmoothness1079.locallyIntegrable_source_smooth G hGloc
      (wordSource w f) hreg.1 hreg.2.1
  · intro x
    refine ⟨?_, congrFun heq x⟩
    exact (KerRealPotentialSourceSmoothness1079.locallyIntegrable_source_hasFDerivAt G hGloc
      (wordSource w f) hreg.1 hreg.2.1 x).1
  · intro j x
    rw [heq]
    exact locallyIntegrable_source_hasDerivAt_update G hGloc (wordSource w f) hreg.1 hreg.2.1 j x

theorem limit_word_identity
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (hfs : HasCompactSupport f) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let G : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    let V : SpatialPoint → ℝ := fun x => ∫ z, G z * f (x - z)
    ∀ w : List (Fin 3),
      ContDiff ℝ (∞ : WithTop ℕ∞) (wordSource w V) ∧
      (∀ x : SpatialPoint,
        Integrable (fun z => G z * wordSource w f (x - z)) volume ∧
        wordSource w V x = ∫ z, G z * wordSource w f (x - z)) ∧
      ∀ (j : Fin 3) (x : SpatialPoint),
        HasDerivAt (fun t : ℝ => wordSource w V (Function.update x j t))
          (∫ z, G z * wordSource (j :: w) f (x - z)) (x j) :=
  locallyIntegrable_limit_word_identity _
    (KerRealPotentialSourceSmoothness1079.locallyIntegrable_limit_potential_G
      b hb hn hb0 hsupp c epsilon hc he)
    f hf hfs

theorem limit_word_error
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
      ∀ w ∈ A, ∀ x : SpatialPoint,
        Integrable (fun z => F z * wordSource w f (x - z)) volume ∧
        |(∫ z, F z * wordSource w f (x - z)) - wordSource w V x| ≤
          12 * (J / (2 * c)) * delta ^ 2 * M := by
  intro h J G V
  obtain ⟨M, hM0, hM_bd, hM_pass⟩ :=
    finite_word_source_values b hb hn hb0 hsupp c epsilon hc he f hf hfs A
  have hid := limit_word_identity b hb hn hb0 hsupp c epsilon hc he f hf hfs
  refine ⟨M, hM0, hM_bd, fun delta hd hde => ?_⟩
  intro F w hw x
  have hwx := hM_pass delta hd hde w hw x
  refine ⟨hwx.1, ?_⟩
  rw [((hid w).2.1 x).2]
  exact hwx.2.2

theorem limit_word_uniform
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
      ∀ w ∈ A, ∀ x : SpatialPoint,
        |(∫ z, F z * wordSource w f (x - z)) - wordSource w V x| < tau := by
  intro h J G V tau htau
  obtain ⟨d, hd0, hd_pass⟩ :=
    finite_word_source_uniform b hb hn hb0 hsupp c epsilon hc he f hf hfs A tau htau
  have hid := limit_word_identity b hb hn hb0 hsupp c epsilon hc he f hf hfs
  refine ⟨d, hd0, fun delta hd hde hdd => ?_⟩
  intro F w hw x
  rw [((hid w).2.1 x).2]
  exact hd_pass delta hd hde hdd w hw x

end KerRealLimitWordDerivatives1083
