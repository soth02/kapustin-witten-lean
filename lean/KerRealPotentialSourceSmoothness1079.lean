import KerRealSpatialPotentialL1Passage1075
import Mathlib.Analysis.Convolution

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped ContDiff

namespace KerRealPotentialSourceSmoothness1079

/-- Order coercion identity in `ContDiff`: `(∞ : WithTop ℕ∞)` is the `WithTop` coercion of `(⊤ : ℕ∞)`. -/
theorem contDiff_infty_eq_coe_top :
    (∞ : WithTop ℕ∞) = ((⊤ : ℕ∞) : WithTop ℕ∞) :=
  rfl

/-- Genuine `Integrable` property of the limiting spatial potential `G` on `SpatialPoint` with
respect to `volume`, projected from `KerRealSpatialPotentialL1Passage1075.spatial_potential_l1_passage`
at the equal-scale specialization `delta = epsilon`. -/
theorem integrable_limit_potential_G
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let G : KWA3StaticSlices.SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    Integrable G volume :=
  (KerRealSpatialPotentialL1Passage1075.spatial_potential_l1_passage
    b hb hn hb0 hsupp c epsilon epsilon hc he he le_rfl).2.2.2.2.2.1

/-- Local integrability `LocallyIntegrable G volume` of the limiting spatial potential `G`. -/
theorem locallyIntegrable_limit_potential_G
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let G : KWA3StaticSlices.SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    LocallyIntegrable G volume :=
  (integrable_limit_potential_G b hb hn hb0 hsupp c epsilon hc he).locallyIntegrable

/-- The source potential integral `fun x => ∫ z, G z * f (x - z)` is definitionally equal to the
Mathlib right-factor convolution `convolution G f (ContinuousLinearMap.lsmul ℝ ℝ) volume`. -/
theorem source_potential_eq_convolution
    (G f : KWA3StaticSlices.SpatialPoint → ℝ) :
    (fun x : KWA3StaticSlices.SpatialPoint => ∫ z, G z * f (x - z)) =
      convolution G f (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
  rfl

/-- Pointwise identification of `(ContinuousLinearMap.lsmul ℝ ℝ).precompR SpatialPoint` with
scalar multiplication `a • A` in the continuous linear map space `SpatialPoint →L[ℝ] ℝ`. -/
theorem lsmul_precompR_eq_smul (a : ℝ)
    (A : KWA3StaticSlices.SpatialPoint →L[ℝ] ℝ) :
    ((ContinuousLinearMap.lsmul ℝ ℝ).precompR KWA3StaticSlices.SpatialPoint) a A = a • A := by
  ext v
  rfl

/-- Pointwise identification of the `lsmul.precompR` convolution with the Bochner integral
`∫ z, G z • g (x - z)` in `SpatialPoint →L[ℝ] ℝ`. -/
theorem convolution_lsmul_precompR_eq
    (G : KWA3StaticSlices.SpatialPoint → ℝ)
    (g : KWA3StaticSlices.SpatialPoint → KWA3StaticSlices.SpatialPoint →L[ℝ] ℝ)
    (x : KWA3StaticSlices.SpatialPoint) :
    convolution G g
      ((ContinuousLinearMap.lsmul ℝ ℝ).precompR KWA3StaticSlices.SpatialPoint) volume x =
      ∫ z, G z • g (x - z) := by
  have hfun :
      (fun z =>
        ((ContinuousLinearMap.lsmul ℝ ℝ).precompR KWA3StaticSlices.SpatialPoint)
          (G z) (g (x - z))) =
      (fun z => G z • g (x - z)) :=
    funext fun z => lsmul_precompR_eq_smul (G z) (g (x - z))
  exact congrArg (fun k => ∫ z, k z) hfun

/-- Directional evaluation of the `lsmul` derivative convolution via
`MeasureTheory.convolution_precompR_apply`. -/
theorem convolution_lsmul_precompR_apply
    (G : KWA3StaticSlices.SpatialPoint → ℝ) (hG : LocallyIntegrable G volume)
    (g : KWA3StaticSlices.SpatialPoint → KWA3StaticSlices.SpatialPoint →L[ℝ] ℝ)
    (hgs : HasCompactSupport g) (hgc : Continuous g)
    (x v : KWA3StaticSlices.SpatialPoint) :
    (∫ z, G z • g (x - z)) v = ∫ z, G z * (g (x - z) v) := by
  rw [← convolution_lsmul_precompR_eq]
  exact convolution_precompR_apply (ContinuousLinearMap.lsmul ℝ ℝ) hG hgs hgc x v

/-- Generic right-factor smooth convolution: for any locally integrable kernel
`G : SpatialPoint → ℝ` and smooth compactly supported source `f : SpatialPoint → ℝ`,
`x ↦ ∫ z, G z * f (x - z)` is `C^∞`. -/
theorem locallyIntegrable_source_smooth
    (G : KWA3StaticSlices.SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (f : KWA3StaticSlices.SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f) :
    ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun x : KWA3StaticSlices.SpatialPoint => ∫ z, G z * f (x - z)) :=
  hfs.contDiff_convolution_right (n := (⊤ : ℕ∞)) (ContinuousLinearMap.lsmul ℝ ℝ) hGloc hf

/-- Reduction from `C^∞` (`(∞ : WithTop ℕ∞)`) to `C^1` (`(1 : WithTop ℕ∞)`) on `SpatialPoint`. -/
theorem contDiff_one_of_infty
    (f : KWA3StaticSlices.SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    ContDiff ℝ 1 f :=
  hf.of_le (WithTop.coe_le_coe.mpr le_top)

/-- Continuity of `fderiv ℝ f` for any `C^∞` source `f : SpatialPoint → ℝ`. -/
theorem continuous_fderiv_of_infty
    (f : KWA3StaticSlices.SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) :
    Continuous (fderiv ℝ f) :=
  (contDiff_one_of_infty f hf).continuous_fderiv le_rfl

/-- Pointwise integrability of the source convolution value integrand `z ↦ G z * f (x - z)`
for any locally integrable kernel `G : SpatialPoint → ℝ` and smooth compactly supported `f`. -/
theorem locallyIntegrable_source_integrable_val
    (G : KWA3StaticSlices.SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (f : KWA3StaticSlices.SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f)
    (x : KWA3StaticSlices.SpatialPoint) :
    Integrable (fun z => G z * f (x - z)) volume :=
  (hfs.convolutionExists_right (ContinuousLinearMap.lsmul ℝ ℝ) hGloc hf.continuous x).integrable

/-- Pointwise integrability of the source convolution derivative integrand
`z ↦ G z • fderiv ℝ f (x - z)` for any locally integrable kernel `G : SpatialPoint → ℝ`
and smooth compactly supported `f`. -/
theorem locallyIntegrable_source_integrable_fderiv
    (G : KWA3StaticSlices.SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (f : KWA3StaticSlices.SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f)
    (x : KWA3StaticSlices.SpatialPoint) :
    Integrable (fun z => G z • fderiv ℝ f (x - z)) volume :=
  ((hfs.fderiv ℝ).convolutionExists_right
    (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] (KWA3StaticSlices.SpatialPoint →L[ℝ] ℝ) →L[ℝ]
        (KWA3StaticSlices.SpatialPoint →L[ℝ] ℝ))
    hGloc (continuous_fderiv_of_infty f hf) x).integrable

/-- Direct `HasCompactSupport.hasFDerivAt_convolution_right` specialization in `precompR` form. -/
theorem locallyIntegrable_source_hasFDerivAt_precompR
    (G : KWA3StaticSlices.SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (f : KWA3StaticSlices.SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f)
    (x : KWA3StaticSlices.SpatialPoint) :
    HasFDerivAt (convolution G f (ContinuousLinearMap.lsmul ℝ ℝ) volume)
      (convolution G (fderiv ℝ f)
        ((ContinuousLinearMap.lsmul ℝ ℝ).precompR KWA3StaticSlices.SpatialPoint) volume x)
      x :=
  hfs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hGloc
    (contDiff_one_of_infty f hf) x

/-- Pointwise Fréchet derivative `HasFDerivAt` of `y ↦ ∫ z, G z * f (y - z)` at `x : SpatialPoint`
with derivative integral `∫ z, G z • fderiv ℝ f (x - z)`. -/
theorem locallyIntegrable_source_hasFDerivAt_point
    (G : KWA3StaticSlices.SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (f : KWA3StaticSlices.SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f)
    (x : KWA3StaticSlices.SpatialPoint) :
    HasFDerivAt (fun y => ∫ z, G z * f (y - z)) (∫ z, G z • fderiv ℝ f (x - z)) x := by
  rw [source_potential_eq_convolution G f, ← convolution_lsmul_precompR_eq G (fderiv ℝ f) x]
  exact locallyIntegrable_source_hasFDerivAt_precompR G hGloc f hf hfs x

/-- Generic right-factor convolution derivative: for any locally integrable kernel
`G : SpatialPoint → ℝ` and smooth compactly supported source `f : SpatialPoint → ℝ`,
at every `x : SpatialPoint` both `z ↦ G z * f (x - z)` and `z ↦ G z • fderiv ℝ f (x - z)`
are genuinely `Integrable` for `volume`, and `x ↦ ∫ z, G z * f (x - z)` has Fréchet derivative
`∫ z, G z • fderiv ℝ f (x - z)` at `x`. -/
theorem locallyIntegrable_source_hasFDerivAt
    (G : KWA3StaticSlices.SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (f : KWA3StaticSlices.SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f) :
    ∀ x : KWA3StaticSlices.SpatialPoint,
      Integrable (fun z => G z * f (x - z)) volume ∧
      Integrable (fun z => G z • fderiv ℝ f (x - z)) volume ∧
      HasFDerivAt (fun y => ∫ z, G z * f (y - z)) (∫ z, G z • fderiv ℝ f (x - z)) x :=
  fun x =>
    ⟨locallyIntegrable_source_integrable_val G hGloc f hf hfs x,
      locallyIntegrable_source_integrable_fderiv G hGloc f hf hfs x,
      locallyIntegrable_source_hasFDerivAt_point G hGloc f hf hfs x⟩

/-- Smoothness (`ContDiff ℝ (∞ : WithTop ℕ∞)`) of the limiting source potential
`V x = ∫ z, G z * f (x - z)` for every fixed smooth compactly supported source `f`. -/
theorem limit_source_smooth
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (f : KWA3StaticSlices.SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let G : KWA3StaticSlices.SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    let V : KWA3StaticSlices.SpatialPoint → ℝ := fun x => ∫ z, G z * f (x - z)
    ContDiff ℝ (∞ : WithTop ℕ∞) V :=
  locallyIntegrable_source_smooth _
    (locallyIntegrable_limit_potential_G b hb hn hb0 hsupp c epsilon hc he) f hf hfs

/-- Genuine integrability of the value and Fréchet-derivative integrands at every `x : SpatialPoint`,
together with `HasFDerivAt V (∫ z, G z • fderiv ℝ f (x - z)) x` for the limiting source potential. -/
theorem limit_source_hasFDerivAt
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (f : KWA3StaticSlices.SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let G : KWA3StaticSlices.SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    let V : KWA3StaticSlices.SpatialPoint → ℝ := fun x => ∫ z, G z * f (x - z)
    ∀ x : KWA3StaticSlices.SpatialPoint,
      Integrable (fun z => G z * f (x - z)) volume ∧
      Integrable (fun z => G z • fderiv ℝ f (x - z)) volume ∧
      HasFDerivAt V (∫ z, G z • fderiv ℝ f (x - z)) x :=
  locallyIntegrable_source_hasFDerivAt _
    (locallyIntegrable_limit_potential_G b hb hn hb0 hsupp c epsilon hc he) f hf hfs

end KerRealPotentialSourceSmoothness1079

end
