import KerRealPotentialSourceSmoothness1079
import Mathlib.Analysis.Calculus.Deriv.Pi
set_option autoImplicit false
open MeasureTheory KWA3StaticSlices
open scoped ContDiff
noncomputable section
namespace KerRealFiniteSourceDifferentiation1082

/-- Genuine `Integrable` property of the finite-scale spatial difference potential `F` on
`SpatialPoint` with respect to `volume`, projected from the fifth conjunct of
`KerRealSpatialPotentialL1Passage1075.spatial_potential_l1_passage`. -/
theorem integrable_finite_potential_F
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
        (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
    Integrable F volume :=
  (KerRealSpatialPotentialL1Passage1075.spatial_potential_l1_passage
    b hb hn hb0 hsupp c epsilon delta hc he hd hde).2.2.2.2.1

/-- Local integrability `LocallyIntegrable F volume` of the finite-scale spatial potential `F`. -/
theorem locallyIntegrable_finite_potential_F
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
        (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
    LocallyIntegrable F volume :=
  (integrable_finite_potential_F b hb hn hb0 hsupp c epsilon delta hc he hd hde).locallyIntegrable

/-- Genuine 1D coordinate-slice derivative of any function `g : SpatialPoint → ℝ` with Fréchet
derivative `HasFDerivAt g L x`, obtained by chaining `HasFDerivAt.comp_hasDerivAt_of_eq` with
`hasDerivAt_update x j (x j)` and `Function.update_eq_self j x`. -/
theorem hasDerivAt_update_of_hasFDerivAt
    (g : SpatialPoint → ℝ) (L : SpatialPoint →L[ℝ] ℝ)
    (x : SpatialPoint) (j : Fin 3) (hg : HasFDerivAt g L x) :
    HasDerivAt (fun t : ℝ => g (Function.update x j t))
      (L (Pi.single (f := fun _ : Fin 3 => ℝ) j (1 : ℝ))) (x j) :=
  hg.comp_hasDerivAt_of_eq (x j) (hasDerivAt_update x j (x j))
    (Function.update_eq_self j x).symm

/-- Identification of the literal coordinate derivative `spatialCoordDeriv g x j` with
`L (Pi.single j 1)` whenever `HasFDerivAt g L x` holds. -/
theorem spatialCoordDeriv_eq_of_hasFDerivAt
    (g : SpatialPoint → ℝ) (L : SpatialPoint →L[ℝ] ℝ)
    (x : SpatialPoint) (j : Fin 3) (hg : HasFDerivAt g L x) :
    spatialCoordDeriv g x j = L (Pi.single (f := fun _ : Fin 3 => ℝ) j (1 : ℝ)) :=
  (hasDerivAt_update_of_hasFDerivAt g L x j hg).deriv

/-- For any `C^∞` function `f : SpatialPoint → ℝ`, the affine coordinate slice
`t ↦ f (Function.update w j t)` has genuine derivative `fderiv ℝ f w (Pi.single j 1)` at `w j`. -/
theorem hasDerivAt_update_of_infty
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (w : SpatialPoint) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => f (Function.update w j t))
      (fderiv ℝ f w (Pi.single (f := fun _ : Fin 3 => ℝ) j (1 : ℝ))) (w j) :=
  hasDerivAt_update_of_hasFDerivAt f (fderiv ℝ f w) w j
    (((KerRealPotentialSourceSmoothness1079.contDiff_one_of_infty f hf).differentiable
      le_rfl w).hasFDerivAt)

/-- For any `C^∞` function `f : SpatialPoint → ℝ`, the literal coordinate derivative
`spatialCoordDeriv f w j` equals `fderiv ℝ f w (Pi.single j 1)` at every `w` and `j`. -/
theorem spatialCoordDeriv_eq_fderiv_single
    (f : SpatialPoint → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (w : SpatialPoint) (j : Fin 3) :
    spatialCoordDeriv f w j =
      fderiv ℝ f w (Pi.single (f := fun _ : Fin 3 => ℝ) j (1 : ℝ)) :=
  (hasDerivAt_update_of_infty f hf w j).deriv

/-- Pointwise identity rewriting the coordinate-derivative integrand
`z ↦ G z * spatialCoordDeriv f (x - z) j` into evaluation of `fderiv ℝ f (x - z)` on `Pi.single j 1`. -/
theorem mul_spatialCoordDeriv_eq_mul_fderiv_single
    (G : SpatialPoint → ℝ) (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (x : SpatialPoint) (j : Fin 3) :
    (fun z : SpatialPoint => G z * spatialCoordDeriv f (x - z) j) =
      (fun z : SpatialPoint =>
        G z * (fderiv ℝ f (x - z) (Pi.single (f := fun _ : Fin 3 => ℝ) j (1 : ℝ)))) :=
  funext fun z => congrArg (fun y => G z * y)
    (spatialCoordDeriv_eq_fderiv_single f hf (x - z) j)

/-- Pointwise integrability of the directional derivative integrand
`z ↦ G z * (fderiv ℝ f (x - z) v)` obtained by composing `ContinuousLinearMap.apply ℝ ℝ v` with
the CLM integrability witness from `locallyIntegrable_source_hasFDerivAt`. -/
theorem locallyIntegrable_source_integrable_fderiv_apply
    (G : SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f)
    (x v : SpatialPoint) :
    Integrable (fun z => G z * (fderiv ℝ f (x - z) v)) volume :=
  (ContinuousLinearMap.apply ℝ ℝ v).integrable_comp
    (KerRealPotentialSourceSmoothness1079.locallyIntegrable_source_hasFDerivAt
      G hGloc f hf hfs x).2.1

/-- Genuine integrability of the coordinate-derivative integrand
`z ↦ G z * spatialCoordDeriv f (x - z) j` for any locally integrable kernel `G` and smooth
compactly supported source `f`. -/
theorem locallyIntegrable_source_integrable_coordDeriv
    (G : SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f)
    (x : SpatialPoint) (j : Fin 3) :
    Integrable (fun z => G z * spatialCoordDeriv f (x - z) j) volume := by
  rw [mul_spatialCoordDeriv_eq_mul_fderiv_single G f hf x j]
  exact locallyIntegrable_source_integrable_fderiv_apply G hGloc f hf hfs x
    (Pi.single (f := fun _ : Fin 3 => ℝ) j (1 : ℝ))

/-- Evaluation of the CLM derivative integral `∫ z, G z • fderiv ℝ f (x - z)` on `Pi.single j 1`
equals the scalar coordinate-derivative integral `∫ z, G z * spatialCoordDeriv f (x - z) j`. -/
theorem locallyIntegrable_source_integral_fderiv_single_eq_coordDeriv
    (G : SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f)
    (x : SpatialPoint) (j : Fin 3) :
    (∫ z, G z • fderiv ℝ f (x - z))
      (Pi.single (f := fun _ : Fin 3 => ℝ) j (1 : ℝ)) =
      ∫ z, G z * spatialCoordDeriv f (x - z) j := by
  rw [KerRealPotentialSourceSmoothness1079.convolution_lsmul_precompR_apply G hGloc
    (fderiv ℝ f) (hfs.fderiv ℝ)
    (KerRealPotentialSourceSmoothness1079.continuous_fderiv_of_infty f hf)
    x (Pi.single (f := fun _ : Fin 3 => ℝ) j (1 : ℝ)),
    ← mul_spatialCoordDeriv_eq_mul_fderiv_single G f hf x j]

/-- Genuine coordinate-slice `HasDerivAt` for `t ↦ (∫ z, G z * f (Function.update x j t - z))`
at `x j` for any locally integrable kernel `G` and smooth compactly supported source `f`. -/
theorem locallyIntegrable_source_hasDerivAt_update
    (G : SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f)
    (x : SpatialPoint) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => (fun y => ∫ z, G z * f (y - z)) (Function.update x j t))
      (∫ z, G z * spatialCoordDeriv f (x - z) j) (x j) := by
  rw [← locallyIntegrable_source_integral_fderiv_single_eq_coordDeriv G hGloc f hf hfs x j]
  exact hasDerivAt_update_of_hasFDerivAt
    (fun y => ∫ z, G z * f (y - z)) (∫ z, G z • fderiv ℝ f (x - z)) x j
    (KerRealPotentialSourceSmoothness1079.locallyIntegrable_source_hasFDerivAt
      G hGloc f hf hfs x).2.2

/-- Equality of `spatialCoordDeriv (fun y => ∫ z, G z * f (y - z)) x j` with the coordinate-derivative
integral `∫ z, G z * spatialCoordDeriv f (x - z) j`. -/
theorem locallyIntegrable_source_spatialCoordDeriv_eq
    (G : SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f)
    (x : SpatialPoint) (j : Fin 3) :
    spatialCoordDeriv (fun y => ∫ z, G z * f (y - z)) x j =
      ∫ z, G z * spatialCoordDeriv f (x - z) j :=
  (locallyIntegrable_source_hasDerivAt_update G hGloc f hf hfs x j).deriv

/-- Generic coordinate-derivative package for any locally integrable kernel `G` and smooth
compactly supported source `f`: at every `x : SpatialPoint` and `j : Fin 3`, the coordinate
derivative integrand is genuinely integrable, the affine update slice is genuinely differentiable
at `x j`, and `spatialCoordDeriv` equals the same integral. -/
theorem locallyIntegrable_source_coord_derivative
    (G : SpatialPoint → ℝ) (hGloc : LocallyIntegrable G volume)
    (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f) :
    ∀ (x : SpatialPoint) (j : Fin 3),
      Integrable (fun z => G z * spatialCoordDeriv f (x - z) j) volume ∧
      HasDerivAt (fun t : ℝ => (fun y => ∫ z, G z * f (y - z)) (Function.update x j t))
        (∫ z, G z * spatialCoordDeriv f (x - z) j) (x j) ∧
      spatialCoordDeriv (fun y => ∫ z, G z * f (y - z)) x j =
        ∫ z, G z * spatialCoordDeriv f (x - z) j :=
  fun x j =>
    ⟨locallyIntegrable_source_integrable_coordDeriv G hGloc f hf hfs x j,
      locallyIntegrable_source_hasDerivAt_update G hGloc f hf hfs x j,
      locallyIntegrable_source_spatialCoordDeriv_eq G hGloc f hf hfs x j⟩

theorem finite_source_smooth
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon)
    (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
        (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
    let U : SpatialPoint → ℝ := fun x => ∫ z, F z * f (x - z)
    ContDiff ℝ (∞ : WithTop ℕ∞) U :=
  KerRealPotentialSourceSmoothness1079.locallyIntegrable_source_smooth _
    (locallyIntegrable_finite_potential_F b hb hn hb0 hsupp c epsilon delta hc he hd hde) f hf hfs

theorem finite_source_hasFDerivAt
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon)
    (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
        (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
    let U : SpatialPoint → ℝ := fun x => ∫ z, F z * f (x - z)
    ∀ x : SpatialPoint,
      Integrable (fun z => F z * f (x - z)) volume ∧
      Integrable (fun z => F z • fderiv ℝ f (x - z)) volume ∧
      HasFDerivAt U (∫ z, F z • fderiv ℝ f (x - z)) x :=
  KerRealPotentialSourceSmoothness1079.locallyIntegrable_source_hasFDerivAt _
    (locallyIntegrable_finite_potential_F b hb hn hb0 hsupp c epsilon delta hc he hd hde) f hf hfs

theorem finite_source_coord_derivative
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon)
    (f : SpatialPoint → ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (hfs : HasCompactSupport f) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t)
        (epsilon ^ 2) (KerRealRadialLaplacian1025.radialQ z)
    let U : SpatialPoint → ℝ := fun x => ∫ z, F z * f (x - z)
    ∀ (x : SpatialPoint) (j : Fin 3),
      Integrable (fun z => F z * spatialCoordDeriv f (x - z) j) volume ∧
      HasDerivAt (fun t : ℝ => U (Function.update x j t))
        (∫ z, F z * spatialCoordDeriv f (x - z) j) (x j) ∧
      spatialCoordDeriv U x j =
        ∫ z, F z * spatialCoordDeriv f (x - z) j :=
  locallyIntegrable_source_coord_derivative _
    (locallyIntegrable_finite_potential_F b hb hn hb0 hsupp c epsilon delta hc he hd hde) f hf hfs

end KerRealFiniteSourceDifferentiation1082
