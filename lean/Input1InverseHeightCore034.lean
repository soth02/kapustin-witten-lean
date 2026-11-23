import CoreDifferential717
set_option autoImplicit false
set_option relaxedAutoImplicit false
open KWKerRealSourceBindCore717 MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace ContDiff
noncomputable section
namespace Input1InverseHeightCore034

/-! IC034: realize the totalized inverse-height field `p ↦ (tau p)⁻¹ • xi p`
as an actual `Core` section.  Route: a compact `tsupport xi ⊆ upper` gives an
`xi`-dependent collar `δ > 0` with `δ ≤ tau` on `tsupport xi`; the smooth floor
`floorHeight (δ/2)` equals `t` for `t ≥ δ/2` and is `≥ δ/4` everywhere, so
`q ↦ (floorHeight (δ/2) (q 2))⁻¹` is a globally smooth scalar on `Space` equal to
the reciprocal height on the OPEN slab `{δ/2 < q 2}`, a neighbourhood of
`tsupport xi` (`Real.smoothTransition` comes through the supplier import chain:
`Mathlib.Analysis.Calculus.BumpFunction.InnerProduct`).  Multiplying the existing ambient
extension `ambientExtension xi` by it gives a smooth ambient extension whose
sphere trace is the inverse-height field at EVERY sphere point (equator and
both poles included): off `support xi` both sides vanish because `xi p = 0`,
never because the ambient extension vanishes.  No analytic import is used. -/

/-- Smooth positive floor of the height: `δ/2 + (t-δ/2)·S((t-δ/2)/(δ/2))`,
`S = Real.smoothTransition`.  Equal to `t` for `t ≥ δ`, to `δ/2` for `t ≤ δ/2`. -/
noncomputable def floorHeight (δ t : ℝ) : ℝ :=
  δ / 2 + (t - δ / 2) * Real.smoothTransition ((t - δ / 2) / (δ / 2))

theorem floorHeight_contDiff (δ : ℝ) : ContDiff ℝ ∞ (floorHeight δ) := by
  have hst : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hlin : ContDiff ℝ ∞ (fun t : ℝ => t - δ / 2) := contDiff_id.sub contDiff_const
  exact contDiff_const.add (hlin.mul (hst.comp (hlin.div_const _)))

theorem floorHeight_ge {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : δ / 2 ≤ floorHeight δ t := by
  unfold floorHeight
  by_cases ht : t ≤ δ / 2
  · rw [Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
    simp
  · have h1 : 0 ≤ t - δ / 2 := by linarith
    have h2 := mul_nonneg h1 (Real.smoothTransition.nonneg ((t - δ / 2) / (δ / 2)))
    linarith

theorem floorHeight_pos {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : 0 < floorHeight δ t :=
  lt_of_lt_of_le (by linarith) (floorHeight_ge hδ t)

theorem floorHeight_eq {δ : ℝ} (hδ : 0 < δ) {t : ℝ} (ht : δ ≤ t) :
    floorHeight δ t = t := by
  unfold floorHeight
  rw [Real.smoothTransition.one_of_one_le]
  · ring
  · rw [le_div_iff₀ (by linarith)]
    linarith

/-- The globally smooth reciprocal-height scalar on ambient space. -/
noncomputable def invHeight (δ : ℝ) (q : Space) : ℝ := (floorHeight δ (q 2))⁻¹

theorem invHeight_contDiff {δ : ℝ} (hδ : 0 < δ) : ContDiff ℝ ∞ (invHeight δ) := by
  have hc : ContDiff ℝ ∞ (fun q : Space => q 2) :=
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)).contDiff
  exact ((floorHeight_contDiff δ).comp hc).inv (fun q => (floorHeight_pos hδ _).ne')

theorem invHeight_eq {δ : ℝ} (hδ : 0 < δ) {p : Sphere} (hp : δ ≤ tau p) :
    invHeight δ p.val = (tau p)⁻¹ := by
  have h : floorHeight δ (p.val 2) = tau p := floorHeight_eq hδ hp
  unfold invHeight
  rw [h]

/-- The smooth scalar IS the reciprocal height on the open slab `{δ < q 2}`. -/
theorem invHeight_eqOn {δ : ℝ} (hδ : 0 < δ) :
    Set.EqOn (invHeight δ) (fun q : Space => (q 2)⁻¹) {q : Space | δ < q 2} := by
  intro q hq
  have h : floorHeight δ (q 2) = q 2 := floorHeight_eq hδ (le_of_lt hq)
  unfold invHeight
  rw [h]

theorem slab_isOpen (δ : ℝ) : IsOpen {q : Space | δ < q 2} :=
  isOpen_lt continuous_const
    (show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)).continuous

/-- The xi-dependent positive collar: compact `tsupport xi` inside open `upper`.
The empty-support (zero section) case takes `δ = 1` vacuously. -/
theorem core_collar (xi : Core) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ tsupport xi.val, δ ≤ tau p := by
  have hK : IsCompact (tsupport xi.val) := (isClosed_tsupport _).isCompact
  by_cases hne : (tsupport xi.val).Nonempty
  · obtain ⟨p0, hp0, hmin⟩ := hK.exists_isMinOn hne continuous_tau.continuousOn
    have hpos : 0 < tau p0 := xi.property.2.2 hp0
    exact ⟨tau p0, hpos, fun p hp => isMinOn_iff.mp hmin p hp⟩
  · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hne⟩

/-- The actual smooth ambient extension: smooth cutoff scalar times the
existing ambient extension of `xi`. -/
noncomputable def inverseHeightAmbient (δ : ℝ) (xi : Core) (q : Space) : V :=
  invHeight δ q • ambientExtension xi q

theorem inverseHeightAmbient_contDiff {δ : ℝ} (hδ : 0 < δ) (xi : Core) :
    ContDiff ℝ ∞ (inverseHeightAmbient δ xi) :=
  (invHeight_contDiff hδ).smul (ambientExtension_smooth xi)

/-- Sphere trace at EVERY sphere point, given the collar. -/
theorem inverseHeightAmbient_trace {δ : ℝ} (hδ : 0 < δ) (xi : Core)
    (hcol : ∀ p ∈ tsupport xi.val, δ ≤ tau p) (p : Sphere) :
    inverseHeightAmbient δ xi p.val = (tau p)⁻¹ • xi.val p := by
  unfold inverseHeightAmbient
  rw [ambientExtension_restrict]
  by_cases hp : xi.val p = 0
  · rw [hp, smul_zero, smul_zero]
  · have hs : p ∈ tsupport xi.val := subset_tsupport _ hp
    rw [invHeight_eq hδ (hcol p hs)]

/-- The collar slab `{δ/2 < q 2}` is an open neighbourhood of `tsupport xi`
(as a subset of ambient space), on which the cutoff scalar is `1/height`. -/
theorem tsupport_subset_slab {δ : ℝ} (hδ : 0 < δ) (xi : Core)
    (hcol : ∀ p ∈ tsupport xi.val, δ ≤ tau p) :
    Subtype.val '' tsupport xi.val ⊆ {q : Space | δ / 2 < q 2} := by
  rintro _ ⟨p, hp, rfl⟩
  have h := hcol p hp
  change δ / 2 < tau p
  linarith

/-- Support of the inverse-height field lies in `tsupport xi`. -/
theorem inverseHeight_tsupport (xi : Core) :
    tsupport (fun p : Sphere => (tau p)⁻¹ • xi.val p) ⊆ tsupport xi.val :=
  tsupport_smul_subset_right _ _

theorem inverseHeight_isCore (xi : Core) :
    IsCore (fun p : Sphere => (tau p)⁻¹ • xi.val p) := by
  obtain ⟨δ, hδ, hcol⟩ := core_collar xi
  have hδ2 : 0 < δ / 2 := by linarith
  have hcol2 : ∀ p ∈ tsupport xi.val, δ / 2 ≤ tau p := fun p hp => by
    have h := hcol p hp
    linarith
  refine ⟨⟨inverseHeightAmbient (δ / 2) xi, inverseHeightAmbient_contDiff hδ2 xi,
    inverseHeightAmbient_trace hδ2 xi hcol2⟩, HasCompactSupport.of_compactSpace _, ?_⟩
  exact (inverseHeight_tsupport xi).trans xi.property.2.2

/-- The sphere trace of the ambient product itself has support in `tsupport xi`
(no vanishing of `ambientExtension xi` off the sphere is assumed or used). -/
theorem inverseHeightAmbient_trace_tsupport {δ : ℝ} (hδ : 0 < δ) (xi : Core)
    (hcol : ∀ p ∈ tsupport xi.val, δ ≤ tau p) :
    tsupport (fun p : Sphere => inverseHeightAmbient δ xi p.val) ⊆ tsupport xi.val := by
  have h : (fun p : Sphere => inverseHeightAmbient δ xi p.val) =
      (fun p : Sphere => (tau p)⁻¹ • xi.val p) :=
    funext (inverseHeightAmbient_trace hδ xi hcol)
  rw [h]
  exact inverseHeight_tsupport xi

/-- IC034 primary event. -/
theorem inverse_height_core (xi : Core) :
    ∃ eta : Core, ∀ p : Sphere, eta.val p = (tau p)⁻¹ • xi.val p :=
  ⟨⟨fun p => (tau p)⁻¹ • xi.val p, inverseHeight_isCore xi⟩, fun _ => rfl⟩

end Input1InverseHeightCore034
