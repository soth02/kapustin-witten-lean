import KerRealImports715
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Topology.Algebra.Support
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Concrete angular source objects. Source: Taubes 2008.09538, II.1.1--2,
II.2.5, II.2.9--13. Coordinates are (z1,z2,t)=(x,w,y). -/
set_option autoImplicit false
noncomputable section
namespace KWKerRealSourceBindCore717
open Set MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace ContDiff

/-- Euclidean spatial coordinates (x,w,y), C1-BRIDGE interpretation paragraph. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)
/-- The complete unit round sphere, used to extend upper-hemisphere sections by zero. -/
abbrev Sphere := Metric.sphere (0 : Space) 1
/-- The source angular base is open at the equator and includes its regular pole.
Taubes pp13--17; C1-BRIDGE angular-base paragraph. -/
noncomputable def upper : Set Sphere := {p | 0 < p.val 2}
abbrev Splus := {p : Sphere // p ∈ upper}
/-- Closed upper hemisphere: includes the equatorial limiting face, not the core domain. -/
noncomputable def closedUpper : Set Sphere := {p | 0 ≤ p.val 2}
/-- Taubes's t on R=1 (called tau here), C1-BRIDGE row CoreAngularBounds. -/
noncomputable def tau (p : Sphere) : ℝ := p.val 2
/-- Round surface area, with its Euclidean normalization, not probability area.
Mathlib's toSphere gives 3 times the volume of the radial cone in the unit ball.
Taubes II.2.9--13; C1-BRIDGE angular-base paragraph. -/
noncomputable def roundArea : Measure Sphere := (volume : Measure Space).toSphere
/-- Upper round area, represented on the whole sphere and restricted to t>0.
This avoids a second subtype measure while retaining the pole. -/
noncomputable def area : Measure Sphere := roundArea.restrict upper
/-- The real fibre in the orthonormal sigma basis of Taubes II.1.1, p10:
eight su(2) factors, with the sum of 24 coordinate squares, not the Pi sup norm. -/
abbrev V := EuclideanSpace ℝ (Fin 8 × Fin 3)

noncomputable def northVec : Space := EuclideanSpace.single 2 1
theorem northVec_norm : ‖northVec‖ = 1 := by
  simp [northVec, EuclideanSpace.norm_single]
noncomputable def north : Sphere := ⟨northVec, by
  simpa only [Metric.mem_sphere, dist_zero_right] using northVec_norm⟩
noncomputable def equatorVec : Space := EuclideanSpace.single 0 1
noncomputable def equator : Sphere := ⟨equatorVec, by
  simp [equatorVec, Metric.mem_sphere, EuclideanSpace.norm_single]⟩
noncomputable def south : Sphere := ⟨-northVec, by
  simpa only [Metric.mem_sphere, dist_zero_right, norm_neg] using northVec_norm⟩

theorem north_mem : north ∈ upper := by norm_num [upper, north, northVec]
theorem equator_not_mem : equator ∉ upper := by
  simp [upper, equator, equatorVec, show (2 : Fin 3) ≠ 0 by decide]
theorem equator_closed : equator ∈ closedUpper := by
  simp [closedUpper, equator, equatorVec, show (2 : Fin 3) ≠ 0 by decide]
theorem south_not_closed : south ∉ closedUpper := by
  norm_num [closedUpper, south, northVec]

theorem tau_north : tau north = 1 := by simp [tau, north, northVec]
theorem tau_equator : tau equator = 0 := by
  simp [tau, equator, equatorVec, show (2 : Fin 3) ≠ 0 by decide]
theorem continuous_tau : Continuous tau :=
  (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val
theorem upper_open : IsOpen upper := isOpen_lt continuous_const continuous_tau
theorem area_finite : IsFiniteMeasure area := by
  unfold area roundArea
  infer_instance

/-- Smooth sections on the sphere, in its extrinsic definition: restriction of
a globally smooth Euclidean function. The sphere is compact, so this is the
usual smooth class, not a choice of a chart excluding the pole. -/
noncomputable def SmoothSection (f : Sphere → V) : Prop :=
  ∃ F : Space → V, ContDiff ℝ ∞ F ∧ ∀ p : Sphere, F p.val = f p
/-- The source compact core, extended by zero on the lower sphere. Compactness
is required for the support in the OPEN upper hemisphere; no uniform epsilon
is fixed for all sections. Taubes p17 II.2.12--13; C1-BRIDGE CoreAngularBounds. -/
noncomputable def IsCore (f : Sphere → V) : Prop :=
  SmoothSection f ∧ HasCompactSupport f ∧ tsupport f ⊆ upper
abbrev Core := {f : Sphere → V // IsCore f}

/-- A named nonzero fibre vector: the first factor's sigma_3. -/
noncomputable def fibreWitness : V := EuclideanSpace.single (0, 2) 1
theorem fibreWitness_ne : fibreWitness ≠ 0 := by
  intro h
  have he := congrArg (fun v : V => v (0, 2)) h
  norm_num [fibreWitness] at he
theorem fibreWitness_norm : ‖fibreWitness‖ = 1 := by
  simp [fibreWitness, EuclideanSpace.norm_single]

/-- A bump in tau centered at the pole, equal to 1 near tau=1 and zero for
tau≤1/2. Its support includes the pole; it is not a punctured-pole chart. -/
noncomputable def poleBump : ContDiffBump (1 : ℝ) :=
  ⟨1/4, 1/2, by norm_num, by norm_num⟩
noncomputable def coreWitnessFun (p : Sphere) : V := poleBump (tau p) • fibreWitness

theorem coreWitness_smooth : SmoothSection coreWitnessFun := by
  refine ⟨fun q : Space => poleBump (q 2) • fibreWitness, ?_, ?_⟩
  · have hb : ContDiff ℝ ∞ (fun t : ℝ => poleBump t) := poleBump.contDiff
    have hc : ContDiff ℝ ∞ (fun q : Space => q 2) :=
      (show Space →L[ℝ] ℝ from EuclideanSpace.proj (2 : Fin 3)).contDiff
    exact (hb.comp hc).smul (contDiff_const (c := fibreWitness))
  · intro p; rfl

theorem coreWitness_support : tsupport coreWitnessFun ⊆ {p | (1/2 : ℝ) ≤ tau p} := by
  apply closure_minimal
  · intro p hp
    by_contra h
    have ht : tau p < 1/2 := lt_of_not_ge h
    have hz : poleBump (tau p) = 0 := poleBump.zero_of_le_dist (by
      rw [Real.dist_eq]
      rw [abs_of_nonpos (by linarith : tau p - 1 ≤ 0)]
      norm_num [poleBump]
      linarith)
    exact hp (by simp [coreWitnessFun, hz])
  · exact isClosed_le continuous_const continuous_tau

theorem coreWitness_isCore : IsCore coreWitnessFun := by
  refine ⟨coreWitness_smooth, HasCompactSupport.of_compactSpace _, ?_⟩
  intro p hp
  have h := coreWitness_support hp
  change (1/2 : ℝ) ≤ tau p at h
  change 0 < tau p
  linarith
noncomputable def coreWitness : Core := ⟨coreWitnessFun, coreWitness_isCore⟩
theorem coreWitness_at_north : coreWitness.val north = fibreWitness := by
  have hb : poleBump (1 : ℝ) = 1 := poleBump.one_of_mem_closedBall (by
    simp [poleBump, Metric.mem_closedBall])
  simp [coreWitness, coreWitnessFun, tau_north, hb]
theorem coreWitness_nonzero : coreWitness.val ≠ 0 := by
  intro h
  have hn := congrFun h north
  rw [coreWitness_at_north] at hn
  exact fibreWitness_ne hn
theorem coreWitness_at_equator : coreWitness.val equator = 0 := by
  have hb : poleBump (0 : ℝ) = 0 := poleBump.zero_of_le_dist (by
    norm_num [poleBump, Real.dist_eq])
  simp [coreWitness, coreWitnessFun, tau_equator, hb]

/-- A smooth but excluded section: it has nonzero equatorial trace. -/
noncomputable def constantSection (_ : Sphere) : V := fibreWitness
theorem constantSection_smooth : SmoothSection constantSection :=
  ⟨fun _ => fibreWitness, contDiff_const, fun _ => rfl⟩
theorem constantSection_not_core : ¬ IsCore constantSection := by
  intro h
  have he : equator ∈ Function.support constantSection := by
    exact fibreWitness_ne
  have ht : equator ∈ tsupport constantSection := subset_closure he
  exact equator_not_mem (h.2.2 ht)

/-- Taubes's commutator in the p10 orthonormal sigma basis is -2 times
the ordinary cross product. This sign differs from the project's bracket. -/
noncomputable def taubesBracket (a b : Space) : Space :=
  !₂[-2*(a 1*b 2-a 2*b 1), -2*(a 2*b 0-a 0*b 2), -2*(a 0*b 1-a 1*b 0)]
noncomputable def sigma (i : Fin 3) : Space := EuclideanSpace.single i 1
theorem bracket_sigma1_sigma2 : taubesBracket (sigma 0) (sigma 1) = -2 • sigma 2 := by
  ext i
  fin_cases i <;> norm_num [taubesBracket, sigma, Fin.ext_iff]
/-- On R=1, the m=2 denominator Q=x²+w²+(4/3)y² equals 1+tau²/3.
Taubes II.1.2 specialized by the C1-BRIDGE angular-base formula. -/
noncomputable def Q2 (p : Sphere) : ℝ := 1 + (tau p)^2/3
theorem Q2_pos (p : Sphere) : 0 < Q2 p := by
  unfold Q2; positivity
/-- Source connection one-form A-theta0=(x dw-w dx)sigma3/Q, at R=1.
This is in the original Bochner frame; no right-U conjugation occurs here. -/
noncomputable def connection (p : Sphere) (v : Space) : Space :=
  ((p.val 0 * v 1 - p.val 1 * v 0) / Q2 p) • sigma 2
/-- Orthogonal projection to the tangent plane of the unit sphere. -/
noncomputable def tangentProjection (p : Sphere) (v : Space) : Space :=
  v - ⟪p.val, v⟫_ℝ • p.val
/-- Diagonal adjoint action on the eight su(2) factors. -/
noncomputable def diagonalAd (a : Space) (v : V) : V :=
  (WithLp.equiv 2 ((Fin 8 × Fin 3) → ℝ)).symm
    (fun k => taubesBracket a ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
      (fun j => v (k.1, j))) k.2)
/-- Any smooth ambient extension of a core section. Its derivative below is
read ONLY after tangent projection; the normal derivative is never used. -/
noncomputable def ambientExtension (xi : Core) : Space → V :=
  Classical.choose xi.property.1
theorem ambientExtension_smooth (xi : Core) : ContDiff ℝ ∞ (ambientExtension xi) :=
  (Classical.choose_spec xi.property.1).1
theorem ambientExtension_restrict (xi : Core) (p : Sphere) :
    ambientExtension xi p.val = xi.val p :=
  (Classical.choose_spec xi.property.1).2 p
/-- The source covariant angular derivative evaluated on projected Cartesian
unit vectors. The sum of these three squared values is the intrinsic round
Hilbert-Schmidt square, not an operator norm or a coordinate sup norm.
Taubes II.2.9, C1-BRIDGE row CoreAngularBounds. -/
noncomputable def nablaS (xi : Core) (p : Sphere) (i : Fin 3) : V :=
  let v := tangentProjection p (sigma i)
  fderiv ℝ (ambientExtension xi) p.val v + diagonalAd (connection p v) (xi.val p)
/-- Covariant round energy on the actual angular core (Taubes II.2.9, p16). -/
noncomputable def energy2 (xi : Core) : ℝ :=
  ∫ p : Sphere, (∑ i : Fin 3, ‖nablaS xi p i‖^2) ∂area
/-- Round mass (Taubes II.2.10, p16). -/
noncomputable def mass2 (xi : Core) : ℝ := ∫ p : Sphere, ‖xi.val p‖^2 ∂area
/-- The source Hardy integral; division is scalar multiplication by tau inverse.
Taubes II.2.5, II.2.13, pp14,17. Equator is outside the integration domain. -/
noncomputable def hardy2 (xi : Core) : ℝ :=
  ∫ p : Sphere, ‖(tau p)⁻¹ • xi.val p‖^2 ∂area
theorem energy2_nonneg (xi : Core) : 0 ≤ energy2 xi := by
  apply integral_nonneg; intro p; exact Finset.sum_nonneg (fun i _ => sq_nonneg _)
theorem mass2_nonneg (xi : Core) : 0 ≤ mass2 xi := by
  apply integral_nonneg; intro p; exact sq_nonneg _
theorem hardy2_nonneg (xi : Core) : 0 ≤ hardy2 xi := by
  apply integral_nonneg; intro p; exact sq_nonneg _
/-- CLOSED literature-import proposition I-ANGULAR. This declaration binds
the schema to fixed source objects; it does not assert the proposition as an axiom.
Taubes p17 II.2.12--13; source-matching verdict recorded in SOURCE-BIND.md. -/
noncomputable def IAngular : Prop :=
  KWKerRealImports715.CoreAngularBounds energy2 mass2 hardy2

end KWKerRealSourceBindCore717
