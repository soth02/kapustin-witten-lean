import FermiSourceNorm
import FermiConnectionJets

/-! Actual derivatives of the normalized Fermi rotation. The literal profile,
its derivatives, and the positive square root supply all regularity and rates.
The curvature denominator is needed only to rewrite the time rates as H*c.
No physical-coordinate chain rule or prescribed rotation jets are assumed. -/
noncomputable section
namespace KWTargetFermiRotationDerivatives
open KWTargetApproximation KWTargetPerturbation
open KWTargetFermiSourceNorm KWTargetFermiCurvature KWTargetFermiCoreGeometry
open KWStaticKWDerivatives (HasCoordDeriv coordDeriv slice)
open scoped ContDiff

/-- Projection onto reference time, as an actual continuous linear map. -/
def timeProjection : Point →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 4)

private theorem slope_has_deriv (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (t : ℝ) : HasDerivAt (slope d s j) (slopeDerivative d s j t) t := by
  have hf := (hd.2.2.2.2.2.1 j).1
  have hdf := (contDiff_infty_iff_deriv.mp hf).2
  exact ((hdf.differentiable (WithTop.coe_le_coe.mpr le_top) t).hasDerivAt).const_mul (s j)

private theorem alpha_has_deriv (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (t : ℝ) :
    HasDerivAt (alpha d s j)
      (slope d s j t*slopeDerivative d s j t/alpha d s j t) t := by
  have hu := slope_has_deriv d hd s j t
  have hh := ((hu.pow 2).const_add 1).sqrt (by positivity : 1+(slope d s j t)^2≠0)
  convert hh using 1
  dsimp [alpha,KWTargetFermiCoreGeometry.slope]
  ring

private theorem time_rates (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0) :
    HasDerivAt (fun t => (alpha d s j t)⁻¹)
      (-factor d s j p*coefficient d s j p*sine d s j p) (p 0) ∧
    HasDerivAt (fun t => slope d s j t/alpha d s j t)
      (factor d s j p*coefficient d s j p*cosine d s j p) (p 0) := by
  have hu := slope_has_deriv d hd s j (p 0)
  have ha := alpha_has_deriv d hd s j (p 0)
  have han : alpha d s j (p 0)≠0 := by unfold alpha; positivity
  have hsq : (alpha d s j (p 0))^2=1+(slope d s j (p 0))^2 :=
    Real.sq_sqrt (by positivity)
  have hfactor : factor d s j p*coefficient d s j p=
      alpha d s j (p 0)*curvature d s j (p 0) := by
    dsimp [factor,tangentFactor,boundaryPoint,coefficient]
    field_simp [hn]
    ring
  constructor
  · convert ha.inv han using 1
    rw [neg_mul, hfactor]
    dsimp [sine,curvature]
    field_simp
    ring
  · convert hu.div ha han using 1
    rw [hfactor]
    dsimp [cosine,curvature]
    field_simp
    linear_combination -(alpha d s j (p 0))^4*(slopeDerivative d s j (p 0))*hsq

/-- The actual rotation components are globally smooth in reference space,
without a curvature-denominator or half-space restriction. -/
theorem rotation_smooth (d : Data) (hd : ValidData d) (s : Amplitude) (j : Fin 2) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (cosine d s j) ∧
    ContDiff ℝ (∞ : WithTop ℕ∞) (sine d s j) := by
  have hf := (contDiff_infty_iff_deriv.mp (hd.2.2.2.2.2.1 j).1).2
  have hu : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Point => slope d s j (p 0)) :=
    contDiff_const.mul (hf.comp (contDiff_apply ℝ ℝ 0))
  have ha : ContDiff ℝ (∞ : WithTop ℕ∞) (fun p : Point => alpha d s j (p 0)) :=
    (contDiff_const.add (hu.pow 2)).sqrt (fun p => by positivity)
  have han (p : Point) : alpha d s j (p 0)≠0 := by unfold alpha; positivity
  exact ⟨ha.inv han,hu.div ha han⟩

/-- Full Frechet derivatives, ready to compose with a genuine inverse chart.
The projection is reference time; physical time is not substituted for it. -/
theorem rotation_has_fderiv (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0) :
    HasFDerivAt (cosine d s j)
      ((-factor d s j p*coefficient d s j p*sine d s j p) • timeProjection) p ∧
    HasFDerivAt (sine d s j)
      ((factor d s j p*coefficient d s j p*cosine d s j p) • timeProjection) p := by
  obtain ⟨hv,hb⟩ := time_rates d hd s j p hn
  exact ⟨hv.comp_hasFDerivAt (f := fun q : Point => q 0) p timeProjection.hasFDerivAt,
    hb.comp_hasFDerivAt (f := fun q : Point => q 0) p timeProjection.hasFDerivAt⟩

/-- Classical coordinate derivatives of both actual rotation components. -/
theorem rotation_has_coord_derivatives (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0) (axis : Fin 4) :
    HasCoordDeriv (cosine d s j) p axis
      (if axis=0 then -factor d s j p*coefficient d s j p*sine d s j p else 0) ∧
    HasCoordDeriv (sine d s j) p axis
      (if axis=0 then factor d s j p*coefficient d s j p*cosine d s j p else 0) := by
  obtain ⟨hv,hb⟩ := time_rates d hd s j p hn
  fin_cases axis
  · constructor
    · simpa [HasCoordDeriv,slice,cosine] using hv
    · simpa [HasCoordDeriv,slice,sine] using hb
  · constructor
    · change HasDerivAt (fun _ : ℝ => cosine d s j p) 0 (p 1)
      exact hasDerivAt_const _ _
    · change HasDerivAt (fun _ : ℝ => sine d s j p) 0 (p 1)
      exact hasDerivAt_const _ _
  · constructor
    · change HasDerivAt (fun _ : ℝ => cosine d s j p) 0 (p 2)
      exact hasDerivAt_const _ _
    · change HasDerivAt (fun _ : ℝ => sine d s j p) 0 (p 2)
      exact hasDerivAt_const _ _
  · constructor
    · change HasDerivAt (fun _ : ℝ => cosine d s j p) 0 (p 3)
      exact hasDerivAt_const _ _
    · change HasDerivAt (fun _ : ℝ => sine d s j p) 0 (p 3)
      exact hasDerivAt_const _ _

/-- Canonical total derivatives agree with the proved classical rates. -/
theorem rotation_coord_derivatives (d : Data) (hd : ValidData d) (s : Amplitude)
    (j : Fin 2) (p : Point) (hn : 1-curvature d s j (p 0)*p 2≠0) (axis : Fin 4) :
    coordDeriv (cosine d s j) p axis=
      (if axis=0 then -factor d s j p*coefficient d s j p*sine d s j p else 0) ∧
    coordDeriv (sine d s j) p axis=
      (if axis=0 then factor d s j p*coefficient d s j p*cosine d s j p else 0) := by
  obtain ⟨hv,hb⟩ := rotation_has_coord_derivatives d hd s j p hn axis
  exact ⟨hv.deriv,hb.deriv⟩

end KWTargetFermiRotationDerivatives
