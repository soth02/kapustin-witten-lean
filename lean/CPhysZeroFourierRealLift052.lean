import CPhysData
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Data.Complex.BigOperators

set_option autoImplicit false
open MeasureTheory
noncomputable section

namespace CPhysZeroFourierRealLift052
open KWCPhys363

/-- The literal real zero-mode integral, with the original radial and Fourier factors. -/
noncomputable def zeroProfileReal
    (v : KWA3StaticSlices.SliceCorrection) (t : ℝ) : P0 :=
  fun h k =>
    (Real.exp (t / 2) * fourierNormalization) *
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        mvReal (Uinv φ) (sourceValue v (spatialPoint (Real.exp t) h φ)) k

noncomputable def realPartProfile (g : P) : P0 := fun h k => (g h k).re

theorem mv_ofReal (B : Mat24) (a : R24) :
    mv B (fun k => (a k : ℂ)) = fun k => (mvReal B a k : ℂ) := by
  funext k
  simp [mv, mvReal]

theorem phase_zero (φ : ℝ) : phase 0 φ = 1 := by
  simp [phase]

/-- No integrability premise: integral_ofReal also covers totalized integrals. -/
theorem prof_zero_eq_real
    (v : KWA3StaticSlices.SliceCorrection) (t : ℝ) :
    prof v 0 t = realInclusion (zeroProfileReal v t) := by
  funext h k
  simp only [prof, neg_zero, phase_zero, one_mul, mv_ofReal,
    intervalIntegral.integral_ofReal, realInclusion, zeroProfileReal, Complex.ofReal_mul]

theorem reconstruction_zero_re (g : P) (h : Height) (φ : ℝ) (k : Fin 24) :
    (reconstruction 0 g h φ k).re =
      realReconstruction (realPartProfile g) h φ k := by
  simp [reconstruction, phase_zero, mv, realReconstruction, mvReal,
    realPartProfile, Complex.mul_re]

/-- Re uses the same Cartesian extension domain, trace at every height, and collar. -/
theorem realPart_domain (g : P) (hg : Dn 0 g) :
    D0r (realPartProfile g) := by
  rcases hg with ⟨⟨F, hF, htrace⟩, ε, hε, hcollar⟩
  constructor
  · refine ⟨fun z k => (F z k).re, ?_, ?_⟩
    · apply contDiffOn_pi.mpr
      intro k
      exact Complex.reCLM.contDiff.comp_contDiffOn ((contDiffOn_pi.mp hF) k)
    · intro h φ
      funext k
      change (F (spherePoint h φ) k).re = _
      rw [htrace h φ, reconstruction_zero_re]
  · refine ⟨ε, hε, ?_⟩
    intro h hh
    funext k
    change (g h k).re = 0
    rw [hcollar h hh]
    rfl

theorem realPart_realInclusion (g : P0) :
    realPartProfile (realInclusion g) = g := by
  funext h k
  rfl

theorem zeroProfileReal_domain
    (v : KWA3StaticSlices.SliceCorrection) (t : ℝ)
    (hDom : Dn 0 (prof v 0 t)) : D0r (zeroProfileReal v t) := by
  have hd := realPart_domain (prof v 0 t) hDom
  rw [prof_zero_eq_real, realPart_realInclusion] at hd
  exact hd

theorem zero_real_lift_of_membership
    (v : KWA3StaticSlices.SliceCorrection) (t : ℝ)
    (hDom : Dn 0 (prof v 0 t)) :
    ∃ g : P0, D0r g ∧ prof v 0 t = realInclusion g := by
  exact ⟨zeroProfileReal v t, zeroProfileReal_domain v t hDom, prof_zero_eq_real v t⟩

/-- Exactly the final RepId conjunct after fixing the literal c_phys fields. -/
theorem zero_real_lift_consumer
    (v : KWA3StaticSlices.SliceCorrection)
    (hD : ∀ n t, Dn n (prof v n t)) :
    ∀ t, ∃ g : c_phys.P0, c_phys.D0r g ∧ c_phys.prof v 0 t = c_phys.coe g := by
  intro t
  exact zero_real_lift_of_membership v t (hD 0 t)

end CPhysZeroFourierRealLift052
