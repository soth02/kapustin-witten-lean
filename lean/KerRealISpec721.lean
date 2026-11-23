import ISpecIntertwine721
import ISpecCompletion721
import RadialAngularValues719

set_option autoImplicit false
noncomputable section
namespace KWKerRealISpec721
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWKerRealRadialClose719

/-- S1, exported with its represented output-domain bridge. This has no
analytic premise and does not assert a completed-domain spectral theorem. -/
theorem typed_slice_Omega (R : ℝ) (hR : 0 < R) (psi : RadialTest) :
    (sliceCore R hR (OmegaTest psi)).val = Omega (sliceCore R hR psi) ∧
      IsCore (Omega (sliceCore R hR psi)) :=
  ⟨slice_Omega R hR psi, Omega_slice_isCore R hR psi⟩

theorem slice_Omega_equator (R : ℝ) (hR : 0 < R) (psi : RadialTest) :
    Omega (sliceCore R hR psi) equator = 0 := by
  rw [← slice_Omega R hR psi]
  exact sliceCore_equator R hR (OmegaTest psi)

theorem slice_Omega_witness :
    Omega (sliceCore 1 (by norm_num) radialTestWitness) north = (2 : ℝ) • fibreWitness := by
  rw [← slice_Omega 1 (by norm_num) radialTestWitness]
  change OmegaRadial2 radialWitness (1 • north.val) = _
  simpa only [one_smul] using OmegaRadial_witness_north

/-- Semantic coefficient-zero control at an actual nonzero compact test. -/
theorem zero_angular_mutant_false :
    ¬ ∀ (R : ℝ) (hR : 0 < R) (psi : RadialTest),
      (0 : Sphere → V) = Omega (sliceCore R hR psi) := by
  intro h
  have hn := congrFun (h 1 (by norm_num) radialTestWitness) north
  rw [slice_Omega_witness] at hn
  have hz : (2 : ℝ) • fibreWitness = 0 := hn.symm
  exact fibreWitness_ne ((smul_eq_zero.mp hz).resolve_left (by norm_num))

theorem slice_constant_rejected (R : ℝ) :
    ¬ IsCore (radialSlice R (fun _ : Space => fibreWitness)) :=
  radialSlice_constant_not_core R

end KWKerRealISpec721
