import KerRealRadialClose719
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Normed.Group.Bounded

set_option autoImplicit false
noncomputable section
namespace KWKerRealISymmetryExt721
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWKerRealRadialClose719
open Set MeasureTheory Filter
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace

attribute [local instance] area_finite

/-- Polar source L2, in the unitary representation f(Rp) ↦ R f(Rp).
The unweighted product measure here therefore gives R² dR dS in physical values.
The source suppresses the fixed circle factor on p23, lines 30–36. -/
noncomputable def radialMeasure : Measure ℝ := volume.restrict (Ioi 0)
instance radialMeasure_sigmaFinite : SigmaFinite radialMeasure := by
  unfold radialMeasure
  infer_instance
noncomputable def sourceMeasure : Measure (ℝ × Sphere) := radialMeasure.prod area
abbrev SourceL2 := Lp V 2 sourceMeasure

noncomputable def polarRepresentative (f : RadialTest) (z : ℝ × Sphere) : V :=
  z.1 • f.val (z.1 • z.2.val)

theorem polarRepresentative_continuous (f : RadialTest) : Continuous (polarRepresentative f) :=
  continuous_fst.smul (f.property.1.continuous.comp
    (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)))

theorem polarRepresentative_compact (f : RadialTest) :
    HasCompactSupport (polarRepresentative f) := by
  obtain ⟨M, hM⟩ := f.property.2.1.isBounded.exists_norm_le
  apply ((isCompact_Icc : IsCompact (Icc (-M) M)).prod
    (isCompact_univ : IsCompact (univ : Set Sphere))).of_isClosed_subset
    (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_Icc.prod isClosed_univ)
  intro z hz
  have hf : f.val (z.1 • z.2.val) ≠ 0 := by
    intro he
    exact hz (by simp only [polarRepresentative, he, smul_zero])
  have hb := hM _ (subset_closure hf)
  have hn : ‖z.2.val‖ = 1 := mem_sphere_zero_iff_norm.mp z.2.property
  rw [norm_smul, Real.norm_eq_abs, hn, mul_one] at hb
  exact ⟨abs_le.mp hb, mem_univ _⟩

theorem polarRepresentative_memLp (f : RadialTest) :
    MemLp (polarRepresentative f) 2 sourceMeasure := by
  unfold sourceMeasure radialMeasure
  exact (polarRepresentative_continuous f).memLp_of_hasCompactSupport
    (polarRepresentative_compact f)

/-- Inclusion into the source L space, with square integrability proved. -/
noncomputable def sourceL2 (f : RadialTest) : SourceL2 :=
  (polarRepresentative_memLp f).toLp (polarRepresentative f)

noncomputable def sourceOmegaL2 (f : RadialTest) : SourceL2 := sourceL2 (OmegaTest f)

noncomputable def sourcePairing (f g : RadialTest) : ℝ :=
  ∫ z : ℝ × Sphere, z.1^2 * ⟪f.val (z.1 • z.2.val), g.val (z.1 • z.2.val)⟫_ℝ
    ∂sourceMeasure

theorem sourceL2_inner (f g : RadialTest) :
    ⟪sourceL2 f, sourceL2 g⟫_ℝ = sourcePairing f g := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(polarRepresentative_memLp f).coeFn_toLp,
    (polarRepresentative_memLp g).coeFn_toLp] with z hz hw
  rw [show (sourceL2 f) z = polarRepresentative f z from hz,
    show (sourceL2 g) z = polarRepresentative g z from hw]
  simp only [polarRepresentative, real_inner_smul_left, real_inner_smul_right, pow_two]
  ring

theorem sourcePairing_integrable (f g : RadialTest) :
    Integrable (fun z : ℝ × Sphere => z.1^2 *
      ⟪f.val (z.1 • z.2.val), g.val (z.1 • z.2.val)⟫_ℝ) sourceMeasure := by
  have hi := L2.integrable_inner (𝕜 := ℝ) (sourceL2 f) (sourceL2 g)
  apply hi.congr
  filter_upwards [(polarRepresentative_memLp f).coeFn_toLp,
    (polarRepresentative_memLp g).coeFn_toLp] with z hz hw
  rw [show (sourceL2 f) z = polarRepresentative f z from hz,
    show (sourceL2 g) z = polarRepresentative g z from hw]
  simp only [polarRepresentative, real_inner_smul_left, real_inner_smul_right, pow_two]
  ring

theorem sourcePairing_radial (f g : RadialTest) :
    sourcePairing f g = ∫ R : ℝ, R^2 *
      (∫ p : Sphere, ⟪f.val (R • p.val), g.val (R • p.val)⟫_ℝ ∂area) ∂radialMeasure := by
  unfold sourcePairing sourceMeasure
  rw [integral_prod _ (sourcePairing_integrable f g)]
  congr 1
  ext R
  exact integral_const_mul (R^2)
    (fun p : Sphere => ⟪f.val (R • p.val), g.val (R • p.val)⟫_ℝ)

/-- Fixed source-level literature proposition. No analytic truth is asserted. -/
noncomputable def ISymmetrySource : Prop :=
  KWKerRealImports715.OmegaSymmetric sourceL2 sourceOmegaL2

theorem ISymmetrySource_pairing_iff : ISymmetrySource ↔
    ∀ f g : RadialTest, sourcePairing (OmegaTest f) g = sourcePairing f (OmegaTest g) := by
  unfold ISymmetrySource KWKerRealImports715.OmegaSymmetric sourceOmegaL2
  simp only [sourceL2_inner]

theorem polarWitness_north : polarRepresentative radialTestWitness (1, north) = fibreWitness := by
  simpa only [polarRepresentative, one_smul] using radialWitness_at_north

theorem polarWitness_nonzero : polarRepresentative radialTestWitness ≠ 0 := by
  intro h
  have he := congrFun h (1, north)
  rw [polarWitness_north] at he
  exact fibreWitness_ne he

theorem source_boundary (f : RadialTest) : f.val 0 = 0 ∧ f.val equatorVec = 0 :=
  closed_tests_boundary f

theorem source_member_nonmember : IsRadialTest radialWitness ∧
    ¬ IsRadialTest (fun _ : Space => fibreWitness) :=
  ⟨radialWitness_isTest, constant_not_radialTest⟩

end KWKerRealISymmetryExt721
