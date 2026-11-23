import Input1WeakAngular042
import Input1CoreConsumer1538
import Input1SourceFixedTestPairing009
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWISpecSourceCompletion735 MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

namespace Input1IntegralWeak1540

def LocalSq (f0 : Sphere → V) : Prop :=
  ∀ K : Set Sphere, IsCompact K → K ⊆ upper →
    IntegrableOn (fun p => ‖f0 p‖ ^ 2) K area

def WeakOmega (f0 : Sphere → V) (lambda : ℝ) : Prop :=
  ∀ eta : Core,
    (∫ p : Sphere, ⟪f0 p, Omega eta p⟫_ℝ ∂area) =
      lambda * (∫ p : Sphere, ⟪f0 p, eta.val p⟫_ℝ ∂area)

def CoreSymmetry : Prop :=
  ∀ xi eta : Core,
    ⟪omegaL2 xi, coreL2 eta⟫_ℝ = ⟪coreL2 xi, omegaL2 eta⟫_ℝ

def CompletedTesting : Prop :=
  ∀ (z : SourceHS735) (eta : Core),
    ⟪sourceOmega735 z, coreL2 eta⟫_ℝ =
      ⟪sourceInclusion735 z, omegaL2 eta⟫_ℝ

def EigenTesting : Prop :=
  ∀ (z : SourceHS735) (lambda : ℝ),
    sourceOmega735 z = lambda • sourceInclusion735 z →
    ∀ eta : Core,
      ⟪sourceInclusion735 z, omegaL2 eta⟫_ℝ =
        lambda * ⟪sourceInclusion735 z, coreL2 eta⟫_ℝ

def IntegralEigenTesting : Prop :=
  ∀ (z : SourceHS735) (lambda : ℝ),
    sourceOmega735 z = lambda • sourceInclusion735 z →
    ∃ f0 : Sphere → V, Measurable f0 ∧
      ∃ hf : MemLp f0 2 area,
        hf.toLp f0 = sourceInclusion735 z ∧
        LocalSq f0 ∧ WeakOmega f0 lambda ∧
        (∀ eta : Core,
          Integrable (fun p => ⟪f0 p, Omega eta p⟫_ℝ) area ∧
          Integrable (fun p => ⟪f0 p, eta.val p⟫_ℝ) area)

def Delivery : Prop :=
  CoreSymmetry ∧ CompletedTesting ∧ EigenTesting ∧ IntegralEigenTesting

theorem completed_testing : CompletedTesting :=
  Input1SourceFixedTestPairing009.source_fixed_test_pairing
    Input1AngularBounds034.angular_bounds Input1CoreSymmetry1538.core_symmetry

theorem eigen_testing : EigenTesting :=
  Input1SourceFixedTestPairing009.source_eigen_fixed_test
    Input1AngularBounds034.angular_bounds Input1CoreSymmetry1538.core_symmetry

theorem continuousL2_ae (f : Sphere → V) (hf : Continuous f) :
    (continuousL2 f hf : Sphere → V) =ᵐ[area] f :=
  (hf.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).coeFn_toLp

theorem representative_pairing (g : Lp V 2 area) (f : Sphere → V) (hf : Continuous f) :
    Integrable (fun p => ⟪g p, f p⟫_ℝ) area ∧
      ⟪g, continuousL2 f hf⟫_ℝ = ∫ p, ⟪g p, f p⟫_ℝ ∂area := by
  have he : (fun p => ⟪g p, (continuousL2 f hf) p⟫_ℝ) =ᵐ[area]
      (fun p => ⟪g p, f p⟫_ℝ) := by
    filter_upwards [continuousL2_ae f hf] with p hp
    rw [hp]
  exact ⟨(L2.integrable_inner g (continuousL2 f hf)).congr he,
    (L2.inner_def g (continuousL2 f hf)).trans (integral_congr_ae he)⟩

theorem integral_eigen_testing : IntegralEigenTesting := by
  intro z lambda hEig
  let g := sourceInclusion735 z
  have hg : MemLp (fun p => g p) 2 area := Lp.memLp g
  refine ⟨(fun p => g p), (Lp.stronglyMeasurable g).measurable, hg,
    Lp.toLp_coeFn g hg, ?_, ?_, ?_⟩
  · intro K _ _
    exact ((memLp_two_iff_integrable_sq_norm hg.1).mp hg).integrableOn
  · intro eta
    have ho := representative_pairing g (Omega eta) (Omega_continuous eta)
    have hc := representative_pairing g eta.val (core_continuous eta)
    rw [← ho.2, ← hc.2]
    exact eigen_testing z lambda hEig eta
  · intro eta
    exact ⟨(representative_pairing g (Omega eta) (Omega_continuous eta)).1,
      (representative_pairing g eta.val (core_continuous eta)).1⟩

end Input1IntegralWeak1540

-- Public exports: completed_testing : CompletedTesting; eigen_testing : EigenTesting; integral_eigen_testing : IntegralEigenTesting.
-- CoreSymmetry and Delivery definitions above are context only, not additional targets.
