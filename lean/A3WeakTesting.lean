import A3OutputL2
import Mathlib.MeasureTheory.Function.L2Space

/-! Actual compact scalar-test pairings on the Euclidean eight-row L2 space.
The concluding bridge constructs the existing explicit WeakSolution condition
from a core approximation and residual L2 convergence. No inverse is assumed. -/
noncomputable section
namespace KWA3WeakTesting
open KWTargetPerturbation KWTargetEnergy KWTargetApproximation
open KWAlignedAugmentedSource KWRegularityImports KWA3OutputL2
open MeasureTheory Filter
open scoped Topology ENNReal InnerProductSpace

private def singleLinear (r:Fin 8) (k:Fin 3) : ℝ→ₗ[ℝ]OutputValue where
  toFun:=EuclideanSpace.single (r,k)
  map_add' a b:=by ext i; simp [EuclideanSpace.single_apply]; split_ifs <;> simp
  map_smul' a b:=by ext i; simp [EuclideanSpace.single_apply]

private def singleMap (r:Fin 8) (k:Fin 3) : ℝ→L[ℝ]OutputValue :=
  (singleLinear r k).toContinuousLinearMap

private theorem test_memLp (f:Point→ℝ) (hf:scalarTest f) (r:Fin 8) (k:Fin 3) :
    MemLp (fun p=>EuclideanSpace.single (r,k) (f p)) 2 halfSpaceMeasure := by
  have hm:MemLp f 2 volume:=hf.1.continuous.memLp_of_hasCompactSupport hf.2.1
  exact (singleMap r k).comp_memLp' (hm.mono_measure Measure.restrict_le_self)

def testRepresentative (f:Point→ℝ) (hf:scalarTest f) (r:Fin 8) (k:Fin 3) : OutputL2 :=
  (test_memLp f hf r k).toLp (fun p=>EuclideanSpace.single (r,k) (f p))

def testPairing (f:Point→ℝ) (hf:scalarTest f) (r:Fin 8) (k:Fin 3) : OutputL2→L[ℝ]ℝ :=
  innerSL ℝ (testRepresentative f hf r k)

private theorem inner_ae (f:Point→ℝ) (hf:scalarTest f) (r:Fin 8) (k:Fin 3)
    (E:Output) (X:OutputL2) (hX:RepresentsOutput E X) :
    (fun p=>⟪testRepresentative f hf r k p,X p⟫_ℝ)
      =ᵐ[halfSpaceMeasure] (fun p=>f p*E p r k) := by
  filter_upwards [(test_memLp f hf r k).coeFn_toLp,hX] with p hp hq
  change testRepresentative f hf r k p=EuclideanSpace.single (r,k) (f p) at hp
  rw [hp,hq,EuclideanSpace.inner_single_left]
  simp [pack_component]

theorem test_integrable (f:Point→ℝ) (hf:scalarTest f) (r:Fin 8) (k:Fin 3)
    (E:Output) (X:OutputL2) (hX:RepresentsOutput E X) :
    Integrable (fun p=>f p*E p r k) halfSpaceMeasure :=
  (L2.integrable_inner (𝕜:=ℝ) (testRepresentative f hf r k) X).congr
    (inner_ae f hf r k E X hX)

theorem testPairing_eq_integral (f:Point→ℝ) (hf:scalarTest f) (r:Fin 8) (k:Fin 3)
    (E:Output) (X:OutputL2) (hX:RepresentsOutput E X) :
    testPairing f hf r k X=∫p,f p*E p r k ∂halfSpaceMeasure := by
  rw [testPairing,innerSL_apply,L2.inner_def]
  exact integral_congr_ae (inner_ae f hf r k E X hX)

theorem residual_tests_tendsto_zero (E:ℕ→Output) (X:ℕ→OutputL2)
    (hX:∀n,RepresentsOutput (E n) (X n)) (hlim:Tendsto X atTop (𝓝 0))
    (f:Point→ℝ) (hf:scalarTest f) (r:Fin 8) (k:Fin 3) :
    (∀n,Integrable (fun p=>f p*E n p r k) halfSpaceMeasure) ∧
    Tendsto (fun n=>∫p,f p*E n p r k ∂halfSpaceMeasure) atTop (𝓝 0) := by
  refine ⟨fun n=>test_integrable f hf r k (E n) (X n) (hX n),?_⟩
  have ht:=((testPairing f hf r k).continuous.tendsto (0:OutputL2)).comp hlim
  simpa only [Function.comp_def,map_zero,
    testPairing_eq_integral f hf r k _ _ (hX _)] using ht

theorem residual_L2_implies_WeakSolution (d:Data) (nu:ℝ) (s:Amplitude)
    (X:EnergyCarrier nu) (u:ℕ→Correction) (j:ℕ→JetL2)
    (hu:∀n,core (u n) ∧ Represents nu (u n) (j n))
    (hj:Tendsto j atTop (𝓝 X.val)) (R:ℕ→OutputL2)
    (hR:∀n,RepresentsOutput (residual d nu s (u n)) (R n))
    (hlim:Tendsto R atTop (𝓝 0)) : WeakSolution d nu s X := by
  refine ⟨u,j,hu,hj,?_⟩
  intro f hf r k
  exact residual_tests_tendsto_zero (fun n=>residual d nu s (u n)) R hR hlim f hf r k

end KWA3WeakTesting
