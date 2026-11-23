import WeakCliffordTestLimit
import P8NonlinearWeakTestsGlobal
import P8EnergyAlgebra

/-! Fixed finite truncations are actual tests of the original weak solution.
No approximant is assumed to solve the field equation. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakClifford
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWA3CoreIBP KWBoundedComposition KWActualWeakForce
open KWNonlinearWeakTests KWP8Truncation KWP8EnergyAlgebra
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ContDiff

def p8Phi (L : ℝ) (eta : Point→ℝ) (U : Point→EuclideanState)
    (J : Point→Fin 4→EuclideanState) (p : Point) : Fin 4→EuclideanState :=
  phiJet L (eta p) (fun i=>D eta i p) (U p) (J p)

def p8Psi (L : ℝ) (eta : Point→ℝ) (U : Point→EuclideanState)
    (J : Point→Fin 4→EuclideanState) (p : Point) : Fin 4→ℝ :=
  psiJet L (eta p) (fun i=>D eta i p) (U p) (J p)

theorem p8Phi_zero_off (L : ℝ) (eta : Point→ℝ) (U : Point→EuclideanState)
    (J : Point→Fin 4→EuclideanState) (p : Point) (hp : p∉tsupport eta) :
    p8Phi L eta U J p=0 := by
  funext i
  exact cutoffVectorGradient_zero_off eta (G L) (dG L) U (fun i p=>J p i) i p hp

theorem p8Psi_zero_off (L : ℝ) (eta : Point→ℝ) (heta : scalarTest eta)
    (U : Point→EuclideanState) (J : Point→Fin 4→EuclideanState)
    (p : Point) (hp : p∉tsupport eta) : p8Psi L eta U J p=0 := by
  funext i
  exact cutoffScalarGradient_zero_off eta heta.1 (H L) (dH L) U
    (fun i p=>J p i) i p hp

/-- These literal derivative arrays are square integrable on all of R4,
as limits of the actual compactly supported nonlinear test sequence. -/
theorem actual_p8_derivative_memLp
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu)
    (eta : Point→ℝ) (heta : scalarTest eta) (L : ℝ) (hL : 0<L) :
    let U := fieldVector (physicalField d s nu X)
    let J := weakGradient (physicalWeakDerivative d s nu hnu X)
    (∀i,MemLp (fun p=>p8Phi L eta U J p i) 2 volume) ∧
    (∀i,MemLp (fun p=>p8Psi L eta U J p i) 2 volume) := by
  obtain ⟨w,hw,ht⟩ := physical_p8_global_test_sequences d s hg nu hnu X
  obtain ⟨ns,hns,hh⟩ := ht eta heta
  exact ⟨fun i=>((hh L hL).vector_derivatives i).limit_memLp,
    fun i=>((hh L hL).scalar_derivatives i).limit_memLp⟩

/-- The finite-L energy identity and the two integrabilities needed to
integrate its actual pointwise coercivity inequality. -/
theorem actual_p8_clifford_energy
    (d : Data) (s : Amplitude) (hg : ValidGeometry d s)
    (nu : ℝ) (hnu : 0≤nu) (X : EnergyCarrier nu)
    (he : EuclideanEntry d s nu hnu X)
    (eta : Point→ℝ) (heta : scalarTest eta) (L : ℝ) (hL : 0<L) :
    let U := fieldVector (physicalField d s nu X)
    let J := weakGradient (physicalWeakDerivative d s nu hnu X)
    let F := actualForce (approximation d s) (physicalField d s nu X)
    let mu := halfSpaceMeasure.restrict (tsupport eta)
    Integrable (fun p=>∑i : Fin 4,⟪J p i,p8Phi L eta U J p i⟫_ℝ) mu ∧
    Integrable (fun p=>⟪F p,principalVec (p8Phi L eta U J p)⟫_ℝ) mu ∧
    (∫p,∑i : Fin 4,⟪J p i,p8Phi L eta U J p i⟫_ℝ ∂mu)=
      ∫p,⟪F p,principalVec (p8Phi L eta U J p)⟫_ℝ ∂mu := by
  dsimp only
  obtain ⟨w,hw,ht⟩ := physical_p8_test_sequences d s hg nu hnu X
  obtain ⟨ns,hns,hh⟩ := ht eta heta
  have h := hh L hL
  let phi := fun n=>cutoffVector eta (G L) (fieldVector (w (ns n)))
  let T := p8Phi L eta (fieldVector (physicalField d s nu X))
    (weakGradient (physicalWeakDerivative d s nu hnu X))
  have hT (i : Fin 4) : StrongL2 (halfSpaceMeasure.restrict (tsupport eta))
      (fun n p=>vectorDerivative (phi n) i p) (fun p=>T p i) := h.vector_derivatives i
  have hJ := entry_gradient_memLp d s nu hnu X he (tsupport eta) heta.2.1
  have hF := entry_force_memLp d s nu hnu X he (tsupport eta) heta.2.1 heta.2.2
  refine ⟨?_,?_,?_⟩
  · exact integrable_finset_sum _ (fun i _=>
      raw_inner_integrable _ _ (hJ i) (hT i).limit_memLp)
  · exact raw_inner_integrable _ _ hF
      (strongL2_principal (fun n p i=>vectorDerivative (phi n) i p) T hT).limit_memLp
  · apply actual_clifford_test_limit d s nu hnu X he
      (tsupport eta) heta.2.1 heta.2.2 phi h.vector_test _ T hT
    intro n i p hp
    exact cutoffVectorDerivative_zero_off eta heta (G L)
      ((G_smooth L hL).of_le le_top) (fieldVector (w (ns n)))
      (euclideanState.contDiff.comp (hw (ns n)).1) i p hp

end KWWeakClifford
