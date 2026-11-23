import WeakCliffordPairingLimits
import ActualWeakForceLp

/-! An actual shared sequence of admissible tests passes the integrated
Clifford identity to its literal L2 derivative limit on a compact set. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakClifford
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWBoundedComposition KWActualWeakForce
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

theorem entry_gradient_memLp (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0≤nu)
    (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (K : Set Point) (hK : IsCompact K) (i : Fin 4) :
    MemLp (fun p=>weakGradient (physicalWeakDerivative d s nu hnu X) p i) 2
      (halfSpaceMeasure.restrict K) := by
  have hh := memLp_finset_sum Finset.univ (fun a _=>
    (basisMap a).comp_memLp' (he.2.1 K hK i (slotOfField a)))
  convert hh using 1
  funext p
  exact (basisMap_sum (weakGradient (physicalWeakDerivative d s nu hnu X) p i)).symm

/-- The limit is a concrete derivative array of the same test sequence;
the energy identity is derived, not a supplied convergence hypothesis. -/
theorem actual_clifford_test_limit (d : Data) (s : Amplitude) (nu : ℝ) (hnu : 0≤nu)
    (X : EnergyCarrier nu) (he : EuclideanEntry d s nu hnu X)
    (K : Set Point) (hK : IsCompact K) (hKH : K⊆halfSpace)
    (phi : ℕ→Point→EuclideanState) (hphi : ∀n,VectorTest (phi n))
    (hzero : ∀n i p,p∉K→vectorDerivative (phi n) i p=0)
    (T : Point→Fin 4→EuclideanState)
    (hT : ∀i,StrongL2 (halfSpaceMeasure.restrict K)
      (fun n p=>vectorDerivative (phi n) i p) (fun p=>T p i)) :
    (∫p in K,∑i : Fin 4,⟪weakGradient (physicalWeakDerivative d s nu hnu X) p i,
      T p i⟫_ℝ ∂halfSpaceMeasure)=
      ∫p in K,⟪actualForce (approximation d s) (physicalField d s nu X) p,
        principalVec (T p)⟫_ℝ ∂halfSpaceMeasure := by
  have hleft := gradient_pair_tendsto
    (fun p=>weakGradient (physicalWeakDerivative d s nu hnu X) p)
    (entry_gradient_memLp d s nu hnu X he K hK)
    (fun n p i=>vectorDerivative (phi n) i p) T hT
  have hright := strongL2_inner_tendsto _ (entry_force_memLp d s nu hnu X he K hK hKH)
    (fun n p=>dirac (phi n) p) (fun p=>principalVec (T p))
    (strongL2_principal (fun n p i=>vectorDerivative (phi n) i p) T hT)
  have hseq (n : ℕ) :
      (∫p in K,∑i : Fin 4,⟪weakGradient (physicalWeakDerivative d s nu hnu X) p i,
        vectorDerivative (phi n) i p⟫_ℝ ∂halfSpaceMeasure)=
      ∫p in K,⟪actualForce (approximation d s) (physicalField d s nu X) p,
        dirac (phi n) p⟫_ℝ ∂halfSpaceMeasure := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp=>by simp [hzero n _ p hp])]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp=>by
      simp [dirac,principalVec,hzero n _ p hp,symbolAction,fieldPack,rowsPack])]
    exact actual_clifford_energy d s nu hnu X he (phi n) (hphi n)
  exact tendsto_nhds_unique hleft (by simpa only [hseq] using hright)

end KWWeakClifford
