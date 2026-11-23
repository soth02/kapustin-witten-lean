import P8WeakCliffordTesting

/-! Integration of the actual Clifford truncation inequality. The generic
consumer below is connected to the original weak field in the actual theorem. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakClifford
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy KWRegularityImports
open KWA3EuclideanCoordinates KWA3EuclideanInteriorEntry KWA3EnergyCarrier
open KWA3PhysicalWeakField KWA3CoreIBP KWBoundedComposition KWActualWeakForce
open KWNonlinearWeakTests KWP8Truncation KWP8EnergyAlgebra
open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ContDiff

def p8Energy (L : ℝ) (eta : Point→ℝ) (U : Point→EuclideanState)
    (J : Point→Fin 4→EuclideanState) (p : Point) : ℝ :=
  eta p^2*theta L (U p)*(∑i : Fin 4,‖J p i‖^2)

def p8Boundary (L : ℝ) (eta : Point→ℝ) (U : Point→EuclideanState) (p : Point) : ℝ :=
  theta L (U p)*‖U p‖^2*(∑i : Fin 4,(D eta i p)^2)

def p8Forcing (L : ℝ) (eta : Point→ℝ) (U : Point→EuclideanState)
    (F : Point→EuclideanRows) (p : Point) : ℝ :=
  eta p^2*theta L (U p)*‖F p‖^2

/-- A reusable integral consumer. Its balance premise is proved from the
actual weak equation and the same nonlinear test sequence below. -/
theorem integrated_p8_energy (mu : Measure Point) (L : ℝ) (hL : 0<L)
    (eta : Point→ℝ) (U : Point→EuclideanState)
    (J : Point→Fin 4→EuclideanState) (F : Point→EuclideanRows)
    (hE : Integrable (p8Energy L eta U J) mu)
    (hB : Integrable (p8Boundary L eta U) mu)
    (hC : Integrable (p8Forcing L eta U F) mu)
    (hleft : Integrable (fun p=>∑i : Fin 4,⟪J p i,p8Phi L eta U J p i⟫_ℝ) mu)
    (hright : Integrable (fun p=>⟪F p,principalVec (p8Phi L eta U J p)⟫_ℝ) mu)
    (hbalance : (∫p,∑i : Fin 4,⟪J p i,p8Phi L eta U J p i⟫_ℝ ∂mu)=
      ∫p,⟪F p,principalVec (p8Phi L eta U J p)⟫_ℝ ∂mu) :
    (∫p,p8Energy L eta U J p ∂mu)≤
      10*(∫p,p8Boundary L eta U p ∂mu)+400*(∫p,p8Forcing L eta U F p ∂mu) := by
  have hlo := ((hE.const_mul (1/2:ℝ)).sub (hB.const_mul 5)).sub (hC.const_mul 200)
  have hi := integral_mono hlo (hleft.sub hright) (fun p=>by
    simpa only [Pi.sub_apply,p8Energy,p8Boundary,p8Forcing,p8Phi,mul_assoc] using
      energy_lower L hL (eta p) (fun i=>D eta i p) (U p) (J p) (F p))
  simp only [Pi.sub_apply] at hi
  have hs1 := integral_sub ((hE.const_mul (1/2:ℝ)).sub (hB.const_mul 5)) (hC.const_mul 200)
  have hs2 := integral_sub (hE.const_mul (1/2:ℝ)) (hB.const_mul 5)
  simp only [Pi.sub_apply] at hs1 hs2
  rw [hs1,hs2,integral_sub hleft hright] at hi
  simp only [integral_const_mul] at hi
  rw [hbalance] at hi
  linarith

theorem integrated_p8_caccioppoli (mu : Measure Point) (L : ℝ) (hL : 0<L)
    (eta : Point→ℝ) (U : Point→EuclideanState)
    (J : Point→Fin 4→EuclideanState) (F : Point→EuclideanRows)
    (hE : Integrable (p8Energy L eta U J) mu)
    (hB : Integrable (p8Boundary L eta U) mu)
    (hC : Integrable (p8Forcing L eta U F) mu)
    (hpsi : Integrable (fun p=>∑i : Fin 4,(p8Psi L eta U J p i)^2) mu)
    (hleft : Integrable (fun p=>∑i : Fin 4,⟪J p i,p8Phi L eta U J p i⟫_ℝ) mu)
    (hright : Integrable (fun p=>⟪F p,principalVec (p8Phi L eta U J p)⟫_ℝ) mu)
    (hbalance : (∫p,∑i : Fin 4,⟪J p i,p8Phi L eta U J p i⟫_ℝ ∂mu)=
      ∫p,⟪F p,principalVec (p8Phi L eta U J p)⟫_ℝ ∂mu) :
    (∫p,∑i : Fin 4,(p8Psi L eta U J p i)^2 ∂mu)≤
      12800*((∫p,p8Boundary L eta U p ∂mu)+(∫p,p8Forcing L eta U F p ∂mu)) := by
  have he := integrated_p8_energy mu L hL eta U J F hE hB hC hleft hright hbalance
  have hi := integral_mono hpsi ((hB.const_mul 2).add (hE.const_mul 32)) (fun p=>by
    simpa only [Pi.add_apply,p8Boundary,p8Energy,p8Psi,mul_assoc] using
      psi_gradient_bound L hL (eta p) (fun i=>D eta i p) (U p) (J p))
  simp only [Pi.add_apply] at hi
  rw [integral_add (hB.const_mul 2) (hE.const_mul 32)] at hi
  simp only [integral_const_mul] at hi
  have hb : 0≤∫p,p8Boundary L eta U p ∂mu :=
    integral_nonneg (fun p=>mul_nonneg
      (mul_nonneg (theta_nonneg L (U p)) (sq_nonneg ‖U p‖))
      (Finset.sum_nonneg (fun i _=>sq_nonneg (D eta i p))))
  linarith

end KWWeakClifford
