import HolderCutoffGeometry
import A3HolderRows
import KernelActualRows

/-! Multiplication by an interior cutoff globalizes a field smooth only on
the prescribed open set. Arbitrary values outside that set are erased locally. -/
set_option autoImplicit false
noncomputable section
namespace KWHolderCutoffLocalization
open KWTargetPerturbation KWA1Operator KWA3StaticCommutator KWHolderCutoffGeometry
open KWA3HeightForcingLp KWA3LinearHolder KWKernelActualRows
open KWStaticKWDerivatives (coordDeriv)
open KWA3TransverseSymmetry KWStaticKWAlgebra
open Set Filter
open scoped ContDiff Topology

theorem localized_support (chi : Point→ℝ) (U : Correction) :
    tsupport (correctionValue (scalarMultiply chi U)) ⊆ tsupport chi :=
  tsupport_smul_subset_left chi (correctionValue U)

theorem localized_smooth (Omega : Set Point) (hOmega : IsOpen Omega)
    (chi : Point→ℝ) (hchi : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (hsupport : tsupport chi ⊆ Omega) (U : Correction)
    (hU : ContDiffOn ℝ (∞ : WithTop ℕ∞) (correctionValue U) Omega) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue (scalarMultiply chi U)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p∈tsupport chi
  · exact hchi.contDiffAt.smul ((hU p (hsupport hp)).contDiffAt (hOmega.mem_nhds (hsupport hp)))
  · apply contDiffAt_const.congr_of_eventuallyEq
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hp] with q hq
    change chi q = 0 at hq
    change chi q • correctionValue U q = 0
    rw [hq,zero_smul]

theorem localized_compact (chi : Point→ℝ) (hcompact : HasCompactSupport chi)
    (U : Correction) : HasCompactSupport (correctionValue (scalarMultiply chi U)) :=
  hcompact.of_isClosed_subset (isClosed_tsupport _) (localized_support chi U)

theorem localized_smooth_compact (chi : Point→ℝ)
    (hchi : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcompact : HasCompactSupport chi)
    (hsupport : tsupport chi ⊆ normalizedBall) (U : Correction)
    (hU : ContDiffOn ℝ (∞ : WithTop ℕ∞) (correctionValue U) normalizedBall) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue (scalarMultiply chi U)) ∧
      HasCompactSupport (correctionValue (scalarMultiply chi U)) :=
  ⟨localized_smooth normalizedBall normalized_ball_open chi hchi hsupport U hU,
    localized_compact chi hcompact U⟩

theorem localized_recovery (chi : Point→ℝ) (hone : ∀p∈innerBall,chi p=1)
    (U : Correction) : EqOn (correctionValue (scalarMultiply chi U)) (correctionValue U) innerBall := by
  intro p hp
  change chi p • correctionValue U p=correctionValue U p
  rw [hone p hp,one_smul]

def rowEncoding (U : Correction) (r : Fin 8) (k : Fin 3) (p : Point) : ℝ :=
  fieldValue (U.1 p) (U.2 p) r k

theorem row_encoding_inverse (U : Correction) : testFields (rowEncoding U)=U := by
  apply Prod.ext
  · funext p i k
    fin_cases i <;> rfl
  · funext p i k
    fin_cases i <;> rfl

theorem row_encoding_smooth (U : Correction)
    (hU : ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue U)) (r : Fin 8) (k : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (rowEncoding U r k) := by
  fin_cases r <;>
    first | exact (contDiff_pi.mp (contDiff_pi.mp hU.fst _) k)
          | exact (contDiff_pi.mp (contDiff_pi.mp hU.snd _) k)

theorem row_encoding_support (U : Correction) (r : Fin 8) (k : Fin 3) :
    tsupport (rowEncoding U r k) ⊆ tsupport (correctionValue U) := by
  apply closure_mono
  intro p hp hz
  change correctionValue U p=0 at hz
  have h1 : U.1 p=0 := congrArg Prod.fst hz
  have h2 : U.2 p=0 := congrArg Prod.snd hz
  apply hp
  fin_cases r <;> simp [rowEncoding,h1,h2,fieldValue]

theorem row_encoding_compact (U : Correction)
    (hU : HasCompactSupport (correctionValue U)) (r : Fin 8) (k : Fin 3) :
    HasCompactSupport (rowEncoding U r k) :=
  hU.of_isClosed_subset (isClosed_tsupport _) (row_encoding_support U r k)

end KWHolderCutoffLocalization
