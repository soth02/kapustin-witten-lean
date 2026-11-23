import NormalizedSourcePolynomial
import ActualLeadingSource

noncomputable section
namespace KWActualNormalizedSource
open KWTargetApproximation KWTargetPerturbation KWStaticKWAlgebra
open KWActualLeadingSource KWActualRemainderJets KWActualSourceTransport KWActualSourceDifference
open KWActualFrameDerivative KWOrdinaryLeadingCancellation KWOrdinaryFrameFields
open KWMinimumTarget KWTargetBoundary

def heightWeight (beta y : ℝ) : ℝ := y^(2-beta)

/-- Every slot is computed from the literal fields and their actual first
derivatives. The normalizing factors have no positive-height zeros. -/
def normalizedInput (d : Data) (beta : ℝ) (s : Amplitude) (p : Point) :
    KWNormalizedSourcePolynomial.Input :=
  let tau := heightWeight beta (p 3)
  (tau,tau • directionalJets d s (connectionCoefficients d s) p,
    p 3,(p 3)^2/tau,frameStructure (actualSpin d s p),divergences (actualSpin d s p),
    leadingConnection d s p,triple (phaseC d p) (phaseS d p),
    (tau/p 3) • connectionRemainder d s p,(tau/p 3) • higgsRemainder d p,
    tau • directionalJets d s (higgsRemainder d) p)

theorem normalization_power (beta y : ℝ) (hy : 0<y) :
    heightWeight beta y/y=y^(1-beta) ∧ y^2/heightWeight beta y=y^beta := by
  constructor
  · change y^(2-beta)/y=y^(1-beta)
    calc
      _=y^(2-beta)/y^(1:ℝ) := by rw [Real.rpow_one]
      _=y^(1-beta) := by rw [←Real.rpow_sub hy]; congr 1; ring
  · rw [heightWeight,←Real.rpow_natCast y 2,←Real.rpow_sub hy]
    congr 1
    ring

/-- Exact normalization of the actual seven-row source. No residual bound,
PDE, or scalar decay estimate is used in this identity. -/
theorem actual_normalization (d : Data) (hs : ScalarSmooth d) (beta : ℝ)
    (s : Amplitude) (hg : ValidGeometry d s) (p : Point)
    (hp : p∈halfSpace) (ho : boundaryPoint p∈ordinaryBoundary d) :
    heightWeight beta (p 3) • actualFrameSource d s p=
      KWNormalizedSourcePolynomial.evaluate (normalizedInput d beta s p) := by
  let tau := heightWeight beta (p 3)
  have ht : tau≠0 := ne_of_gt (Real.rpow_pos_of_pos (show 0<p 3 from hp) _)
  have hy : p 3≠0 := ne_of_gt (show 0<p 3 from hp)
  have hscale : p 3/tau*(tau/p 3)=1 := by field_simp
  have hinv : tau⁻¹*tau=1 := inv_mul_cancel₀ ht
  have h := KWNormalizedSourcePolynomial.rescaled_source tau (p 3) ht hy
    (frameStructure (actualSpin d s p)) (divergences (actualSpin d s p))
    (leadingConnection d s p) (triple (phaseC d p) (phaseS d p))
    ((tau/p 3) • connectionRemainder d s p) ((tau/p 3) • higgsRemainder d p)
    (tau • directionalJets d s (connectionCoefficients d s) p)
    (tau • directionalJets d s (higgsRemainder d) p)
  simp only [smul_smul,hscale,hinv,one_smul] at h
  rw [actual_leading_source d hs s hg p hp ho]
  exact h

end KWActualNormalizedSource
