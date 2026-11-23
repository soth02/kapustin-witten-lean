import A3WeakCoordinateMeasure
import A3CoreIBP
import A3JetWeakTesting

noncomputable section
namespace KWA3InverseCore
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWTargetEnergy
open KWA1Operator KWA3CoreIBP KWRegularityImports KWA2CoreSobolev
open Set MeasureTheory
open scoped ContDiff

theorem oneFormPullback_contDiff (H : Point → Point)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) (A : Field)
    (hA : ContDiff ℝ (∞ : WithTop ℕ∞) A) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (oneFormPullback H A) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro k
  apply ContDiff.sum
  intro j _
  have hJ : ContDiff ℝ (∞ : WithTop ℕ∞)
      (fun p => (fderiv ℝ H p (coordinateVector i)) j) :=
    (contDiff_apply ℝ ℝ j).comp
      ((hH.fderiv_right (by simp)).clm_apply contDiff_const)
  exact hJ.mul (((contDiff_pi.mp (contDiff_pi.mp hA j) k)).comp hH)

theorem correctionPullback_contDiff (H : Point → Point)
    (hH : ContDiff ℝ (∞ : WithTop ℕ∞) H) (u : Correction)
    (hu : ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue u)) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (correctionValue (correctionPullback H u)) :=
  (oneFormPullback_contDiff H hH u.1 hu.fst).prodMk
    (oneFormPullback_contDiff H hH u.2 hu.snd)

/-- Actual inverse one-form transport preserves the smooth compact interior
core. Its support lies in the forward image of the original support; no
global bound on the inverse Jacobian is needed for this compactness claim. -/
theorem inverseCorrection_core (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (u : Correction) (hu : Core u) :
    Core (inverseCorrection d s u) := by
  let F := alignment d s
  let H := Function.invFun F
  have hF : Continuous F := hg.2.2.2.2.1.continuous
  have hH : ContDiff ℝ (∞ : WithTop ℕ∞) H := hg.2.2.2.2.2.1
  have hc : IsCompact (F '' tsupport (correctionValue u)) := hu.2.1.image hF
  have ht : tsupport (correctionValue (correctionPullback H u)) ⊆
      F '' tsupport (correctionValue u) := by
    apply closure_minimal ?_ hc.isClosed
    intro p hp
    by_contra hn
    have hz : H p ∉ tsupport (correctionValue u) := by
      intro h
      exact hn ⟨H p,h,Function.rightInverse_invFun hg.2.1.surjective p⟩
    have hv := image_eq_zero_of_nmem_tsupport hz
    have h1 : u.1 (H p) = 0 := congrArg Prod.fst hv
    have h2 : u.2 (H p) = 0 := congrArg Prod.snd hv
    apply hp
    apply Prod.ext <;> ext i k
    · simp [correctionValue,correctionPullback,oneFormPullback,h1]
    · simp [correctionValue,correctionPullback,oneFormPullback,h2]
  refine ⟨correctionPullback_contDiff H hH u hu.1,
    hc.of_isClosed_subset (isClosed_tsupport _) ht,?_⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := ht hp
  exact KWA3AlignedPullbackSmooth.alignment_maps_halfSpace d s (hu.2.2 hq)

/-- The actual physical compact core satisfies scalar integration by parts
in every field, one-form, Lie-algebra, and derivative slot. -/
theorem inverseCorrection_IBP (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (u : Correction) (hu : Core u)
    (f : Point → ℝ) (hf : scalarTest f) (i : Fin 4) (a : Slot) :
    (∫ p, coefficient (inverseCorrection d s u) p a * D f i p ∂halfSpaceMeasure) =
      -(∫ p, D (fun q => coefficient (inverseCorrection d s u) q a) i p * f p
        ∂halfSpaceMeasure) := by
  simpa only [KWA3NormIntegrals.weightedCorrection_zero] using
    KWA3JetWeakTesting.weighted_core_IBP 0 (inverseCorrection d s u)
      (inverseCorrection_core d s hg u hu) f hf i a

/-- The coordinate formula for physical first jets retains both the
derivative of the inverse Jacobian and the two-Jacobian chain-rule term. -/
theorem inverseCorrection_derivative (d : Data) (s : Amplitude)
    (hg : ValidGeometry d s) (u : Correction) (hu : Core u)
    (p : Point) (i : Fin 4) (a : Slot) :
    D (fun q => coefficient (inverseCorrection d s u) q a) i p =
      ∑ j : Fin 4,
        (KWA1PullbackJets.jacobianJet (Function.invFun (alignment d s)) p i j a.2.1 *
          coefficient u (Function.invFun (alignment d s) p) (a.1,j,a.2.2) +
         KWAlignedAugmentedSource.jacobian (Function.invFun (alignment d s)) p j a.2.1 *
          (∑ m : Fin 4, KWAlignedAugmentedSource.jacobian
            (Function.invFun (alignment d s)) p m i *
            D (fun q => coefficient u q (a.1,j,a.2.2)) m
              (Function.invFun (alignment d s) p))) := by
  have hA := KWA1PullbackJets.pullback_jets (Function.invFun (alignment d s))
    hg.2.2.2.2.2.1 u.1 p (hu.1.fst.differentiable (by simp) _)
  have hPhi := KWA1PullbackJets.pullback_jets (Function.invFun (alignment d s))
    hg.2.2.2.2.2.1 u.2 p (hu.1.snd.differentiable (by simp) _)
  by_cases ha : a.1=0
  · simpa only [D,coefficient,ha,if_pos,KWStaticKWReconstruction.derivatives,
      inverseCorrection,correctionPullback,KWA1PullbackJets.jetPull] using
      congrArg (fun z => z i a.2.1 a.2.2) hA
  · simpa only [D,coefficient,ha,if_false,KWStaticKWReconstruction.derivatives,
      inverseCorrection,correctionPullback,KWA1PullbackJets.jetPull] using
      congrArg (fun z => z i a.2.1 a.2.2) hPhi

end KWA3InverseCore
