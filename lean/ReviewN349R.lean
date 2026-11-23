import BindN349
import FirstTest349

/-! Review of job 349 (independent reviewer module; not part of the submission).
(R-a) Pointwise D-3 check at the actual seam: the norm of `Hpt - knotHOutN` equals the norm of the difference of the
two UN-normalized `orderedRows` arrays (015/110 row convention). Uses only submitted lemmas plus `rfl` unfolding.
(R-b) Load-bearing control for `norm_sub_normalized`: with the two sides in DIFFERENT conventions (the 309 binding),
the difference is nonzero at the K-1 fixture although the same-convention difference of the same rows is zero. -/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S10N349.Review

open KWA3StaticSlices KWStaticKWAlgebra KWAngularOperator KWKnotModel110
open KWPrincipalSymbol KWOperatorConjugation KWA3OutputL2 KWAlignedAugmentedSource KWEnergyStepC3S10N349
open KWEnergyStepC3S10N349.FirstTest

/-- (R-a) Same-convention seam difference is convention-invariant, pointwise, for the actual pair. -/
theorem seam_norm_invariant (d : KWTargetApproximation.Data) (p : ℝ) (v : SliceCorrection) (z : SpatialPoint) :
    ‖KWE3HExt146.Hpt d v z - knotHOutN p v z‖
      = ‖pack (orderedRows ((staticSliceBackground d).1 z) ((staticSliceBackground d).2 z)
              (v.1 z) (v.2 z) (sliceJets v.1 z) (sliceJets v.2 z))
          - pack (orderedRows (knotA p z) (knotPhi p z) (aAt v z) (bAt v z) (jetsA v z) (jetsB v z))‖ := by
  rw [hpt_unfold_349, knotHOutN_orderedRows, norm_sub_normalized]

/-- (R-b) Mixed-convention difference at the K-1 fixture is nonzero ... -/
theorem mixed_convention_ne :
    pack (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (jw 1) 0)) - pack (orderedRows 0 0 0 0 (jw 1) 0) ≠ 0 := by
  intro h
  obtain ⟨h1, h2⟩ := k1_axis1
  have h0 := congrArg (fun x : OutputValue => x (0, 0)) h
  simp only [PiLp.sub_apply, PiLp.zero_apply] at h0
  rw [h1, h2] at h0
  norm_num at h0

/-- ... while the same-convention difference of the same rows is zero (so the hypothesis of
`norm_sub_normalized` that both sides share one convention is load-bearing). -/
theorem same_convention_zero :
    ‖pack (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (jw 1) 0))
      - pack (KWA3StaticTimeSplit.normalize (orderedRows 0 0 0 0 (jw 1) 0))‖ = 0 := by
  simp

end KWEnergyStepC3S10N349.Review
