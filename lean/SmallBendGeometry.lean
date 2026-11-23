import BentDifferential
import SmoothGlobalInverse
import FrameOrientation
import FrameSmoothness

/-! Full nonzero small-bend geometry from the original valid data alone.
One radius is chosen before all amplitudes and all spatial points. This is
finite-dimensional coordinate geometry, not an inverse for the KW operator. -/
noncomputable section
namespace KWTargetSmallBendGeometry
open KWTargetApproximation KWMinimumTarget KWTargetFrameOrientation
open scoped ContDiff

local instance : NormedAddCommGroup (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.normedSpace

private theorem norm_le_amplitudeSize (s : Amplitude) : ‖s‖ ≤ amplitudeSize s := by
  apply (pi_norm_le_iff_of_nonneg (by unfold amplitudeSize; positivity)).mpr
  intro j
  fin_cases j <;> simp only [Real.norm_eq_abs,amplitudeSize]
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · exact le_add_of_nonneg_left (abs_nonneg _)

/-- Both maps and their actual inverses are smooth, the coordinate Jacobian
is positive, and the actual ordered frame is globally smooth, orthogonal and
orientation-preserving. Only ValidData is consumed. -/
theorem small_bend_geometry (d : Data) (hd : ValidData d) :
    ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude, amplitudeSize s < rho →
      ValidGeometry d s ∧
      ContDiff ℝ (∞ : WithTop ℕ∞) (frameMatrix3 d s) ∧
      ∀ q : BoundaryPoint,
        (frameMatrix3 d s q).transpose * frameMatrix3 d s q = 1 ∧
        (frameMatrix3 d s q).det = 1 := by
  obtain ⟨rc,hrc,hc⟩ := KWTargetSmallBendCoordinates.small_bend_coordinates d hd
  obtain ⟨rd,hrd,hdiff⟩ := KWTargetBentDifferential.small_differentials d hd
  obtain ⟨rf,hrf,hframe⟩ := small_frame_geometry d hd
  refine ⟨min rc (min rd rf), lt_min hrc (lt_min hrd hrf), ?_⟩
  intro s hs
  have hcs := hc s (lt_of_lt_of_le hs (min_le_left _ _))
  have hds := hdiff s (lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hfs := hframe s (lt_of_le_of_lt (norm_le_amplitudeSize s)
    (lt_of_lt_of_le hs (le_trans (min_le_right _ _) (min_le_right _ _))))
  have hci := KWSmoothGlobalInverse.contDiff_invFun (collarMap d s) hcs.2.2.1 hcs.1
    (fun p => by obtain ⟨e,he⟩ := hds.1 p; exact ⟨e,he.fderiv⟩)
  have hai := KWSmoothGlobalInverse.contDiff_invFun (alignment d s) hcs.2.2.2 hcs.2.1
    (fun p => by obtain ⟨e,he⟩ := hds.2 p; exact ⟨e,he.fderiv⟩)
  have hn (q : BoundaryPoint) :
      0 < euclideanNorm (column d s q 0) ∧
      0 < euclideanNorm (secondRemainder d s q) ∧
      0 < euclideanNorm (thirdRemainder d s q) :=
    ⟨(hfs q).2.1,(hfs q).2.2.1,(hfs q).2.2.2.1⟩
  refine ⟨⟨hcs.1,hcs.2.1,hcs.2.2.1,hci,hcs.2.2.2,hai,
    fun q => ⟨(hfs q).1,hn q⟩⟩,
    KWTargetFrameSmoothness.frame_smooth d hd s hn, ?_⟩
  intro q
  have ho := frameMatrix3_orthogonal d s q (hn q).1 (hn q).2.1 (hn q).2.2
  refine ⟨ho,?_⟩
  have he := congrArg Matrix.det ho
  simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at he
  nlinarith [(hfs q).2.2.2.2]

end KWTargetSmallBendGeometry
