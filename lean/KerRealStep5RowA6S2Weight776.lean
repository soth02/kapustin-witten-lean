import KerRealS2WeightLemmas776

-- KerReal step-5 row A6.S2Weight (census kerreal-census-773-86f8b8, PRINTS.txt:93-99).
-- Target: the closed Prop below with NO binders; its pp.fullNames print must equal the census literal of KWSequential713.S2Weight.
namespace KerRealStep5RowA6S2Weight776

open KWA3StaticSlices KWA3SliceCore KWTargetApproximation KWSequential713

theorem s2Weight : KWSequential713.S2Weight := by
  intro d hs hS2
  obtain ⟨M, hM, hlog⟩ := hS2
  refine ⟨M, hM, exp_slice_aestronglyMeasurable d hs, ?_⟩
  intro z hz
  have hp : insertTime 0 z ∈ KWTargetPerturbation.halfSpace := hz
  have hr : 0 < z 2 * (strandRadius d.a z * strandRadius (-d.a) z) :=
    mul_pos hz (mul_pos (strandRadius_pos d.a z hz) (strandRadius_pos (-d.a) z hz))
  have hb := hlog (insertTime 0 z) hp
  rw [slice_distanceProduct, show insertTime 0 z 3 = z 2 from rfl] at hb
  simpa only [mul_assoc] using
    exp_bounds_of_log_bound (U d (insertTime 0 z))
      (z 2 * (strandRadius d.a z * strandRadius (-d.a) z)) M hr hb

end KerRealStep5RowA6S2Weight776
