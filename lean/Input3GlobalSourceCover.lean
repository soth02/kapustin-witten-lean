import Input3SourceCutoffs
import Input3CenteredSubtraction

open KWTargetPerturbation MeasureTheory Set Filter Input3PhysicalKernel Input3SourceBand
set_option autoImplicit false
noncomputable section
namespace Input3GlobalSource

/-- The ordinary bound from RhoBound holds on the original half-open source cell a.e. -/
theorem source_bound {C : ℝ} {h : Point → KWFmu370.St} (hR : KWFprime255.RhoBound C h) :
    ∀ᵐ q ∂(volume.restrict sourceCell), ‖h q‖ ≤ C := by
  have hm (j : Fin 3) : ∀ᵐ p : Point ∂volume, p j.castSucc ≠ (-3 : ℝ) := by
    rw [volume_pi]
    exact Measure.ae_eval_ne (fun _ : Fin 4 => (volume : Measure ℝ)) j.castSucc (-3)
  have hall := ae_all_iff.mpr hm
  filter_upwards [ae_restrict_mem cell_meas,ae_restrict_of_ae hall] with q hq hne
  apply hR.1 q
  refine ⟨fun j => ?_,hq.2⟩
  have ha : KWMW268.a 0 = 3 := by norm_num [KWMW268.a]
  rw [ha]
  exact ⟨lt_of_le_of_ne (hq.1 j).1 (hne j).symm,(hq.1 j).2⟩

/-- The two separated collars and one compact interior height band cover all source heights. -/
theorem join {y : ℝ} (hy : 0 < y) (hy4 : y < 4) {g : Point → KWFmu370.St}
    (lower : IntegrableOn g {q | q 3 ≤ y/2} sourceMeasure)
    (upper : IntegrableOn g {q | (4+y)/2 ≤ q 3} sourceMeasure)
    (band : ∀ c : ℝ, 0 < c → c < 2 → c ≤ y → y ≤ 4-c →
      IntegrableOn g (heightBand c (4-c)) sourceMeasure) : Integrable g sourceMeasure := by
  let c := min (y/2) ((4-y)/2)
  have hc : 0 < c := lt_min (half_pos hy) (half_pos (sub_pos.mpr hy4))
  have h₁ : c ≤ y/2 := min_le_left _ _
  have h₂ : c ≤ (4-y)/2 := min_le_right _ _
  have mid := band c hc (by linarith) (by linarith) (by linarith)
  have cover : (univ : Set Point) ⊆ {q | q 3 ≤ y/2} ∪ {q | (4+y)/2 ≤ q 3} ∪ heightBand c (4-c) := by
    intro q _
    by_cases hl : q 3 ≤ y/2
    · exact Or.inl (Or.inl hl)
    by_cases hu : (4+y)/2 ≤ q 3
    · exact Or.inl (Or.inr hu)
    exact Or.inr ⟨by linarith,by linarith⟩
  exact integrableOn_univ.mp (((lower.union upper).union mid).mono_set cover)

end Input3GlobalSource
