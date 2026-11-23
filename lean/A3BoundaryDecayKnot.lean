import A3BoundaryDecayKnotGeometry
import A3BoundaryDecayOrdinaryFrames

noncomputable section
namespace KWA3BoundaryDecayKnot
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWTargetEnergy
open KWA3EuclideanCoordinates KWA3BoundaryDecayControl KWA3BoundaryDecayWeight
open KWA3BoundaryDecayKnotGeometry KWA3BoundaryDecayOrdinaryFrames Set Filter
open scoped Topology

theorem weight_mono_height (nu y r : ℝ) (hnu : 0 ≤ nu) (hy : 0 < y) (hyr : y ≤ r) :
    weight nu y ≤ weight nu r := by
  have hr : 0 < r := hy.trans_le hyr
  apply Real.rpow_le_rpow (by positivity) _ hnu
  apply (div_le_div_iff₀ (by linarith : 0 < 1+y) (by linarith : 0 < 1+r)).mpr
  nlinarith

theorem knotRead_bound (d : Data) (s : Amplitude) (j : Fin 2) (v : Correction) (p : Point) :
    ‖knotRead d s j v p‖ ≤ 4 * ‖euclideanState (correctionValue v (fermiExtension d s j p))‖ := by
  have hf := (frameRead_bound _ (fermi_frame_entries d s j (p 0)) v.1 (fermiExtension d s j p)).trans
    (mul_le_mul_of_nonneg_left (correction_fst_le_euclidean v _) (by norm_num : (0:ℝ)≤4))
  have hs := (frameRead_bound _ (fermi_frame_entries d s j (p 0)) v.2 (fermiExtension d s j p)).trans
    (mul_le_mul_of_nonneg_left (correction_snd_le_euclidean v _) (by norm_num : (0:ℝ)≤4))
  exact max_le hf hs

/-- The correction vanishes in the literal K1 read on the FULL open
hemisphere. Constants and the radial threshold are uniform as its height
direction approaches zero. No angular cutoff is introduced. -/
theorem knot_correction_zero (d : Data) (hd : ValidData d) (s : Amplitude)
    (v : Correction) (nu : ℝ) (hnu : 0 < nu) (hc : CompactHeightControl v nu)
    (j : Fin 2) (l u : ℝ) :
    TendstoUniformlyOn (fun r q => (r*q.2 2) • knotRead d s j v (knotPoint d j r q))
      (fun _ => 0) (𝓝[>] 0) (Icc l u ×ˢ hemisphere) := by
  obtain ⟨K,hK,hwin⟩ := knot_physical_window d hd s j l u
  obtain ⟨C,hC,eta,heta,hb⟩ := hc K hK
  apply uniform_zero_of_weight_bound _ _ nu (4*C) hnu
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (lt_min heta zero_lt_one)).filter_mono nhdsWithin_le_nhds] with r hr hreta
  intro q hq
  have hr0 : 0 < r := hr
  have hr1 : r ≤ 1 := (hreta.trans_le (min_le_right _ _)).le
  have hry : 0 < r*q.2 2 := mul_pos hr0 hq.2.2
  have hyr : r*q.2 2 ≤ r := by
    have hh := (abs_le.mp (hemisphere_component_bound q.2 hq.2 2)).2
    nlinarith
  let p := knotPoint d j r q
  let P := fermiExtension d s j p
  have hPy : P 3 = r*q.2 2 := rfl
  have hbP := hb P hry (hwin r hr0 hr1 q hq)
    (show P 3 < eta by rw [hPy]; exact hyr.trans_lt (hreta.trans_le (min_le_left _ _)))
  rw [hPy] at hbP
  have hread := knotRead_bound d s j v p
  have hw := weight_mono_height nu (r*q.2 2) r hnu.le hry hyr
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hry]
  calc
    _ ≤ 4 * (r*q.2 2 * ‖euclideanState (correctionValue v P)‖) := by
      nlinarith [mul_le_mul_of_nonneg_left hread hry.le]
    _ ≤ 4*(C*weight nu (r*q.2 2)) := mul_le_mul_of_nonneg_left hbP (by norm_num)
    _ ≤ 4*C*weight nu r := by nlinarith [mul_le_mul_of_nonneg_left hw hC]

theorem knotRead_add (d : Data) (s : Amplitude) (j : Fin 2) (B v : Correction) (p : Point) :
    knotRead d s j (addCorrection B v) p = knotRead d s j B p + knotRead d s j v p := by
  apply Prod.ext <;> ext a k <;>
    simp [knotRead,addCorrection,frameRead,mul_add,Finset.sum_add_distrib]

/-- Preserve the exact signed knot-model limit of a supplied background.
The background's K1 and the correction's explicit pointwise control remain
visible hypotheses; this is not a standalone proof of actual KW existence. -/
theorem K1_add_of_control (d : Data) (hd : ValidData d) (s : Amplitude)
    (B v : Correction) (nu : ℝ) (hnu : 0 < nu) (hc : CompactHeightControl v nu)
    (hB : K1 d s B) : K1 d s (addCorrection B v) := by
  intro j l u hlu
  simpa [knotRead_add,add_sub_right_comm,smul_add,Pi.add_def] using
    (hB j l u hlu).add (knot_correction_zero d hd s v nu hnu hc j l u)

end KWA3BoundaryDecayKnot
