import A3BoundaryDecayOrdinaryFrames
import BentSmoothness

noncomputable section
namespace KWA3BoundaryDecayOrdinary
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWTargetEnergy
open KWA3EuclideanCoordinates KWA3BoundaryDecayControl KWA3BoundaryDecayWeight
open KWA3BoundaryDecayOrdinaryFrames Set Filter
open scoped Topology

/-- The physical collar map sends a compact chart window into a compact
physical boundary window. Its height is exactly the chart height. -/
theorem ordinary_scaled_zero (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (v : Correction) (nu : ℝ) (hnu : 0 < nu)
    (hc : CompactHeightControl v nu) (A : Field)
    (hA : ∀ p, ‖A p‖ ≤ ‖euclideanState (correctionValue v p)‖)
    (K : Set BoundaryPoint) (hK : IsCompact K) :
    TendstoUniformlyOn (fun y q => y • ordinaryRead d s A q y)
      (fun _ => 0) (𝓝[>] 0) K := by
  have hpsi : Continuous (psi d s) :=
    ((KWTargetBentSmoothness.joint_psi_smooth d hd).comp
      (contDiff_const.prodMk contDiff_id)).continuous
  obtain ⟨C,hC,eta,heta,hb⟩ := hc (psi d s '' K) (hK.image hpsi)
  apply uniform_zero_of_weight_bound K _ nu (4*C) hnu
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds heta).filter_mono nhdsWithin_le_nhds] with y hy hyeta
  intro q hq
  have hy0 : 0 < y := hy
  let p := collarMap d s (extendPoint q y)
  have hpy : p 3 = y := rfl
  have hpq : boundaryPoint p = psi d s q := by
    ext i; fin_cases i <;> rfl
  have hp : p ∈ halfSpace := hy0
  have hc0 := hb p hp (hpq ▸ (show psi d s q ∈ psi d s '' K from ⟨q,hq,rfl⟩))
    (hpy ▸ hyeta)
  rw [hpy] at hc0
  have hn := (hg.2.2.2.2.2.2 (boundaryPoint (extendPoint q y))).2
  have ho := frameMatrix4_orthogonal d s (extendPoint q y) hn.1 hn.2.1 hn.2.2
  have hread := (frameRead_bound _ (orthogonal_entry_bound _ ho) A p).trans
    (mul_le_mul_of_nonneg_left (hA p) (by norm_num : (0:ℝ)≤4))
  change ‖y • frameRead _ A p‖ ≤ _
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hy0]
  nlinarith [mul_le_mul_of_nonneg_left hread hy0.le]

theorem ordinary_correction_zero (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (v : Correction) (nu : ℝ) (hnu : 0 < nu)
    (hc : CompactHeightControl v nu) (K : Set BoundaryPoint) (hK : IsCompact K) :
    TendstoUniformlyOn (fun y q => y • ordinaryRead d s v.1 q y)
      (fun _ => 0) (𝓝[>] 0) K ∧
    TendstoUniformlyOn (fun y q => y • ordinaryRead d s v.2 q y)
      (fun _ => 0) (𝓝[>] 0) K :=
  ⟨ordinary_scaled_zero d hd s hg v nu hnu hc v.1 (correction_fst_le_euclidean v) K hK,
   ordinary_scaled_zero d hd s hg v nu hnu hc v.2 (correction_snd_le_euclidean v) K hK⟩

theorem ordinaryRead_add (d : Data) (s : Amplitude) (A B : Field)
    (q : BoundaryPoint) (y : ℝ) :
    ordinaryRead d s (A+B) q y = ordinaryRead d s A q y + ordinaryRead d s B q y := by
  ext a k
  simp [ordinaryRead,frameRead,mul_add,Finset.sum_add_distrib]

theorem O1_add_of_control (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (B v : Correction) (nu : ℝ) (hnu : 0 < nu)
    (hc : CompactHeightControl v nu) (hB : O1 d s B) :
    O1 d s (addCorrection B v) := by
  intro K hK hKo
  obtain ⟨hb2,hb1⟩ := hB K hK hKo
  obtain ⟨hv1,hv2⟩ := ordinary_correction_zero d hd s hg v nu hnu hc K hK
  constructor
  · change TendstoUniformlyOn (fun y q => y • ordinaryRead d s (B.2+v.2) q y) _ _ _
    simp only [ordinaryRead_add,smul_add]
    simpa only [Pi.add_def,add_zero] using hb2.add hv2
  · change TendstoUniformlyOn (fun y q => y • ordinaryRead d s (B.1+v.1) q y) _ _ _
    simp only [ordinaryRead_add,smul_add]
    simpa only [Pi.add_def,add_zero] using hb1.add hv1

end KWA3BoundaryDecayOrdinary
