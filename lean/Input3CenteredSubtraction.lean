import Input3SourceBand
import FprimeCore255

set_option autoImplicit false
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3HolderRadial
open scoped Topology
namespace Input3SourceBand

noncomputable def horizontal (p : Point) : Space := fun j => p j.castSucc
noncomputable def centered (p : Point) (s : ℝ) (r : Space) := pt (horizontal p-r) s

theorem continuous_pt : Continuous (fun z : ℝ × Space => pt z.2 z.1) := by
  apply continuous_pi
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [pt,Fin.snoc_last] using (continuous_fst : Continuous (Prod.fst : ℝ × Space → ℝ))
  · simpa only [pt,Fin.snoc_castSucc] using (continuous_apply j).comp
      (continuous_snd : Continuous (Prod.snd : ℝ × Space → Space))

theorem continuous_centered (p : Point) : Continuous (fun z : ℝ × Space => centered p z.1 z.2) :=
  continuous_pt.comp (continuous_fst.prodMk (continuous_const.sub continuous_snd))

theorem centered_dist (p : Point) (s : ℝ) (r : Space) :
    dist (centered p s r) p ≤ ‖r‖ + |s-p 3| := by
  rw [dist_eq_norm,pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _))]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change ‖centered p s r 3 - p 3‖ ≤ ‖r‖ + |s-p 3|
    rw [centered,pt_height,Real.norm_eq_abs]
    exact le_add_of_nonneg_left (norm_nonneg _)
  · simpa [centered,pt,horizontal,sub_sub_cancel_left] using
      (norm_le_pi_norm r j).trans (le_add_of_nonneg_right (abs_nonneg (s-p 3)))

theorem open_cell : IsOpen (KWMW268.Q0box 0) := by
  have hh : IsOpen {p : Point | ∀ j : Fin 3, p j.castSucc ∈ Ioo (-KWMW268.a 0) (KWMW268.a 0)} := by
    rw [Set.setOf_forall]; exact isOpen_iInter_of_finite (fun j => isOpen_Ioo.preimage (continuous_apply j.castSucc))
  exact hh.inter (isOpen_Ioo.preimage (continuous_apply (3 : Fin 4)))

/-- For every evaluation point in the open cell of 920, the original
RhoBound supplies the centered subtraction estimate on a compact height band. -/
theorem centered_holder {h : Point → KWFmu370.St} (hc : ContinuousOn h KWMW272.Slab)
    {C : ℝ} (hC : 0 ≤ C) (hR : KWFprime255.RhoBound C h)
    {p : Point} (hp : p ∈ KWMW268.Q0box 0)
    {a b : ℝ} (ha : 0 < a) (hb : b < 4) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ s ∈ Icc a b, ∀ r ∈ CubeOrthogonality1160.Q 3,
      ‖h (centered p s r) - h p‖ ≤ H * (‖r‖+|s-p 3|)^(1/3:ℝ) := by
  let K := Icc a b ×ˢ univ.pi (fun _ : Fin 3 => Icc (-3:ℝ) 3)
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ_pi (fun _ => isCompact_Icc))
  have hcont : ContinuousOn (fun z : ℝ × Space => h (centered p z.1 z.2) - h p) K := by
    apply ContinuousOn.sub _ continuousOn_const
    apply hc.comp (continuous_centered p).continuousOn
    intro z hz
    exact (pt_slab _ _).mpr ⟨ha.trans_le hz.1.1,hz.1.2.trans_lt hb⟩
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn hcont
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhds_iff.mp (open_cell.mem_nhds hp)
  let δ := min ρ (p 3/2)
  have hy : 0 < p 3 := hp.2.1
  have hδ : 0 < δ := lt_min hρ (half_pos hy)
  let A := C/(p 3)^(1/3:ℝ)
  let B := (max M 0)/δ^(1/3:ℝ)
  have hA : 0 ≤ A := div_nonneg hC (Real.rpow_nonneg hy.le _)
  have hB : 0 ≤ B := div_nonneg (le_max_right _ _) (Real.rpow_nonneg hδ.le _)
  refine ⟨max A B,hA.trans (le_max_left _ _),?_⟩
  intro s hs r hr
  let d := ‖r‖+|s-p 3|
  have hd : 0 ≤ d := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hpow : 0 ≤ d^(1/3:ℝ) := Real.rpow_nonneg hd _
  have hdist := centered_dist p s r
  by_cases hlt : d < δ
  · have hnear : dist p (centered p s r) < δ := by rw [dist_comm]; exact hdist.trans_lt hlt
    have hq : centered p s r ∈ KWMW268.Q0box 0 :=
      hball (hdist.trans_lt (hlt.trans_le (min_le_left _ _)))
    have hH := hR.2 p hp _ hq (hnear.le.trans (min_le_right _ _))
    rw [norm_sub_rev,dist_comm,Real.div_rpow dist_nonneg hy.le] at hH
    apply hH.trans
    calc
      _ ≤ C * (d^(1/3:ℝ) / (p 3)^(1/3:ℝ)) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (Real.rpow_le_rpow dist_nonneg hdist (by norm_num)) (Real.rpow_nonneg hy.le _)) hC
      _ = A * d^(1/3:ℝ) := by unfold A; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hpow
  · apply (hM (s,r) ⟨hs,CubeOrthogonality1160.Q_subset 3 hr⟩).trans
    have hpos := Real.rpow_pos_of_pos hδ (1/3:ℝ)
    calc
      M ≤ max M 0 := le_max_left _ _
      _ = B * δ^(1/3:ℝ) := (div_mul_cancel₀ _ hpos.ne').symm
      _ ≤ B * d^(1/3:ℝ) := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ.le (le_of_not_gt hlt) (by norm_num)) hB
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hpow

end Input3SourceBand
