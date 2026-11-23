import Weight449
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace KWSeam449
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHmu396 KWHmu401 KWSeam435S

theorem local_lift_bound (k : ℕ) (mu : ℝ) (x : Point) (hx : x ∈ Slab) :
    ∃ W C, IsOpen W ∧ x ∈ W ∧ W ⊆ Slab ∧ 0 ≤ C ∧
      ∀ (v : HmuSub k mu) (p : Point), p ∈ W \ SeamGrid k →
        ‖fderiv ℝ (lift k (v : MState k)) p‖ ≤ C * ‖mkH k mu v‖ := by
  have hs : IsOpen Slab := (isOpen_lt continuous_const (continuous_apply 3)).inter
    (isOpen_lt (continuous_apply 3) continuous_const)
  have hr : ContinuousAt (fun p : Point => rS (p 3)) x :=
    (rS_contDiff (n := 0)).continuous.continuousAt.comp (continuous_apply 3).continuousAt
  have hw : ContinuousAt (weight mu) x :=
    (weight_smooth mu).continuousOn.continuousAt (hs.mem_nhds hx)
  have hdw : ContinuousAt (fderiv ℝ (weight mu)) x :=
    ((weight_smooth mu).continuousOn_fderiv_of_isOpen hs le_rfl).continuousAt (hs.mem_nhds hx)
  let d := rS (x 3) / 2
  have hd : 0 < d := half_pos (rS_pos hx.1 hx.2)
  let B := ‖weight mu x‖ + ‖fderiv ℝ (weight mu) x‖ + 1
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hb1 : ‖weight mu x‖ < B := by dsimp only [B]; linarith [norm_nonneg (fderiv ℝ (weight mu) x)]
  have hb2 : ‖fderiv ℝ (weight mu) x‖ < B := by dsimp only [B]; linarith [norm_nonneg (weight mu x)]
  have he : ∀ᶠ p in 𝓝 x, p ∈ Slab ∧ d < rS (p 3) ∧
      ‖weight mu p‖ < B ∧ ‖fderiv ℝ (weight mu) p‖ < B := by
    filter_upwards [hs.mem_nhds hx, hr.eventually (lt_mem_nhds (show d < rS (x 3) by dsimp [d]; linarith [rS_pos hx.1 hx.2])),
      hw.norm.eventually (gt_mem_nhds hb1), hdw.norm.eventually (gt_mem_nhds hb2)] with p hp hp1 hp2 hp3
    exact ⟨hp, hp1, hp2, hp3⟩
  obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.mp he
  refine ⟨W, B * (4 / d) + B, hWo, hxW, fun p hp => (hWsub hp).1, by positivity, ?_⟩
  intro v p hp
  obtain ⟨z, q, hq, heq⟩ := translate_cover k p (hWsub hp.1).1 hp.2
  have hh : p 3 = q 3 := by rw [heq, shift_height]
  have hwq : weight mu p = weight mu q := by simp only [weight, hh]
  have hdq : fderiv ℝ (weight mu) p = fderiv ℝ (weight mu) q := by
    rw [heq]
    exact fderiv_shift k z (weight mu) (fun t => by simp only [weight, shift_height]) q
  have hlq : fderiv ℝ (lift k (v : MState k)) p = fderiv ℝ (lift k (v : MState k)) q := by
    rw [heq]
    exact fderiv_shift k z (lift k (v : MState k)) (lift_shift k v z) q
  rw [hlq]
  exact fderiv_lift_bound k mu d B hd v ⟨hq, show d < rS (q 3) from hh ▸ (hWsub hp.1).2.1⟩
    (hwq ▸ (hWsub hp.1).2.2.1.le) (hdq ▸ (hWsub hp.1).2.2.2.le)

theorem offseam_of_cauchy (k : ℕ) (mu : ℝ) (u : ℕ → MState k)
    (hu : ∀ n, u n ∈ HmuS k mu) (hc : CauchySeq (classSeq k mu u hu)) :
    OffSeamChartCauchy k u := by
  intro x hx
  obtain ⟨W, C, hWo, hxW, hWS, hC, hb⟩ := local_lift_bound k mu x hx
  refine ⟨W, hWo, hxW, hWS, ?_⟩
  rw [Metric.uniformCauchySeqOn_iff]
  intro e he
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc (e / (C + 1)) (div_pos he (by linarith))
  refine ⟨N, fun m hm n hn p hp => ?_⟩
  let vm : HmuSub k mu := ⟨u m, hu m⟩
  let vn : HmuSub k mu := ⟨u n, hu n⟩
  have hd (j : ℕ) : DifferentiableAt ℝ (lift k (u j)) p :=
    ((hu j).1 p (hWS hp.1)).differentiableAt
      (((isOpen_lt continuous_const (continuous_apply 3)).inter
        (isOpen_lt (continuous_apply 3) continuous_const)).mem_nhds (hWS hp.1))
  have hsub : lift k ((vm - vn : HmuSub k mu) : MState k) = lift k (u m) - lift k (u n) := by
    funext q
    simp only [lift, Pi.sub_apply, Submodule.coe_sub]
    split_ifs <;> first | rfl | simp only [sub_self]
  have hder : fderiv ℝ (lift k (u m)) p - fderiv ℝ (lift k (u n)) p =
      fderiv ℝ (lift k ((vm - vn : HmuSub k mu) : MState k)) p := by
    rw [hsub]
    exact ((hd m).hasFDerivAt.sub (hd n).hasFDerivAt).fderiv.symm
  have hnrm : ‖mkH k mu (vm - vn)‖ < e / (C + 1) := by
    rw [map_sub, ← dist_eq_norm]
    exact hN m hm n hn
  rw [dist_eq_norm, hder]
  calc
    _ ≤ C * ‖mkH k mu (vm - vn)‖ := hb (vm - vn) p hp
    _ ≤ (C + 1) * ‖mkH k mu (vm - vn)‖ := by nlinarith [norm_nonneg (mkH k mu (vm - vn))]
    _ < (C + 1) * (e / (C + 1)) := mul_lt_mul_of_pos_left hnrm (by linarith)
    _ = e := by field_simp
end KWSeam449
