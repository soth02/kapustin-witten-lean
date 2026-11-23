import Seam662
set_option autoImplicit false
noncomputable section
namespace KWHBar662
open KWCoordinateLaplacian KWTargetApproximation KWMinimumTarget KWRootL1eAdapter247 KWScalarEnd124
open KWHBarRoute659

theorem leaf5 : L5 := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem sphere_margin (a M : ℝ) (ha : 0 < a) :
    M + Real.log 4 < 4 * a * (M + Real.log 4 + 1) / (4 * a) -
      3 * a ^ 2 / (4 * a) ^ 2 := by
  have he : 4 * a * (M + Real.log 4 + 1) / (4 * a) -
      3 * a ^ 2 / (4 * a) ^ 2 = M + Real.log 4 + 13 / 16 := by
    field_simp
    <;> ring
  rw [he]
  norm_num

theorem barrier_nonneg (a C B r : ℝ) (ha : 0 < a) (hC : 4 * a ≤ C)
    (hB : 0 ≤ B) (hmargin : B < C / (4 * a) - 3 * a ^ 2 / (4 * a) ^ 2)
    (hr : 4 * a ≤ r) : 0 ≤ C / r - 3 * a ^ 2 / r ^ 2 := by
  have hR : 0 < 4 * a := by positivity
  have hr0 : 0 < r := lt_of_lt_of_le (by linarith) hr
  have hdiv : 3 * a ^ 2 / (4 * a) ^ 2 ≤ C / (4 * a) := by linarith
  have hcross := (div_le_div_iff₀ (sq_pos_of_pos hR) hR).mp hdiv
  have hbase : 3 * a ^ 2 ≤ C * (4 * a) := by
    apply (mul_le_mul_right hR).mp
    nlinarith [hcross]
  have hh : 3 * a ^ 2 ≤ C * r :=
    hbase.trans (mul_le_mul_of_nonneg_left hr (by linarith))
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ (sq_pos_of_pos hr0) hr0).2
  nlinarith [mul_le_mul_of_nonneg_right hh hr0.le]

/-- Exact frozen Contract. No analytic leaf or new Prop is discharged by assumption. -/
theorem contract659 : KWHBarRoute659.Contract := by
  intro h1 h2 h3 h4 h5 d hd hs
  have ha : 0 < d.a := hd.1
  obtain ⟨M, hM, hS2⟩ := hs.2.2.1
  let C : ℝ := 4 * d.a * (M + Real.log 4 + 1)
  have hlog : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hC : 4 * d.a ≤ C := by dsimp [C]; nlinarith
  have hR : 0 < 4 * d.a := by positivity
  have hmargin : M + Real.log 4 < C / (4 * d.a) -
      3 * d.a ^ 2 / (4 * d.a) ^ 2 := sphere_margin d.a M ha
  obtain ⟨hvp, hvm, hsign⟩ := h1 d C hs ha hC
  have hu : ContinuousOn d.scalar
      {p : Point | 0 < p.2.2 ∧ 4 * d.a ≤ rad p.1 p.2.1 p.2.2} :=
    hs.1.continuousOn.mono (fun _ hp => hp.1)
  have hsub : {p : Point | 0 < p.2.2 ∧ 4 * d.a ≤ rad p.1 p.2.1 p.2.2} ⊆
      {p : Point | 0 < p.2.2 ∧ 0 < rad p.1 p.2.1 p.2.2} :=
    fun _ hp => ⟨hp.1, lt_of_lt_of_le hR hp.2⟩
  have hbound := h2 d M ha hM hS2
  have hface := h3 d M hs ha hM hS2
  have hplus := exterior_nonpositive h4
    (fun p : Point => d.scalar p - (u2 p.1 p.2.1 p.2.2 +
      (C / rad p.1 p.2.1 p.2.2 - 3 * d.a ^ 2 / rad p.1 p.2.1 p.2.2 ^ 2)))
    (4 * d.a) hR (hu.sub (hvp.mono hsub))
    (by
      refine ⟨M + Real.log 4, ?_⟩
      intro p hy hr
      have hb := (abs_le.mp (hbound p hy hr)).2
      have hg := barrier_nonneg d.a C (M + Real.log 4) _ ha hC (by linarith) hmargin hr
      linarith)
    (by
      intro q hq
      exact (hface q hq).mono (fun p hp hy hr => (hp hy hr).1))
    (by
      intro p hy hr hp
      exact (hsign p hy hr).1 (by linarith))
  have hminus := exterior_nonpositive h4
    (fun p : Point => (u2 p.1 p.2.1 p.2.2 -
      (C / rad p.1 p.2.1 p.2.2 - 3 * d.a ^ 2 / rad p.1 p.2.1 p.2.2 ^ 2)) - d.scalar p)
    (4 * d.a) hR ((hvm.mono hsub).sub hu)
    (by
      refine ⟨M + Real.log 4, ?_⟩
      intro p hy hr
      have hb := (abs_le.mp (hbound p hy hr)).1
      have hg := barrier_nonneg d.a C (M + Real.log 4) _ ha hC (by linarith) hmargin hr
      linarith)
    (by
      intro q hq
      exact (hface q hq).mono (fun p hp hy hr => (hp hy hr).2))
    (by
      intro p hy hr hp
      exact (hsign p hy hr).2 (by linarith))
  refine ⟨4 * d.a, M + Real.log 4 + 1, le_rfl, ?_⟩
  intro x w y hy hr
  rw [h5.1]
  have hp := hplus (x,w,y) hy hr
  have hm := hminus (x,w,y) hy hr
  have hsq : 0 ≤ 3 * d.a ^ 2 / rad x w y ^ 2 := by positivity
  have he : (M + Real.log 4 + 1) * (4 * d.a) = C := by dsimp [C]; ring
  rw [he]
  apply abs_le.mpr
  constructor <;> dsimp at hp hm <;> linarith

theorem leaf6_of_leaves (h1 : L1) (h2 : L2) (h3 : L3) (h4 : L4) : L6 :=
  contract659 h1 h2 h3 h4 leaf5

theorem hgrad_consumer (h1 : L1) (h2 : L2) (h3 : L3) (h4 : L4)
    (hGT : KWHGradGT313.GT231) (d : Data) (hd : ValidData d) (hs : ScalarData d) :
    KWRootTailDecayHGrad289.HGRAD d :=
  KWHGrad651.hgrad_of_hBar d hd hs hGT (leaf6_of_leaves h1 h2 h3 h4 d hd hs)
end KWHBar662
