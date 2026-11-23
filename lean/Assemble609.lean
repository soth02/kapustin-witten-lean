import HGrad609
import Grad609
import Shell609
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Topology
namespace KWHGrad609
open KWP7Ball459

/-- 578 S2-S4 with r = 1 - 2h (admissible radius; no tangent-ball exhaustion needed),
conditional on the NAMED residual SolidBallMean578 (602 review: this binder is (ii)). -/
theorem core_step (hMV : SolidBallMean578) (v : Space → ℝ) (M : ℝ) (hB : HarmonicBall v)
    (hbd : ∀ x ∈ Metric.closedBall (0 : Space) 1, |v x| ≤ M) (e : Space) (he : ‖e‖ = 1)
    (h : ℝ) (h0 : 0 < h) (h1 : h < 1 / 4) :
    |v (h • e) - v 0| * (1 - 2 * h) ^ 3 ≤ M * ((1 - 2 * h + h) ^ 3 - (1 - 2 * h) ^ 3) := by
  set r := 1 - 2 * h with hrdef
  have hr : 0 < r := by rw [hrdef]; linarith
  set A := Metric.ball (0 : Space) r
  set B := Metric.ball (h • e) r
  have hhe : ‖h • e‖ = h := by rw [norm_smul, he, Real.norm_eq_abs, abs_of_pos h0, mul_one]
  have hMA := hMV v hB 0 r hr (by simp; linarith)
  have hMB := hMV v hB (h • e) r hr (by rw [hhe]; linarith)
  have hW : (volume (Metric.ball (0 : Space) 1)).toReal > 0 :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space) one_pos).ne' measure_ball_lt_top.ne
  have hvA : (volume A).toReal = r ^ 3 * (volume (Metric.ball (0 : Space) 1)).toReal :=
    vol_ball 0 r hr.le
  have hvB : (volume B).toReal = r ^ 3 * (volume (Metric.ball (0 : Space) 1)).toReal :=
    vol_ball (h • e) r hr.le
  have hAc : A ⊆ Metric.closedBall 0 1 := by
    intro x hx
    simp only [A, Metric.mem_ball, dist_zero_right] at hx
    simp only [Metric.mem_closedBall, dist_zero_right]; linarith
  have hBc : B ⊆ Metric.closedBall 0 1 := by
    intro x hx
    simp only [B, Metric.mem_ball, dist_eq_norm] at hx
    simp only [Metric.mem_closedBall, dist_zero_right]
    have := norm_le_norm_add_norm_sub' x (h • e)
    have : ‖x‖ ≤ ‖h • e‖ + ‖x - h • e‖ := by
      calc ‖x‖ = ‖h • e + (x - h • e)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    linarith
  have hint : IntegrableOn v (Metric.closedBall (0 : Space) 1) volume :=
    hB.1.integrableOn_compact (isCompact_closedBall 0 1)
  have hIA := integral_inter_add_diff (μ := volume) (f := v) (measurableSet_ball (x := h • e) (ε := r))
    (hint.mono_set hAc)
  have hIB := integral_inter_add_diff (μ := volume) (f := v) (measurableSet_ball (x := (0 : Space)) (ε := r))
    (hint.mono_set hBc)
  have hmA := measureReal_inter_add_diff (μ := volume) (s := A) (measurableSet_ball (x := h • e) (ε := r))
    measure_ball_lt_top.ne
  have hmB := measureReal_inter_add_diff (μ := volume) (s := B) (measurableSet_ball (x := (0 : Space)) (ε := r))
    measure_ball_lt_top.ne
  rw [Set.inter_comm] at hIB hmB
  have hdiffeq : volume.real (A \ B) = volume.real (B \ A) := by
    have hmA' : (volume (A ∩ B)).toReal + (volume (A \ B)).toReal = (volume A).toReal := by
      simpa only [measureReal_def] using hmA
    have hmB' : (volume (A ∩ B)).toReal + (volume (B \ A)).toReal = (volume B).toReal := by
      simpa only [measureReal_def] using hmB
    have : (volume A).toReal = (volume B).toReal := by rw [hvA, hvB]
    simp only [measureReal_def]
    linarith
  have hfinBA : volume (B \ A) < ⊤ := measure_lt_top_of_subset Set.diff_subset measure_ball_lt_top.ne
  have hfinAB : volume (A \ B) < ⊤ := measure_lt_top_of_subset Set.diff_subset measure_ball_lt_top.ne
  have hbBA := norm_setIntegral_le_of_norm_le_const (f := v) hfinBA
    (fun x hx => by rw [Real.norm_eq_abs]; exact hbd x (hBc hx.1))
  have hbAB := norm_setIntegral_le_of_norm_le_const (f := v) hfinAB
    (fun x hx => by rw [Real.norm_eq_abs]; exact hbd x (hAc hx.1))
  rw [Real.norm_eq_abs] at hbBA hbAB
  -- crescent in the positive half shell
  set S := Metric.ball (0 : Space) (r + h) \ Metric.ball (0 : Space) r
  set P := {x | x ∈ S ∧ 0 < (inner x e : ℝ)}
  have hBAP : B \ A ⊆ P := by
    rintro x ⟨hxB, hxA⟩
    simp only [B, Metric.mem_ball, dist_eq_norm] at hxB
    simp only [A, Metric.mem_ball, dist_zero_right, not_lt] at hxA
    have hc := s3_crescent x e h r he h0 hr.le hxB hxA
    have : ‖x‖ ≤ ‖h • e‖ + ‖x - h • e‖ := by
      calc ‖x‖ = ‖h • e + (x - h • e)‖ := by congr 1; abel
        _ ≤ _ := norm_add_le _ _
    refine ⟨⟨by simp only [Metric.mem_ball, dist_zero_right]; linarith, ?_⟩, by linarith⟩
    simp only [Metric.mem_ball, dist_zero_right, not_lt]; exact hxA
  have hSfin : volume S ≠ ⊤ := (measure_lt_top_of_subset Set.diff_subset measure_ball_lt_top.ne).ne
  have hhalf := half_shell S (measurableSet_ball.diff measurableSet_ball)
    (fun x hx => by
      simp only [S, Set.mem_diff, Metric.mem_ball, dist_zero_right, norm_neg] at hx ⊢
      exact hx) e
  have h2 : (2 * volume P).toReal ≤ (volume S).toReal := ENNReal.toReal_mono hSfin hhalf
  rw [ENNReal.toReal_mul] at h2
  simp only [ENNReal.toReal_ofNat, ← measureReal_def] at h2
  have hPB : volume.real (B \ A) ≤ volume.real P :=
    measureReal_mono hBAP (measure_ne_top_of_subset (fun x hx => hx.1) hSfin)
  have hSval : volume.real S = ((r + h) ^ 3 - r ^ 3) * (volume (Metric.ball (0 : Space) 1)).toReal := by
    rw [measureReal_diff (Metric.ball_subset_ball (by linarith)) measurableSet_ball
      measure_ball_lt_top.ne, measureReal_def, measureReal_def,
      vol_ball 0 (r + h) (by linarith), vol_ball 0 r hr.le]
    ring
  have hkey : (v (h • e) - v 0) * (r ^ 3 * (volume (Metric.ball (0 : Space) 1)).toReal) =
      (∫ x in B \ A, v x) - ∫ x in A \ B, v x := by
    have e1 : ∫ x in B, v x = r ^ 3 * (volume (Metric.ball (0 : Space) 1)).toReal * v (h • e) := by
      rw [hMB, hvB]
    have e2 : ∫ x in A, v x = r ^ 3 * (volume (Metric.ball (0 : Space) 1)).toReal * v 0 := by
      rw [hMA, hvA]
    linarith
  have habs : |v (h • e) - v 0| * (r ^ 3 * (volume (Metric.ball (0 : Space) 1)).toReal) ≤
      M * (((r + h) ^ 3 - r ^ 3) * (volume (Metric.ball (0 : Space) 1)).toReal) := by
    have hpos : 0 ≤ r ^ 3 * (volume (Metric.ball (0 : Space) 1)).toReal := by positivity
    rw [← abs_of_nonneg hpos, ← abs_mul, hkey, ← hSval]
    have hM : 0 ≤ M := (abs_nonneg _).trans (hbd 0 (by simp))
    calc |(∫ x in B \ A, v x) - ∫ x in A \ B, v x|
        ≤ |∫ x in B \ A, v x| + |∫ x in A \ B, v x| := abs_sub _ _
      _ ≤ M * volume.real (B \ A) + M * volume.real (A \ B) := add_le_add hbBA hbAB
      _ = 2 * M * volume.real (B \ A) := by rw [hdiffeq]; ring
      _ ≤ 2 * M * volume.real P := by gcongr
      _ ≤ M * volume.real S := by nlinarith
  have hW' := hW
  nlinarith [abs_nonneg (v (h • e) - v 0)]

end KWHGrad609
