import Input3CubeIntegration
import Input3InfinitePacked

open MeasureTheory Set
open GmOffDiagOverlap159 Input3SeparatedKernel CubeOrthogonality1160
noncomputable section
namespace Input3LocalFourierL2

theorem phase_neg (n : Lattice) (r : Tangent) : (starRingEnd ℂ) (phase 3 n r) = phase 3 (-n) r := by
  simp only [← phase_eq, ephase, ← Complex.exp_conj]
  congr 1
  norm_num [Finset.sum_neg_distrib]
  left
  congr 1
  exact Complex.conj_ofReal (3:ℝ)

private theorem raw_series (b : Lattice → ℂ) (hb : Summable fun n => ‖b n‖) (r : Tangent) :
    HasSum (fun n => (1/216:ℂ) * (ephase r n * b n)) (F216 b r) := by
  have hs : Summable (fun n => ephase r n * b n) := Summable.of_norm_bounded _ hb (by simp [norm_mul, phase_norm])
  exact hs.hasSum.mul_left _

theorem synth_cont (b : Lattice → ℂ) (hb : Summable fun n => ‖b n‖) : Continuous (F216 b) := by
  have hc : Continuous (fun r : Tangent => ∑' n, (1/216:ℂ) * (ephase r n * b n)) := by
    apply continuous_tsum (u := fun n => ‖(1/216:ℂ)‖ * ‖b n‖)
    · intro n
      simp only [phase_eq]
      exact continuous_const.mul ((continuous_phase 3 n).mul continuous_const)
    · exact hb.mul_left _
    · simp only [norm_mul, phase_norm, one_mul, le_refl, implies_true]
  exact hc.congr fun r => (raw_series b hb r).tsum_eq

theorem recover (b : Lattice → ℂ) (hb : Summable fun n => ‖b n‖) (m : Lattice) :
    (∫ r in Q 3, (starRingEnd ℂ) (phase 3 m r) * F216 b r) = b m := by
  let c (r : Tangent) := (starRingEnd ℂ) (phase 3 m r)
  let f (n : Lattice) (r : Tangent) := c r * ((1/216:ℂ)*(ephase r n * b n))
  let u (n : Lattice) := ‖(1/216:ℂ)‖ * ‖b n‖
  have hu : Summable u := hb.mul_left _
  have hcn (r : Tangent) : ‖c r‖ = 1 := by simp only [c, Complex.norm_conj, ← phase_eq, phase_norm]
  have hcont (n : Lattice) : Continuous (f n) := by
    simp only [f,c,phase_eq]
    exact (Complex.continuous_conj.comp (continuous_phase 3 m)).mul
      (continuous_const.mul ((continuous_phase 3 n).mul continuous_const))
  have hs := MeasureTheory.hasSum_integral_of_dominated_convergence (μ := volume.restrict (Q 3)) (F := f)
    (f := fun r => c r * F216 b r) (fun n _ => u n)
    (fun n => (hcont n).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall fun r => by simp [f,u,norm_mul,hcn,phase_norm])
    (Filter.Eventually.of_forall (fun _ => hu)) (integrableOn_Q_of_continuous 3 continuous_const)
    (Filter.Eventually.of_forall fun r => (raw_series b hb r).mul_left (c r))
  have single (n : Lattice) : (∫ r in Q 3, f n r) = if m = n then b n else 0 := by
    have he : (fun r => f n r) = fun r => ((1/216:ℂ)*b n) * (c r * phase 3 n r) := by
      funext r
      simp only [f,phase_eq]
      ring
    rw [he,integral_const_mul]
    have ho := integral_conj_phase_mul_phase 3 (by norm_num) m n
    dsimp only [c]
    rw [ho]
    split_ifs <;> norm_num
    ring
  rw [← hs.tsum_eq]
  simp_rw [single]
  rw [tsum_eq_single m]
  · simp
  · intro n hn; simp [Ne.symm hn]

/-- Original unnormalized period-six cube, normalized synthesis with factor 1/216. -/
theorem parseval (b : Lattice → ℂ) (hb : Summable fun n => ‖b n‖) :
    (∫ r in Q 3, ‖F216 b r‖^2) = (1/216:ℝ) * ∑' n, ‖b n‖^2 := by
  have hp (r : Tangent) (j : Fin 3) : F216 b (r + Pi.single j 6) = F216 b r := by
    unfold F216
    simp only [phase_eq,Input3SmoothPeriodicTests.period_phase _ r j]
  have hs := Input3CubeTorus.cube_parseval (F216 b) (synth_cont b hb) hp
  have hr := ((Equiv.neg Lattice).hasSum_iff (f := fun n => ‖Input3SmoothPeriodicTests.coefficient (F216 b) n‖^2)).2 hs
  have he (n : Lattice) : Input3SmoothPeriodicTests.coefficient (F216 b) (-n) = (1/216:ℂ)*b n := by
    unfold Input3SmoothPeriodicTests.coefficient
    simp_rw [← phase_neg, recover b hb n]
  have ht := (hr.mul_left ((216:ℝ)^2)).tsum_eq
  change (∑' n : Lattice, (216:ℝ)^2 * ‖Input3SmoothPeriodicTests.coefficient (F216 b) (-n)‖^2) = _ at ht
  simp_rw [he,norm_mul,mul_pow] at ht
  have hnorm : ‖(1/216:ℂ)‖ = (1/216:ℝ) := by norm_num [norm_div]
  rw [hnorm] at ht
  have h216 : ∀ x : ℝ, (216:ℝ)^2 * ((1/216)^2*x) = x := by intro x; ring
  simp_rw [h216] at ht
  linarith

end Input3LocalFourierL2
