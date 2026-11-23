import Input3AbsoluteParseval
import Input3AllPeriodSeparation
open MeasureTheory Set CubeOrthogonality1160 Input3AllPeriodSeparation
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace Input3ContinuousWindow

def waveSum (a : ℝ) (S : Finset Label) (b : Label → ℂ) (x : Space) : ℂ :=
  ∑ n∈S, b n * phase a n x

def regularized (a : ℝ) (S : Finset Label) (m : Label → ℂ) (f : Space → ℂ) : Space → ℂ :=
  waveSum a S (fun n => m n * coefficient a f (-n))

theorem waveSum_cont (a : ℝ) (S : Finset Label) (b : Label→ℂ) : Continuous (waveSum a S b) :=
  continuous_finset_sum _ fun n _ => continuous_const.mul (continuous_phase a n)

theorem waveSum_per (S : Finset Label) (b : Label→ℂ) (x : Space) (j : Fin 3) :
    waveSum 3 S b (x+Pi.single j 6)=waveSum 3 S b x := by
  simp only [waveSum,Input3SmoothPeriodicTests.period_phase _ x j]

theorem waveSum_coefficient (S : Finset Label) (b : Label→ℂ) (m : Label) :
    coefficient 3 (waveSum 3 S b) (-m) = if m∈S then b m else 0 := by
  classical
  have hi (n : Label) : IntegrableOn (fun r => phase 3 (-m) r*(b n*phase 3 n r)) (Q 3) :=
    integrableOn_Q_of_continuous _ ((continuous_phase _ _).mul (continuous_const.mul (continuous_phase _ _)))
  have e (n : Label) : (∫ r in Q 3, phase 3 (-m) r*(b n*phase 3 n r)) =
      if m=n then (216:ℂ)*b n else 0 := by
    simp_rw [←Input3LocalFourierL2.phase_neg,show ∀ x y z : ℂ, x*(y*z)=y*(x*z) from fun _ _ _ => by ring]
    rw [integral_const_mul,integral_conj_phase_mul_phase 3 (by norm_num)]
    split_ifs <;> norm_num
    ring
  unfold coefficient waveSum
  simp only [Finset.mul_sum,integral_finset_sum S (fun n _ => hi n),e]
  split_ifs with hm
  · rw [Finset.sum_eq_single m]
    · norm_num; ring
    · intro n _ hn; simp [Ne.symm hn]
    · simp [hm]
  · apply Finset.sum_eq_zero
    intro n hn
    simp [show m≠n from fun h => hm (h.symm ▸ hn)]

theorem error_coefficient (S : Finset Label) (m : Label→ℂ) (f : Space→ℂ) (hf : Continuous f) (n : Label) :
    coefficient 3 (fun x => regularized 3 S m f x-f x) (-n) =
      ((if n∈S then m n else 0)-1)*coefficient 3 f (-n) := by
  classical
  have hi (g : Space→ℂ) (hg : Continuous g) : IntegrableOn (fun x => phase 3 (-n) x*g x) (Q 3) :=
    integrableOn_Q_of_continuous _ ((continuous_phase _ _).mul hg)
  have e : coefficient 3 (fun x => regularized 3 S m f x-f x) (-n) =
      coefficient 3 (regularized 3 S m f) (-n)-coefficient 3 f (-n) := by
    unfold coefficient
    simp_rw [mul_sub]
    rw [integral_sub (hi (regularized 3 S m f) (waveSum_cont 3 S _)) (hi f hf),mul_sub]
  rw [e,regularized,waveSum_coefficient]
  split_ifs <;> ring

end Input3ContinuousWindow
