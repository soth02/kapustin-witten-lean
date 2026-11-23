import Input3PackedPhysicalGreen
import Mathlib.Analysis.Calculus.SmoothSeries

open MeasureTheory Set
open GmOffDiagSym159 Input3SeparatedKernel Input3ModeJump
noncomputable section
namespace Input3InfiniteGreen

def character (n : Lattice) (r : Tangent) : ℂ := (starRingEnd ℂ) (CubeOrthogonality1160.phase 3 n r)

theorem character_norm (n : Lattice) (r : Tangent) : ‖character n r‖ = 1 := by
  simpa only [character, Complex.norm_conj, ← phase_eq] using phase_norm r n

def horizontal (c : Lattice → ℂ) (r : Tangent) : ℂ := ∑' n, c n * character n r

theorem horizontal_hasSum {c : Lattice → ℂ} (hc : Summable fun n => ‖c n‖) (r : Tangent) :
    HasSum (fun n => c n * character n r) (horizontal c r) := by
  apply Summable.hasSum
  apply Summable.of_norm_bounded _ hc
  simp [norm_mul, character_norm]

theorem horizontal_zero (c : Lattice → ℂ) : horizontal c 0 = ∑' n, c n := by
  simp [horizontal, character, CubeOrthogonality1160.phase]

theorem horizontal_continuous {c : Lattice → ℂ} (hc : Summable fun n => ‖c n‖) :
    Continuous (horizontal c) := by
  apply continuous_tsum (u := fun n => ‖c n‖)
  · exact fun n => continuous_const.mul (Complex.continuous_conj.comp (CubeOrthogonality1160.continuous_phase 3 n))
  · exact hc
  · simp [norm_mul, character_norm]

def read (i : Fin 5) (c : Lattice → ℂ) (y s : ℝ) (k l : Fin 24) : ℂ :=
  ∫ r in CubeOrthogonality1160.Q 3, horizontal c r * Input3PhysicalKernel.readout i y s k l r

theorem inner (i : Fin 5) (c : Lattice → ℂ) (hc : Summable fun n => ‖c n‖)
    {y s : ℝ} (hy : 0 < y) (hy4 : y < 4) (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24) :
    IntegrableOn (fun r => horizontal c r * Input3PhysicalKernel.readout i y s k l r) (CubeOrthogonality1160.Q 3) ∧
    HasSum (fun n => c n * coeff i y s n k l) (read i c y s k l) := by
  let K := Input3PhysicalKernel.readout i y s k l
  have hK : IntegrableOn K (CubeOrthogonality1160.Q 3) := by
    have h := inner_integrable i 0 hy hy4 hs hs4 hne k l
    simpa [K, CubeOrthogonality1160.phase] using h
  refine ⟨(Input3PhysicalKernel.physical_test_pairing i hy hy4 hs hs4 hne k l _
    (CubeOrthogonality1160.integrableOn_Q_of_continuous 3 (horizontal_continuous hc))).1, ?_⟩
  let f (n : Lattice) (r : Tangent) := c n * (character n r * K r)
  have hI (n : Lattice) : IntegrableOn (f n) (CubeOrthogonality1160.Q 3) :=
    (inner_integrable i n hy hy4 hs hs4 hne k l).const_mul _
  have lim (r : Tangent) : HasSum (fun n => f n r) (horizontal c r * K r) := by
    simpa only [f, mul_assoc] using (horizontal_hasSum hc r).mul_right (K r)
  have h := MeasureTheory.hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (CubeOrthogonality1160.Q 3)) (F := f)
    (f := fun r => horizontal c r * K r) (fun n r => ‖c n‖ * ‖K r‖)
    (fun n => (hI n).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (fun r => by simp [f, norm_mul, character_norm]))
    (Filter.Eventually.of_forall fun r => hc.mul_right _)
    (by simp_rw [tsum_mul_right]; exact hK.norm.const_mul _)
    (Filter.Eventually.of_forall lim)
  apply h.congr_fun
  intro n
  dsimp only [f]
  rw [MeasureTheory.integral_const_mul]
  exact congrArg (c n * ·) (Input3PhysicalKernel.physical_fourier_recovery i hy hy4 hs hs4 hne k l n).symm

end Input3InfiniteGreen
