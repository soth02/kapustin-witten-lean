import Input3SeparatedKernel

open MeasureTheory
open scoped BigOperators
open GmOffDiagOverlap159 Input3SeparatedKernel
set_option autoImplicit false
noncomputable section

namespace Input3KernelPairing

theorem test_pairing (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24)
    (φ : Tangent → ℂ) (hφ : IntegrableOn φ (CubeOrthogonality1160.Q 3)) :
    IntegrableOn (fun r => φ r * kernel i y s r k l) (CubeOrthogonality1160.Q 3) ∧
    HasSum (fun n : Lattice =>
      (1/216 : ℂ) * coeff i y s n k l *
        ∫ r in CubeOrthogonality1160.Q 3, φ r * ephase r n)
      (∫ r in CubeOrthogonality1160.Q 3, φ r * kernel i y s r k l) := by
  let u : Lattice → ℝ := fun n => ‖(1/216 : ℂ)‖ * ‖coeff i y s n k l‖
  let t (n : Lattice) (r : Tangent) := (1/216 : ℂ) * (ephase r n * coeff i y s n k l)
  have hu : Summable u := (summable_coeff i hy hy4 hs hs4 hne k l).mul_left _
  have hnorm (n : Lattice) (r : Tangent) : ‖t n r‖ = u n := by
    simp only [t, u, norm_mul, phase_norm, one_mul]
  have hcont (n : Lattice) : Continuous (t n) := by
    have he : Continuous (fun r => ephase r n) := by
      simpa only [phase_eq] using CubeOrthogonality1160.continuous_phase 3 n
    exact continuous_const.mul (he.mul continuous_const)
  have hser (r : Tangent) : HasSum (fun n => t n r) (kernel i y s r k l) :=
    entry_series i hy hy4 hs hs4 hne k l r
  have hkernel : Continuous (fun r => kernel i y s r k l) := by
    have ht := continuous_tsum (f := t) (u := u) hcont hu (fun n r => (hnorm n r).le)
    exact ht.congr (fun r => (hser r).tsum_eq)
  have hkb (r : Tangent) : ‖kernel i y s r k l‖ ≤ ∑' n, u n := by
    rw [← (hser r).tsum_eq]
    have h := norm_tsum_le_tsum_norm (f := fun n => t n r)
    simpa only [hnorm] using h (by simpa only [hnorm] using hu)
  refine ⟨(hφ.norm.mul_const (∑' n, u n)).mono'
    (hφ.aestronglyMeasurable.mul hkernel.aestronglyMeasurable) (Filter.Eventually.of_forall
      (fun r => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hkb r) (norm_nonneg _))), ?_⟩
  have hp := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (CubeOrthogonality1160.Q 3))
    (F := fun n r => φ r * t n r) (f := fun r => φ r * kernel i y s r k l)
    (fun n r => ‖φ r‖ * u n)
    (fun n => hφ.aestronglyMeasurable.mul (hcont n).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (fun r => by simp only [norm_mul, hnorm, le_refl]))
    (Filter.Eventually.of_forall (fun r => hu.mul_left _))
    (by simp_rw [tsum_mul_left]; exact hφ.norm.mul_const _)
    (Filter.Eventually.of_forall (fun r => (hser r).mul_left _))
  apply hp.congr_fun
  intro n
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun r => by dsimp [t]; ring)

theorem fourier_recovery (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24) (m : Lattice) :
    (∫ r in CubeOrthogonality1160.Q 3,
      (starRingEnd ℂ) (CubeOrthogonality1160.phase 3 m r) * kernel i y s r k l) =
        coeff i y s m k l := by
  let φ := fun r => (starRingEnd ℂ) (CubeOrthogonality1160.phase 3 m r)
  have hφ : IntegrableOn φ (CubeOrthogonality1160.Q 3) :=
    CubeOrthogonality1160.integrableOn_Q_of_continuous 3
      (Complex.continuous_conj.comp (CubeOrthogonality1160.continuous_phase 3 m))
  have h := (test_pairing i hy hy4 hs hs4 hne k l φ hφ).2
  have ho (n : Lattice) :
      (∫ r in CubeOrthogonality1160.Q 3, φ r * ephase r n) = if m=n then (216 : ℂ) else 0 := by
    simp_rw [phase_eq]
    simpa only [φ, show ((((2:ℝ)*3)^3 : ℝ) : ℂ) = 216 by norm_num] using
      CubeOrthogonality1160.integral_conj_phase_mul_phase 3 (by norm_num) m n
  simp_rw [ho] at h
  rw [← h.tsum_eq]
  rw [tsum_eq_single m]
  · simp
    ring
  · intro n hn
    simp [Ne.symm hn]

end Input3KernelPairing
