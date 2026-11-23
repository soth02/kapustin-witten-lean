import Input3InfiniteExchange

open MeasureTheory Set
open scoped Interval
open GmOffDiagSym159 Input3SeparatedKernel Input3ModeJump
noncomputable section
namespace Input3InfiniteGreen

/-- Test row zero against the actual height derivative of the physical Fourier test. -/
def derivativeRead (φ : Lattice → ℝ → ℂ) (s : ℝ) (k l : Fin 24) (y : ℝ) : ℂ :=
  ∫ r in CubeOrthogonality1160.Q 3, deriv (fun t => horizontal (fun n => φ n t) r) y *
    Input3PhysicalKernel.readout 0 y s k l r

theorem Test.inner_integrals {a b : ℝ} {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A)
    {y s : ℝ} (ha : 0 < a) (hb : b < 4) (hy : y ∈ Ioo a b) (hs : s ∈ Ioo a b) (hne : y ≠ s)
    (k l : Fin 24) :
    IntegrableOn (fun r => deriv (fun t => horizontal (fun n => φ n t) r) y *
      Input3PhysicalKernel.readout 0 y s k l r) (CubeOrthogonality1160.Q 3) ∧
    IntegrableOn (fun r => horizontal (fun n => φ n y) r *
      Input3PhysicalKernel.readout 4 y s k l r) (CubeOrthogonality1160.Q 3) := by
  have d (r : Tangent) := (T.height_derivative hy r).deriv
  simp_rw [d]
  have h := T.profile_summable (mem_Icc_of_Ioo hy)
  exact ⟨(inner _ _ h.2 (ha.trans hy.1) (hy.2.trans hb) (ha.trans hs.1) (hs.2.trans hb) hne _ _).1,
    (inner _ _ h.1 (ha.trans hy.1) (hy.2.trans hb) (ha.trans hs.1) (hs.2.trans hb) hne _ _).1⟩

theorem green {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A) (k l : Fin 24) :
    IntervalIntegrable (derivativeRead φ s k l) volume a b ∧
    IntervalIntegrable (fun y => ((y⁻¹ : ℝ) : ℂ) * read 4 (fun n => φ n y) y s k l) volume a b ∧
    -(∫ y in a..b, derivativeRead φ s k l y) =
      (∫ y in a..b, ((y⁻¹ : ℝ) : ℂ) * read 4 (fun n => φ n y) y s k l) +
        (1 : M24) k l * horizontal (fun n => φ n s) 0 := by
  have hmode n := physical_character_integrable n ha has hsb hb.le k l (φ n) (T.smooth n)
  have hL := read_exchange 0 (fun n => deriv (φ n)) (fun _ => 1) A ha has hsb hb k l
    T.nonneg T.summable (fun n y hy => (le_add_of_nonneg_left (norm_nonneg _)).trans (T.bound n y hy))
    1 zero_le_one (by simp) (by simpa only [one_mul] using fun n => (hmode n).1)
  simp only [one_mul] at hL
  have hR := read_exchange 4 φ (fun y => ((y⁻¹ : ℝ) : ℂ)) A ha has hsb hb k l
    T.nonneg T.summable (fun n y hy => (le_add_of_nonneg_right (norm_nonneg _)).trans (T.bound n y hy))
    a⁻¹ (inv_nonneg.mpr ha.le) (by
      intro y hy
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha.trans_le hy.1))]
      simpa only [one_div] using one_div_le_one_div_of_le ha hy.1) (fun n => (hmode n).2)
  have he : derivativeRead φ s k l =ᵐ[volume.restrict (Ι a b)]
      (fun y => read 0 (fun n => deriv (φ n) y) y s k l) := by
    filter_upwards [regular_heights has hsb] with y hy
    unfold derivativeRead read
    apply MeasureTheory.integral_congr_ae
    exact Filter.Eventually.of_forall fun r => congrArg (· * _) (T.height_derivative hy.1 r).deriv
  refine ⟨hL.1.congr he.symm, hR.1, ?_⟩
  rw [intervalIntegral.integral_congr_ae_restrict he]
  have hsφ := (T.profile_summable (show s ∈ Icc a b from ⟨has.le, hsb.le⟩)).1.of_norm
  have hd : HasSum (fun n => (1 : M24) k l * φ n s) ((1 : M24) k l * horizontal (fun n => φ n s) 0) := by
    rw [horizontal_zero]
    exact hsφ.hasSum.mul_left _
  apply hL.2.neg.unique
  apply (hR.2.add hd).congr_fun
  exact fun n => physical_character_green n ha has hsb hb.le k l (φ n) (T.smooth n) (T.left n) (T.right n)

end Input3InfiniteGreen
