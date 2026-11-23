import Input3ModeJumpSource
import Input3PhysicalIdentification

open MeasureTheory Set
open scoped Interval
open GmOffDiagSym159 Input3SeparatedKernel
noncomputable section

namespace Input3ModeJump

/-- Test the original physical input column and output coordinate on the negative character. -/
def characterRead (i : Fin 5) (n : Lattice) (s : ℝ) (k l : Fin 24) (y : ℝ) : ℂ :=
  ∫ r in CubeOrthogonality1160.Q 3, (starRingEnd ℂ) (CubeOrthogonality1160.phase 3 n r) *
    Input3PhysicalKernel.readout i y s k l r

theorem read_ae (i : Fin 5) (n : Lattice) {a s b : ℝ}
    (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b ≤ 4) (k l : Fin 24) :
    characterRead i n s k l =ᵐ[volume.restrict (Ι a b)]
      (fun y => coeff i y s n k l) := by
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  have hns : ∀ᵐ y : ℝ ∂volume, y ≠ s := by simp [ae_iff]
  have hnb : ∀ᵐ y : ℝ ∂volume, y ≠ b := by simp [ae_iff]
  filter_upwards [hns, hnb] with y hys hyb hy
  rw [uIoc_of_le (has.trans hsb).le] at hy
  exact Input3PhysicalKernel.physical_fourier_recovery i (ha.trans hy.1)
    ((lt_of_le_of_ne hy.2 hyb).trans_le hb) (ha.trans has) (hsb.trans_le hb) hys k l n

/-- The character pairing exists as a cube integral at every separated height in the slab. -/
theorem inner_integrable (i : Fin 5) (n : Lattice) {y s : ℝ}
    (hy : 0 < y) (hy4 : y < 4) (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (k l : Fin 24) :
    IntegrableOn (fun r => (starRingEnd ℂ) (CubeOrthogonality1160.phase 3 n r) *
      Input3PhysicalKernel.readout i y s k l r) (CubeOrthogonality1160.Q 3) :=
  (Input3PhysicalKernel.physical_test_pairing i hy hy4 hs hs4 hne k l _
    (CubeOrthogonality1160.integrableOn_Q_of_continuous 3
      (Complex.continuous_conj.comp (CubeOrthogonality1160.continuous_phase 3 n)))).1

theorem read_integrable (i : Fin 5) (n : Lattice) {a s b : ℝ}
    (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b ≤ 4) (k l : Fin 24) :
    IntervalIntegrable (characterRead i n s k l) volume a b := by
  have branch {K : ℝ × ℝ → M24} (hK : ContinuousOn K (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) :
      Integrable (fun y : ℝ => K (y,s) k l) (volume.restrict (Ι a b)) := by
    have h := hK.comp (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun t : ℝ => (t,s)) [[a,b]] (Ioi 0 ×ˢ Ioi 0) from by
        intro t ht
        rw [uIcc_of_le (has.trans hsb).le] at ht
        exact ⟨ha.trans_le ht.1,ha.trans has⟩)
    have hkl := (continuous_apply l).continuousOn.comp ((continuous_apply k).continuousOn.comp h
      (fun _ _ => mem_univ _)) (fun _ _ => mem_univ _)
    exact intervalIntegrable_iff.mp (hkl.intervalIntegrable (μ := volume))
  have hp := branch (GmKernelContinuity251.mult_kPlus_continuousOn251 i n)
  have hm := branch (GmKernelContinuity251.mult_kMinus_continuousOn251 i n)
  apply IntervalIntegrable.congr _ (read_ae i n ha has hsb hb k l).symm
  rw [intervalIntegrable_iff]
  have hpw := Integrable.piecewise (s := Ici s) measurableSet_Ici hp.integrableOn hm.integrableOn
  apply hpw.congr
  exact Filter.Eventually.of_forall fun y => by
    by_cases ht : s ≤ y <;> simp [Set.piecewise, coeff, ht]

/-- Physical period-six cube and original fibre entries, integrated in height.
    The source, evaluated against the negative character at horizontal displacement zero,
    has exactly the diagonal coefficient of the identity matrix. -/
theorem physical_character_green (n : Lattice) {a s b : ℝ}
    (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b ≤ 4) (k l : Fin 24)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ) (hφa : φ a = 0) (hφb : φ b = 0) :
    -(∫ y in a..b, characterRead 0 n s k l y * deriv φ y) =
      (∫ y in a..b, ((y⁻¹ : ℝ) : ℂ) * characterRead 4 n s k l y * φ y) +
        (1 : M24) k l * φ s := by
  have h0 := read_ae 0 n ha has hsb hb k l
  have h4 := read_ae 4 n ha has hsb hb k l
  rw [intervalIntegral.integral_congr_ae_restrict (h0.mul (Filter.EventuallyEq.rfl (f := deriv φ))),
    intervalIntegral.integral_congr_ae_restrict
      (((Filter.EventuallyEq.rfl (f := fun y : ℝ => ((y⁻¹ : ℝ) : ℂ))).mul h4).mul
        (Filter.EventuallyEq.rfl (f := φ)))]
  exact weak_mode n ha has hsb k l φ hφ hφa hφb

theorem physical_character_integrable (n : Lattice) {a s b : ℝ}
    (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b ≤ 4) (k l : Fin 24)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ 1 φ) :
    IntervalIntegrable (fun y => characterRead 0 n s k l y * deriv φ y) volume a b ∧
    IntervalIntegrable (fun y => ((y⁻¹ : ℝ) : ℂ) * characterRead 4 n s k l y * φ y) volume a b := by
  have hc : ContinuousOn (fun y : ℝ => ((y⁻¹ : ℝ) : ℂ)) [[a,b]] :=
    Complex.continuous_ofReal.continuousOn.comp (continuousOn_id.inv₀ (by
      intro y hy
      rw [uIcc_of_le (has.trans hsb).le] at hy
      exact (ha.trans_le hy.1).ne')) (fun _ _ => mem_univ _)
  exact ⟨(read_integrable 0 n ha has hsb hb k l).mul_continuousOn
      (hφ.continuous_deriv (by norm_num)).continuousOn,
    ((read_integrable 4 n ha has hsb hb k l).continuousOn_mul hc).mul_continuousOn
      hφ.continuous.continuousOn⟩

end Input3ModeJump
