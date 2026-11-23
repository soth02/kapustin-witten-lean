import Input3InfiniteProfiles
import Input3UniformModes

open MeasureTheory Set Filter
open scoped Interval
open GmOffDiagSym159 Input3SeparatedKernel Input3ModeJump
noncomputable section
namespace Input3InfiniteGreen

theorem interval_growth {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ i y, y ∈ Icc a b → ∀ n k l, ‖coeff i y s n k l‖ ≤ C * weight n := by
  let c := min (min a (4-b)) 1
  have hc : 0 < c := lt_min (lt_min ha (sub_pos.mpr hb)) zero_lt_one
  have hc2 : c < 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hca : c ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hcb : c ≤ 4-b := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨C, hC, H⟩ := Input3UniformModes.entry_growth c hc hc2
  exact ⟨C,hC,fun i y hy => H i y s (hca.trans hy.1) (by linarith [hy.2])
    (hca.trans has.le) (by linarith)⟩

theorem regular_heights {a s b : ℝ} (has : a < s) (hsb : s < b) :
    ∀ᵐ y ∂volume.restrict (Ι a b), y ∈ Ioo a b ∧ y ≠ s := by
  apply (ae_restrict_iff' measurableSet_uIoc).mpr
  have hns : ∀ᵐ y : ℝ ∂volume, y ≠ s := by simp [ae_iff]
  have hnb : ∀ᵐ y : ℝ ∂volume, y ≠ b := by simp [ae_iff]
  filter_upwards [hns,hnb] with y hys hyb hy
  rw [uIoc_of_le (has.trans hsb).le] at hy
  exact ⟨⟨hy.1,lt_of_le_of_ne hy.2 hyb⟩,hys⟩

theorem read_exchange (i : Fin 5) (u : Lattice → ℝ → ℂ) (w : ℝ → ℂ) (A : Lattice → ℝ)
    {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4) (k l : Fin 24)
    (hA : ∀ n, 0 ≤ A n) (hU : Summable fun n => weight n * A n)
    (hu : ∀ n y, y ∈ Icc a b → ‖u n y‖ ≤ A n) (W : ℝ) (hW : 0 ≤ W)
    (hw : ∀ y ∈ Icc a b, ‖w y‖ ≤ W)
    (hi : ∀ n, IntervalIntegrable (fun y => w y * characterRead i n s k l y * u n y) volume a b) :
    IntervalIntegrable (fun y => w y * read i (fun n => u n y) y s k l) volume a b ∧
    HasSum (fun n => ∫ y in a..b, w y * characterRead i n s k l y * u n y)
      (∫ y in a..b, w y * read i (fun n => u n y) y s k l) := by
  obtain ⟨C,hC,hB⟩ := interval_growth ha has hsb hb
  have hsA : Summable A := Summable.of_nonneg_of_le hA
    (fun n => le_mul_of_one_le_left (hA n) (one_le_weight _)) hU
  apply height_exchange (has.trans hsb).le _ _ (fun n => (W*C) * (weight n * A n)) hi
    (hU.mul_left _)
  · filter_upwards [regular_heights has hsb] with y hy
    intro n
    have hr : characterRead i n s k l y = coeff i y s n k l :=
      Input3PhysicalKernel.physical_fourier_recovery i (ha.trans hy.1.1) (hy.1.2.trans hb)
        (ha.trans has) (hsb.trans hb) hy.2 k l n
    rw [norm_mul, norm_mul,hr]
    calc
      _ ≤ (W * (C * weight n)) * A n := mul_le_mul
        (mul_le_mul (hw y (mem_Icc_of_Ioo hy.1)) (hB i y (mem_Icc_of_Ioo hy.1) n k l) (norm_nonneg _) hW)
        (hu n y (mem_Icc_of_Ioo hy.1)) (norm_nonneg _)
        (mul_nonneg hW (mul_nonneg hC.le (zero_le_one.trans (one_le_weight n))))
      _ = _ := by ring
  · filter_upwards [regular_heights has hsb] with y hy
    have hs := (inner i (fun n => u n y) (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => hu n y (mem_Icc_of_Ioo hy.1)) hsA) (ha.trans hy.1.1) (hy.1.2.trans hb)
      (ha.trans has) (hsb.trans hb) hy.2 k l).2
    apply (hs.mul_left (w y)).congr_fun
    intro n
    have hr : characterRead i n s k l y = coeff i y s n k l :=
      Input3PhysicalKernel.physical_fourier_recovery i (ha.trans hy.1.1) (hy.1.2.trans hb)
        (ha.trans has) (hsb.trans hb) hy.2 k l n
    rw [hr]
    ring

end Input3InfiniteGreen
