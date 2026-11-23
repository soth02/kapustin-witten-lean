import Input3WeakTangentialTests
import Input3FiveRowResidual

open MeasureTheory Set
open scoped Interval
open GmOffDiagSym159 Input3SeparatedKernel Input3InfiniteGreen Input3ModeJump Input3FiveRowResidual
noncomputable section
namespace Input3FullWeak

theorem read_residual (c : Lattice → ℂ) (hc : Summable fun n => ‖c n‖)
    {y s : ℝ} (hy : 0 < y) (hy4 : y < 4) (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) :
    residual (fun i k l => read i c y s k l) = 0 := by
  let B (n : Lattice) (i : Fin 5) := coeff i y s n
  let g (i : Fin 5) : M24 := fun k l => read i c y s k l
  have row (i : Fin 5) : HasSum (fun n => c n • B n i) (g i) := by
    apply Pi.hasSum.mpr; intro k
    apply Pi.hasSum.mpr; intro l
    exact (inner i c hc hy hy4 hs hs4 hne k l).2
  have ht : HasSum (fun n => residual (fun i => c n • B n i)) (residual g) :=
    ((row 4).sub ((row 0).mul_left Ac)).add
      ((((row 1).mul_left (Jc 0)).add ((row 2).mul_left (Jc 1))).add ((row 3).mul_left (Jc 2)))
  have hz (n : Lattice) : residual (fun i => c n • B n i) = 0 := by
    have eq : residual (B n) = 0 :=
      Input3PhysicalKernel.symbol_residual (if s ≤ y then kPlus n y s else kMinus n y s) n y
    simpa only [Input3FiveRowResidual.residual, mul_smul_comm, smul_add, smul_sub, smul_zero] using congrArg (c n • ·) eq
  simp_rw [hz] at ht
  exact ht.unique hasSum_zero

def weighted (i : Fin 5) (φ : Lattice → ℝ → ℂ) (s y : ℝ) : M24 := fun k l =>
  ((y⁻¹ : ℝ) : ℂ) * read i (fun n => φ n y) y s k l

def integrated (i : Fin 5) (φ : Lattice → ℝ → ℂ) (a s b : ℝ) : M24 := fun k l =>
  ∫ y in a..b, weighted i φ s y k l

theorem weighted_integrable {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A) (i : Fin 5) (k l : Fin 24) :
    IntervalIntegrable (fun y => weighted i φ s y k l) volume a b := by
  have hInv : ContinuousOn (fun y : ℝ => ((y⁻¹ : ℝ) : ℂ)) [[a,b]] :=
    Complex.continuous_ofReal.continuousOn.comp (continuousOn_id.inv₀ (by
      intro y hy
      rw [uIcc_of_le (has.trans hsb).le] at hy
      exact (ha.trans_le hy.1).ne')) (fun _ _ => mem_univ _)
  exact (read_exchange i φ (fun y => ((y⁻¹ : ℝ) : ℂ)) A ha has hsb hb k l
    T.nonneg T.summable (fun n y hy => (le_add_of_nonneg_right (norm_nonneg _)).trans (T.bound n y hy))
    a⁻¹ (inv_nonneg.mpr ha.le) (by
      intro y hy
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha.trans_le hy.1))]
      simpa only [one_div] using one_div_le_one_div_of_le ha hy.1) (fun n =>
        ((read_integrable i n ha has hsb hb.le k l).continuousOn_mul hInv).mul_continuousOn
          (T.smooth n).continuous.continuousOn)).1

theorem integrated_residual {a s b : ℝ} (ha : 0 < a) (has : a < s) (hsb : s < b) (hb : b < 4)
    {φ : Lattice → ℝ → ℂ} {A : Lattice → ℝ} (T : Test a b φ A) :
    integrated 4 φ a s b = Ac * integrated 0 φ a s b -
      (Jc 0 * integrated 1 φ a s b + Jc 1 * integrated 2 φ a s b + Jc 2 * integrated 3 φ a s b) := by
  ext k l
  let R (i : Fin 5) (y : ℝ) := weighted i φ s y
  have hi (P : M24) (i : Fin 5) : IntervalIntegrable (fun y => (P * R i y) k l) volume a b := by
    simpa only [Matrix.mul_apply, Finset.sum_apply] using
      IntervalIntegrable.sum Finset.univ (fun h _ => (weighted_integrable ha has hsb hb T i h l).const_mul (P k h))
  have hmi (P : M24) (i : Fin 5) : (∫ y in a..b, (P * R i y) k l) = (P * integrated i φ a s b) k l := by
    simp only [Matrix.mul_apply]
    rw [intervalIntegral.integral_finset_sum (fun h _ => (weighted_integrable ha has hsb hb T i h l).const_mul (P k h))]
    simp only [intervalIntegral.integral_const_mul, integrated]
  have hE : (∫ y in a..b, R 4 y k l) =
      (∫ y in a..b, (Ac * R 0 y) k l - (((Jc 0 * R 1 y) k l + (Jc 1 * R 2 y) k l) + (Jc 2 * R 3 y) k l)) := by
    apply intervalIntegral.integral_congr_ae_restrict
    filter_upwards [regular_heights has hsb] with y hy
    have hz := read_residual _ (T.profile_summable (mem_Icc_of_Ioo hy.1)).1 (ha.trans hy.1.1)
      (hy.1.2.trans hb) (ha.trans has) (hsb.trans hb) hy.2
    have hw : residual (fun i => R i y) = 0 := by
      change residual (fun i => ((y⁻¹ : ℝ) : ℂ) • (fun k l => read i (fun n => φ n y) y s k l : M24)) = 0
      simpa only [Input3FiveRowResidual.residual, mul_smul_comm, smul_add, smul_sub, smul_zero] using congrArg (((y⁻¹ : ℝ) : ℂ) • ·) hz
    have he := congrFun (congrFun hw k) l
    simp only [Input3FiveRowResidual.residual, Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at he
    linear_combination he
  rw [intervalIntegral.integral_sub (hi Ac 0) (((hi (Jc 0) 1).add (hi (Jc 1) 2)).add (hi (Jc 2) 3)),
    intervalIntegral.integral_add ((hi (Jc 0) 1).add (hi (Jc 1) 2)) (hi (Jc 2) 3),
    intervalIntegral.integral_add (hi (Jc 0) 1) (hi (Jc 1) 2)] at hE
  simp_rw [hmi] at hE
  exact hE

end Input3FullWeak
