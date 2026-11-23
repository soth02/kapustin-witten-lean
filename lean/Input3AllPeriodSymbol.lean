import Input3VerticalODE
import Carriers268
import CubeOrthogonality1160

open Set MeasureTheory GmOffDiagSym159 Input3SeparatedKernel KWMW268
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

def scale (k : ℕ) : ℝ := 3 / a k
def frequency (k : ℕ) (n : Lattice) (j : Fin 3) : ℝ := Real.pi * (n j : ℝ) / a k
def radius (k : ℕ) (n : Lattice) := scale k * lam n
def symbol (k : ℕ) (n : Lattice) : M24 := (-Complex.I) • ∑ j : Fin 3, (frequency k n j : ℂ) • Jc j
def generator (k : ℕ) (n : Lattice) (y : ℝ) : M24 := ((y⁻¹ : ℝ) : ℂ) • Ac + symbol k n

theorem scale_pos (k : ℕ) : 0 < scale k := div_pos (by norm_num) (a_pos k)
theorem frequency_scale (k : ℕ) (n : Lattice) (j : Fin 3) : frequency k n j = scale k * xi n j := by
  unfold frequency scale xi
  ring
theorem radius_pos (k : ℕ) {n : Lattice} (hn : n≠0) : 0 < radius k n :=
  mul_pos (scale_pos k) (GmOffDiagJump166.lam_pos166 n hn)
theorem radius_sq (k : ℕ) (n : Lattice) : radius k n ^ 2 = ∑ j : Fin 3, frequency k n j ^ 2 := by
  simp only [radius,mul_pow,lam,Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg (xi n j)),
    frequency_scale,Finset.mul_sum]
theorem symbol_scale (k : ℕ) (n : Lattice) : symbol k n = ((scale k : ℝ) : ℂ) • Hn n := by
  simp only [symbol,Hn,frequency_scale,Complex.ofReal_mul,mul_smul,←Finset.smul_sum]
  exact smul_comm _ _ _
theorem direction (k : ℕ) (n : Lattice) : (((radius k n)⁻¹ : ℝ) : ℂ) • symbol k n = Tn n := by
  rw [symbol_scale,Tn,radius,mul_inv_rev,Complex.ofReal_mul,smul_smul]
  have e : (lam n)⁻¹ * (scale k)⁻¹ * scale k = (lam n)⁻¹ := by
    rw [mul_assoc,inv_mul_cancel₀ (scale_pos k).ne',mul_one]
  congr 1
  exact_mod_cast e
theorem generator_mul (k : ℕ) (n : Lattice) {y : ℝ} (hy : 0<y) (P : M24) :
    generator k n y * P = ((scale k : ℝ):ℂ) • (((((scale k*y)⁻¹ : ℝ):ℂ)) • mult 4 P n (scale k*y)) := by
  rw [generator,symbol_scale,(mult159 ..).2.2.2.2,add_mul,add_mul]
  simp only [Matrix.smul_mul,smul_add,smul_smul,Complex.ofReal_mul,Complex.ofReal_inv]
  have hs : ((scale k : ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (scale_pos k).ne'
  have ht : (y:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hy.ne'
  congr 1 <;> congr 1 <;> field_simp

theorem zero_scale : scale 0=1 := by norm_num [scale,a]
theorem radius_at_zero (n : Lattice) : radius 0 n=lam n := by rw [radius,zero_scale,one_mul]
theorem symbol_at_zero (n : Lattice) : symbol 0 n=Hn n := by rw [symbol_scale,zero_scale]; simp
theorem nonzero_period_control :
    frequency 1 (Pi.single (0 : Fin 3) (1 : ℤ)) 0 = Real.pi/4 ∧
    frequency 1 (Pi.single (0 : Fin 3) (1 : ℤ)) 0 ≠ xi (Pi.single (0 : Fin 3) (1 : ℤ)) 0 := by
  have e : frequency 1 (Pi.single (0 : Fin 3) (1 : ℤ)) 0 = Real.pi/4 := by norm_num [frequency,a]
  exact ⟨e,by rw [e,xi_e0_zero]; linarith [Real.pi_pos]⟩

end Input3AllPeriod
