import Input3AllPeriodDualBlocks

open GmOffDiagSym159 Input3SeparatedKernel
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

theorem generator_zero (k : ℕ) (s : ℝ) : generator k 0 s = ((s⁻¹:ℝ):ℂ) • Ac := by
  rw [generator,symbol_scale,Input3VerticalODE.zero_H,smul_zero,add_zero]

theorem zero_source_plus (k : ℕ) (y : ℝ) {s : ℝ} (hs : 0<s) (u v : Fin 24) :
    HasDerivAt (fun t => kPlus 0 y t u v) (-((kPlus 0 y s * generator k 0 s) u v)) s := by
  have e1 : Ec (-1) * Ac = (-1:ℂ) • Ec (-1) := by simpa only [Nat.cast_one] using (Input3SourceHeight.right_eigen 1 (Or.inl rfl)).2
  have e2 : Ec (-2) * Ac = (-2:ℂ) • Ec (-2) := by simpa only [Nat.cast_ofNat] using (Input3SourceHeight.right_eigen 2 (Or.inr rfl)).2
  have hd := (hasDerivAt_id' s).div_const y
  have h := ((hd.ofReal_comp.mul_const (Ec (-1) u v)).add ((hd.pow 2).ofReal_comp.mul_const (Ec (-2) u v)))
  apply h.congr_deriv
  rw [generator_zero,kPlus_zero,Matrix.mul_smul,add_mul,Matrix.smul_mul,Matrix.smul_mul,e1,e2]
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  push_cast
  by_cases hy : y=0
  · simp [hy]
  · field_simp [Complex.ofReal_ne_zero.mpr hy,Complex.ofReal_ne_zero.mpr hs.ne'];ring

theorem zero_source_minus (k : ℕ) (y : ℝ) {s : ℝ} (hs : 0<s) (u v : Fin 24) :
    HasDerivAt (fun t => kMinus 0 y t u v) (-((kMinus 0 y s * generator k 0 s) u v)) s := by
  have e1 : Ec 1 * Ac = (1:ℂ) • Ec 1 := by simpa only [Nat.cast_one] using (Input3SourceHeight.right_eigen 1 (Or.inl rfl)).1
  have e2 : Ec 2 * Ac = (2:ℂ) • Ec 2 := by simpa only [Nat.cast_ofNat] using (Input3SourceHeight.right_eigen 2 (Or.inr rfl)).1
  have hd := (hasDerivAt_const s y).div (hasDerivAt_id' s) hs.ne'
  have h := ((hd.ofReal_comp.mul_const (Ec 1 u v)).add ((hd.pow 2).ofReal_comp.mul_const (Ec 2 u v))).neg
  apply h.congr_deriv
  rw [generator_zero,kMinus_zero,Matrix.mul_smul,neg_mul,add_mul,Matrix.smul_mul,Matrix.smul_mul,e1,e2]
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.neg_apply,smul_eq_mul]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs.ne'];ring

theorem source_deriv (up : Bool) (k : ℕ) (n : Lattice) (y : ℝ) {s : ℝ} (hs : 0<s) (u v : Fin 24) :
    HasDerivAt (fun t => branch up k n y t u v) (-((branch up k n y s * generator k n s) u v)) s := by
  by_cases hn : n=0
  · subst n
    cases up
    · simpa only [branch,if_pos rfl,Bool.false_eq_true,if_false] using zero_source_minus k y hs u v
    · simpa only [branch,if_pos rfl,if_true] using zero_source_plus k y hs u v
  · simpa only [branch,if_neg hn,add_mul,Matrix.add_apply,neg_add] using
      (source_component up k n hn 1 (Or.inl rfl) y hs u v).add
      (source_component up k n hn 2 (Or.inr rfl) y hs u v)

end Input3AllPeriod
