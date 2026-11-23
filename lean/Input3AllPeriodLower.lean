import Input3AllPeriodPhysical
import Input3CollarColumns

open Filter Set GmOffDiagSym159 Input3SeparatedKernel Input3CorrectedColumns CubeOrthogonality1160
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriod

theorem regular_lower (a : ℕ) (L : ℝ) (hL : 0<L) (u : Fin 2) :
    Tendsto (fun y => regular a (L*y) u) (𝓝[>] 0) (𝓝 0) := by
  have bound : Tendsto (fun y : ℝ => (L*y)*Real.exp (L*y)) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ => (L*y)*Real.exp (L*y)) := by fun_prop
    simpa using hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ bound
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hb := Input3CollarColumns.regular a (L*y) (mul_pos hL hy)
  fin_cases u
  · exact hb.1.2
  · exact hb.2.2

theorem col_lower (a : ℕ) (L : ℝ) (hL : 0<L) (s : ℝ) (u v : Fin 2) :
    Tendsto (fun y => columns false L a y s u v) (𝓝[>] 0) (𝓝 0) := by
  have h := regular_lower a L hL u
  have h₁ := h.mul_const (sourceCovector (decaying a (L*s)) v)
  have h₂ := (h.mul_const (sourceCovector (regular a (L*s)) v)).const_mul (qa a L)
  simpa only [columns,Bool.false_eq_true,if_false,Matrix.sub_apply,outer,Matrix.smul_apply,smul_eq_mul,
    zero_mul,mul_zero,sub_zero] using h₁.sub h₂

theorem assemble_lower (n : Lattice) (a : ℕ) (L : ℝ) (hL : 0<L) (s : ℝ) (u v : Fin 24) :
    Tendsto (fun y => assemble n a (columns false L a y s) u v) (𝓝[>] 0) (𝓝 0) := by
  have h (i j : Fin 2) := Complex.continuous_ofReal.continuousAt.tendsto.comp (col_lower a L hL s i j)
  have h₀ := (h 0 0).mul_const (Ec a u v)
  have h₁ := (h 0 1).mul_const ((Ec a * Tn n) u v)
  have h₂ := (h 1 0).mul_const ((Tn n * Ec a) u v)
  have h₃ := (h 1 1).mul_const (Ec (-(a:ℤ)) u v)
  simpa only [assemble,blk,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Function.comp_def,
    Complex.ofReal_zero,zero_mul,add_zero] using ((h₀.add h₁).add h₂).add h₃

theorem branch_lower (k : ℕ) (n : Lattice) (s : ℝ) (u v : Fin 24) :
    Tendsto (fun y => branch false k n y s u v) (𝓝[>] 0) (𝓝 0) := by
  by_cases hn : n=0
  · subst n
    have hf : Continuous (fun y : ℝ => kMinus 0 y s u v) := by
      simp only [kMinus_zero,Matrix.neg_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      fun_prop
    simpa only [branch,if_pos rfl,Bool.false_eq_true,if_false,kMinus_zero,zero_div,Complex.ofReal_zero,
      zero_smul,zero_pow (by decide : 2≠0),add_zero,neg_zero,Matrix.zero_apply] using
      hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))
  · simpa only [branch,if_neg hn,Matrix.add_apply,add_zero] using
      (assemble_lower n 1 _ (radius_pos k hn) s u v).add (assemble_lower n 2 _ (radius_pos k hn) s u v)

theorem lower_trace (k : ℕ) (n : Lattice) (x : Space) {s : ℝ} (hs : 0<s) (v : Fin 24) :
    Tendsto (fun y => readColumn v (wave k n x y s)) (𝓝[>] 0) (𝓝 0) := by
  have hB : Tendsto (fun y => branch false k n y s) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr;intro i;apply tendsto_pi_nhds.mpr; intro l
    exact branch_lower k n s i l
  have hj : Tendsto (fun y => joined k n y s) (𝓝[>] 0) (𝓝 0) := hB.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hs] with y hy
    simp [joined,not_le.mpr hy.2])
  have hw := hj.const_smul (phase (KWMW268.a k) n x)
  have hh := (readColumn v).continuous.continuousAt.tendsto.comp hw
  simpa only [wave,smul_zero,map_zero,Function.comp_def] using hh

end Input3AllPeriod
