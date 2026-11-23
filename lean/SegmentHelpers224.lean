import GmDifferenceTower223
import GmActualFiveRows211
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open scoped BigOperators
open GmOffDiagSym159 GmAffineEntrySumNorm1301
set_option autoImplicit false
namespace GmActualSegment224
noncomputable def shift (ξ : Fin 3 → ℝ) (j : Fin 3) (t : ℝ) : Fin 3 → ℝ :=
  fun k => ξ k + if k = j then t else 0
theorem shift_add (ξ : Fin 3 → ℝ) (j : Fin 3) (t u : ℝ) :
    shift (shift ξ j t) j u = shift ξ j (t + u) := by
  funext k
  simp only [shift]
  split_ifs <;> ring
noncomputable def radius (ξ : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ k, (ξ k)^2)
noncomputable def rowAt (a : ℕ) (y s : ℝ) (β : Bool) (i : Fin 5)
    (ξ : Fin 3 → ℝ) : M24 :=
  let v := radius ξ
  let H := (-Complex.I) • ∑ k : Fin 3, ((ξ k : ℝ) : ℂ) • Jc k
  let T := ((v⁻¹ : ℝ) : ℂ) • H
  let fpp := if β then
    Vp a (v*y) * Rm a (v*s) - Rp a (v*y) * Rm a (v*s) * qa a v
    else Rp a (v*y) * Vm a (v*s) - Rp a (v*y) * Rm a (v*s) * qa a v
  let fpm := if β then
    -(Vp a (v*y) * Rp a (v*s)) + Rp a (v*y) * Rp a (v*s) * qa a v
    else -(Rp a (v*y) * Vp a (v*s)) + Rp a (v*y) * Rp a (v*s) * qa a v
  let fmp := if β then
    Vm a (v*y) * Rm a (v*s) - Rm a (v*y) * Rm a (v*s) * qa a v
    else Rm a (v*y) * Vm a (v*s) - Rm a (v*y) * Rm a (v*s) * qa a v
  let fmm := if β then
    -(Vm a (v*y) * Rp a (v*s)) + Rm a (v*y) * Rp a (v*s) * qa a v
    else -(Rm a (v*y) * Vp a (v*s)) + Rm a (v*y) * Rp a (v*s) * qa a v
  let K := (fpp : ℂ) • Ec (a : ℤ) + (fpm : ℂ) • (Ec (a : ℤ) * T) +
    (fmp : ℂ) • (T * Ec (a : ℤ)) + (fmm : ℂ) • Ec (-(a : ℤ))
  if i = 0 then K
  else if i = 1 then (Complex.I * ((y * ξ 0 : ℝ) : ℂ)) • K
  else if i = 2 then (Complex.I * ((y * ξ 1 : ℝ) : ℂ)) • K
  else if i = 3 then (Complex.I * ((y * ξ 2 : ℝ) : ℂ)) • K
  else (Ac + (y : ℂ) • H) * K
noncomputable def rowCurve (a : ℕ) (y s : ℝ) (β : Bool) (ξ : Fin 3 → ℝ)
    (j : Fin 3) (i : Fin 5) (t : ℝ) : M24 := rowAt a y s β i (shift ξ j t)
theorem row_translate (a : ℕ) (y s : ℝ) (β : Bool) (ξ : Fin 3 → ℝ)
    (j : Fin 3) (i : Fin 5) (t : ℝ) :
    rowCurve a y s β (shift ξ j t) j i = fun u => rowCurve a y s β ξ j i (t+u) := by
  funext u
  simp only [rowCurve, shift_add]

theorem tower_deriv (f : ℝ → ℂ) (t : ℝ) (hf : ContDiffAt ℝ 6 f t)
    (r : ℕ) (hr : r < 6) : HasDerivAt (iteratedDeriv r f) (iteratedDeriv (r+1) f t) t := by
  rw [iteratedDeriv_succ]
  apply DifferentiableAt.hasDerivAt
  rw [iteratedDeriv_eq_equiv_comp]
  apply (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin r) ℂ).symm.differentiableAt.comp t
  exact (hf.iteratedFDeriv_right (m := 1) (by exact_mod_cast (show 1+r ≤ 6 by omega))).differentiableAt (by norm_num)

theorem entry_difference (f : ℝ → M24) (n : ℕ) (h t : ℝ) (p q : Fin 24) :
    (Nat.iterate (fun g : ℝ → M24 => fun u => g (u+h)-g u) n f t) p q =
    Nat.iterate (fun g : ℝ → ℂ => fun u => g (u+h)-g u) n (fun u => f u p q) t := by
  induction n generalizing f t with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply]
    exact ih _ _

theorem radius_decay (C R r d : ℝ) (hC : 0 ≤ C) (hR : 1 ≤ R) (hrr : R ≤ r)
    (hd : 0 ≤ d) :
    C * (r * (r⁻¹)^6) * Real.exp (-(d*r)/2) ≤
      C * (R⁻¹)^5 * Real.exp (-(d*R)/2) := by
  have hr : 0 < r := lt_of_lt_of_le (by linarith : (0:ℝ) < R) hrr
  have hpow : r * (r⁻¹)^6 = (r⁻¹)^5 := by
    field_simp
    <;> ring
  rw [hpow]
  have hi : r⁻¹ ≤ R⁻¹ := (inv_le_inv₀ hr (by linarith)).mpr hrr
  have hp : (r⁻¹)^5 ≤ (R⁻¹)^5 := pow_le_pow_left₀ (by positivity) hi 5
  have he : Real.exp (-(d*r)/2) ≤ Real.exp (-(d*R)/2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left hrr hd]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp hC) he (by positivity) (by positivity)
theorem segment_assembly (Q : ℝ → M24) (h M : ℝ) (hh : 0 < h) (hM : 0 ≤ M)
    (hs : ∀ t ∈ Set.Icc 0 (6*h), ∀ p q, ContDiffAt ℝ 6 (fun u => Q u p q) t)
    (hb : ∀ t ∈ Set.Icc 0 (6*h), ∀ p q,
      ‖iteratedDeriv 6 (fun u => Q u p q) t‖ ≤ M) :
    N (Nat.iterate (fun g : ℝ → M24 => fun t => g (t+h)-g t) 6 Q 0) ≤
      576 * h^6 * M := by
  have he (p q : Fin 24) := GmDifferenceTower223.difference_bound223
    (fun r => iteratedDeriv r (fun u => Q u p q)) 6 0 h M hh hM
    (by intro r hr t ht; exact tower_deriv _ t (hs t (by simpa using ht) p q) r hr)
    (by intro t ht; exact hb t (by simpa using ht) p q)
  unfold N
  calc
    _ ≤ ∑ p : Fin 24, ∑ q : Fin 24, h^6*M := by
      apply Finset.sum_le_sum; intro p _
      apply Finset.sum_le_sum; intro q _
      rw [entry_difference]
      simpa only [iteratedDeriv_zero] using he p q
    _ = _ := by simp; ring
theorem smooth_unshift (f : ℝ → ℂ) (t : ℝ)
    (hf : ContDiffAt ℝ 6 (fun u => f (t+u)) 0) : ContDiffAt ℝ 6 f t := by
  have hl : ContDiffAt ℝ 6 (fun u => f (t+u)) ((fun u : ℝ => u-t) t) := by
    simpa only [sub_self] using hf
  have hi : ContDiffAt ℝ 6 (fun u : ℝ => u-t) t := contDiffAt_id.sub contDiffAt_const
  simpa only [Function.comp_def, add_sub_cancel] using hl.comp (f := fun u : ℝ => u-t) t hi
theorem entry_le (X : Mat) (p q : Fin 24) : ‖X p q‖ ≤ N X := by
  have he : ‖X p q‖ ≤ ∑ b : Fin 24, ‖X p b‖ :=
    Finset.single_le_sum (fun b _ => norm_nonneg (X p b)) (Finset.mem_univ q)
  exact he.trans (row_le X p)
theorem entry_jet_le (Q : ℝ → M24) (t : ℝ) (p q : Fin 24) :
    ‖iteratedDeriv 6 (fun u => Q u p q) t‖ ≤ N (J 6 (fun u => Q (t+u))) := by
  have he := entry_le (J 6 (fun u => Q (t+u))) p q
  have eq := congrFun (iteratedDeriv_comp_const_add 6 (fun v => Q v p q) t) 0
  change iteratedDeriv 6 (fun u => Q (t+u) p q) 0 =
    iteratedDeriv 6 (fun u => Q u p q) (t+0) at eq
  change ‖iteratedDeriv 6 (fun u => Q (t+u) p q) 0‖ ≤ _ at he
  rw [eq, add_zero] at he
  exact he
end GmActualSegment224
