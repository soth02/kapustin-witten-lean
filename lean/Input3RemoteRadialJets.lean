import Input3RemoteAnalyticColumns
import Input3EulerBounds
open Set Filter GmOffDiagSym159 Input3EulerColumns Input3CollarBlocks
open scoped Topology ContDiff BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

/-- The six ordinary derivatives at a nonzero radial frequency, multiplied by
the matching frequency powers. -/
def JetBound (f : ℝ→ℝ) (r A : ℝ) : Prop :=
  ContDiffAt ℝ 6 f r ∧ ∀ m : ℕ, m≤6 → r^m*|iteratedDeriv m f r|≤A

theorem JetBound.mono {f : ℝ→ℝ} {r A B : ℝ} (h : JetBound f r A) (hAB : A≤B) :
    JetBound f r B := ⟨h.1,fun m hm => (h.2 m hm).trans hAB⟩

theorem JetBound.add {f g : ℝ→ℝ} {r A B : ℝ} (hf : JetBound f r A) (hg : JetBound g r B) (hr : 0≤r) :
    JetBound (fun t => f t+g t) r (A+B) := by
  refine ⟨hf.1.add hg.1,fun m hm => ?_⟩
  have ofle : (m : WithTop ℕ∞)≤6 := by exact_mod_cast hm
  change r^m*|iteratedDeriv m (f+g) r|≤_
  rw [iteratedDeriv_add (hf.1.of_le ofle) (hg.1.of_le ofle)]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pow_nonneg hr _)).trans (by
    rw [mul_add];exact add_le_add (hf.2 _ hm) (hg.2 _ hm))

theorem JetBound.sub {f g : ℝ→ℝ} {r A B : ℝ} (hf : JetBound f r A) (hg : JetBound g r B) (hr : 0≤r) :
    JetBound (fun t => f t-g t) r (A+B) := by
  refine ⟨hf.1.sub hg.1,fun m hm => ?_⟩
  have ofle : (m : WithTop ℕ∞)≤6 := by exact_mod_cast hm
  change r^m*|iteratedDeriv m (f-g) r|≤_
  rw [iteratedDeriv_sub (hf.1.of_le ofle) (hg.1.of_le ofle)]
  exact (mul_le_mul_of_nonneg_left (abs_sub _ _) (pow_nonneg hr _)).trans (by
    rw [mul_add];exact add_le_add (hf.2 _ hm) (hg.2 _ hm))

theorem JetBound.const_mul {f : ℝ→ℝ} {r A : ℝ} (h : JetBound f r A) (c : ℝ) :
    JetBound (fun t => c*f t) r (|c| * A) := by
  refine ⟨contDiffAt_const.mul h.1,fun m hm => ?_⟩
  have ofle : (m : WithTop ℕ∞)≤6 := by exact_mod_cast hm
  rw [iteratedDeriv_const_mul (h.1.of_le ofle) c,abs_mul,←mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.2 _ hm) (abs_nonneg _)

theorem JetBound.mul {f g : ℝ→ℝ} {r A B : ℝ} (hf : JetBound f r A) (hg : JetBound g r B)
    (hr : 0≤r) (hA : 0≤A) (hB : 0≤B) : JetBound (fun t => f t*g t) r (64*(A*B)) := by
  refine ⟨hf.1.mul hg.1,fun m hm => ?_⟩
  obtain ⟨U,hU,ho,hrU⟩ := mem_nhds_iff.mp ((hf.1.eventually (by simp)).and (hg.1.eventually (by simp)))
  have hF : ContDiffOn ℝ 6 f U := fun p hp => (hU hp).1.contDiffWithinAt
  have hG : ContDiffOn ℝ 6 g U := fun p hp => (hU hp).2.contDiffWithinAt
  have M := norm_iteratedFDerivWithin_mul_le hF hG ho.uniqueDiffOn hrU (n:=m) (by exact_mod_cast hm)
  have e (b : ℕ) (h : ℝ→ℝ) (hd : ContDiffAt ℝ 6 h r) (hb : b≤6) :
      ‖iteratedFDerivWithin ℝ b h U r‖=|iteratedDeriv b h r| := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn (hd.of_le (by exact_mod_cast hb)) hrU,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  rw [e _ _ (hf.1.mul hg.1) hm] at M
  apply (mul_le_mul_of_nonneg_left M (pow_nonneg hr m)).trans
  rw [Finset.mul_sum]
  have hterm (j : ℕ) (hj : j∈Finset.range (m+1)) :
      r^m*((m.choose j:ℝ)*‖iteratedFDerivWithin ℝ j f U r‖*‖iteratedFDerivWithin ℝ (m-j) g U r‖)≤(m.choose j:ℝ)*(A*B) := by
    have hjm : j≤m := by have := Finset.mem_range.mp hj;omega
    rw [e _ _ hf.1 (by omega),e _ _ hg.1 (by omega),show r^m=r^j*r^(m-j) by rw [←pow_add,Nat.add_sub_of_le hjm]]
    have H := mul_le_mul (hf.2 j (by omega)) (hg.2 (m-j) (by omega))
      (mul_nonneg (pow_nonneg hr _) (abs_nonneg _)) hA
    linarith only [mul_le_mul_of_nonneg_left H (Nat.cast_nonneg (m.choose j) : 0≤(m.choose j:ℝ))]
  apply (Finset.sum_le_sum hterm).trans
  rw [←Finset.sum_mul,←Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right ((show (2:ℝ)^m≤(2:ℝ)^6 from pow_le_pow_right₀ (by norm_num) hm).trans (by norm_num)) (mul_nonneg hA hB)

theorem compact_jet (f : ℝ→ℝ) (hf : ContDiff ℝ ∞ f) :
    ∃ C : ℝ, 0<C ∧ ∀ {x r : ℝ}, 0≤x → 0<r → x*r≤1 →
      JetBound (fun t => f (x*t)) r C ∧
      JetBound (fun t => f (x*t)-f 0) r (C*(x*r)) := by
  let g := fun u => f u-f 0
  have hg : ContDiff ℝ ∞ g := hf.sub contDiff_const
  have get (h : ℝ→ℝ) (hh : ContDiff ℝ ∞ h) (m : ℕ) : ∃ D : ℝ, ∀ u∈Icc (0:ℝ) 1, |iteratedDeriv m h u|≤D :=
    isCompact_Icc.exists_bound_of_continuousOn ((hh.of_le (WithTop.coe_le_coe.mpr (le_top : (m:ℕ∞)≤⊤))).continuous_iteratedDeriv m le_rfl).continuousOn
  choose F hF using get f hf
  choose G hG using get g hg
  let C := 1+∑ j∈Finset.range 7, (|F j|+|G j|)
  have hC : 0<C := by dsimp [C];positivity
  have dom (m : ℕ) (hm : m≤6) : F m≤C ∧ G m≤C := by
    have H := Finset.single_le_sum (s:=Finset.range 7) (fun j _ => add_nonneg (abs_nonneg (F j)) (abs_nonneg (G j))) (Finset.mem_range.mpr (show m<7 by omega))
    dsimp only [C];constructor <;> linarith [le_abs_self (F m),le_abs_self (G m),abs_nonneg (F m),abs_nonneg (G m)]
  refine ⟨C,hC,?_⟩
  intro x r hx hr hxr
  let u := x*r
  have hu : 0≤u := mul_nonneg hx hr.le
  have hU : u∈Icc (0:ℝ) 1 := ⟨hu,hxr⟩
  have eq (h : ℝ→ℝ) (hh : ContDiff ℝ ∞ h) (m : ℕ) :
      r^m*|iteratedDeriv m (fun t => h (x*t)) r| = u^m*|iteratedDeriv m h u| := by
    rw [iteratedDeriv_comp_const_mul (hh.of_le (WithTop.coe_le_coe.mpr (le_top : (m:ℕ∞)≤⊤))) x,abs_mul,abs_of_nonneg (pow_nonneg hx _)]
    dsimp only [u];rw [mul_pow];ring
  constructor
  · refine ⟨(hf.of_le (WithTop.coe_le_coe.mpr (le_top : (6:ℕ∞)≤⊤))).contDiffAt.comp r (contDiffAt_const.mul contDiffAt_id),fun m hm => ?_⟩
    rw [eq f hf m]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hu hxr)).trans ((hF m u hU).trans (dom m hm).1)
  · change JetBound (fun t => g (x*t)) r (C*u)
    refine ⟨(hg.of_le (WithTop.coe_le_coe.mpr (le_top : (6:ℕ∞)≤⊤))).contDiffAt.comp r (contDiffAt_const.mul contDiffAt_id),fun m hm => ?_⟩
    rw [eq g hg m]
    cases m with
    | zero =>
      simp only [pow_zero,one_mul,iteratedDeriv_zero]
      have H := norm_image_sub_le_of_norm_deriv_le_segment'
        (fun t (_ : t∈Icc 0 u) => ((hf.differentiable (by simp)) t).hasDerivAt.hasDerivWithinAt)
        (fun t (ht : t∈Ico 0 u) => (show |deriv f t|≤C from (by
          simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (hF 1 t ⟨ht.1,ht.2.le.trans hxr⟩).trans (dom 1 (by decide)).1))) u ⟨hu,le_rfl⟩
      simpa [g] using H
    | succ m =>
      have pw : u^(m+1)≤u := by rw [pow_succ];exact mul_le_of_le_one_left hu (pow_le_one₀ hu hxr)
      exact (mul_le_mul pw ((hG _ _ hU).trans (dom _ hm).2) (abs_nonneg _) hu).trans_eq (mul_comm ..)

end Input3RemoteFloor
