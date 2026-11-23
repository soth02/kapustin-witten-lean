import Transfer524
import Delta351
import Consumers524
set_option autoImplicit false
namespace KWGT231Repair529
open KWGT231BarB KWStaticKWReconstruction KWStaticKWDerivatives

theorem slice_update (p : Fin 4 → ℝ) (j i : Fin 3) (x : Fin 3 → ℝ) (t : ℝ) :
    slicePoint p j (Function.update x i t) =
      Function.update (slicePoint p j x) ((Equiv.swap j 2) i).succ
        (p ((Equiv.swap j 2) i).succ + t) := by
  fin_cases j <;> fin_cases i <;> ext k <;> fin_cases k <;> rfl

theorem d2_slice (h : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) (j i : Fin 3)
    (x : Fin 3 → ℝ) :
    d2 (fun y => h (slicePoint p j y)) i x =
      gradient (gradient h ((Equiv.swap j 2) i)) ((Equiv.swap j 2) i) (slicePoint p j x) := by
  let a := ((Equiv.swap j 2) i).succ
  let q := slicePoint p j x
  have hq : q a = p a + x i := by simp [q, a, slicePoint]
  simp only [d2, slice_update]
  change deriv (fun s => deriv (fun t => h (Function.update q a (p a + t))) s) (x i) =
    deriv (fun s => deriv (fun t => h (Function.update (Function.update q a s) a t)) ((Function.update q a s) a)) (q a)
  simp only [Function.update_idem, Function.update_self]
  rw [hq]
  have he : (fun s => deriv (fun t => h (Function.update q a (p a + t))) s) =
      (fun s => deriv (fun t => h (Function.update q a t)) (p a + s)) := by
    funext s
    exact deriv_comp_const_add (fun t => h (Function.update q a t)) (p a) s
  rw [he]
  exact deriv_comp_const_add (fun s => deriv (fun t => h (Function.update q a t)) s) (p a) (x i)

theorem claplace_slice (h : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) (j : Fin 3)
    (x : Fin 3 → ℝ) :
    claplace (fun y => h (slicePoint p j y)) x = KWHGradGT313.lap h (slicePoint p j x) := by
  simp only [claplace, d2_slice, KWHGradGT313.lap]
  exact Equiv.sum_comp (Equiv.swap j 2) (fun k => gradient (gradient h k) k (slicePoint p j x))
end KWGT231Repair529
set_option autoImplicit false
namespace KWGT231Repair529
open KWGT231BarB

theorem sdist2_slice (p : Fin 4 → ℝ) (j : Fin 3) (x : Fin 3 → ℝ) :
    KWHGradGT313.sdist2 p (slicePoint p j x) = x 0^2 + x 1^2 + x 2^2 := by
  fin_cases j
  · change (p 1 + x 2 - p 1)^2 + (p 2 + x 1 - p 2)^2 + (p 3 + x 0 - p 3)^2 = _
    ring
  · change (p 1 + x 0 - p 1)^2 + (p 2 + x 2 - p 2)^2 + (p 3 + x 1 - p 3)^2 = _
    ring
  · change (p 1 + x 0 - p 1)^2 + (p 2 + x 1 - p 2)^2 + (p 3 + x 2 - p 3)^2 = _
    ring

theorem reflect_sq (x : Fin 3 → ℝ) :
    (reflect x) 0^2 + (reflect x) 1^2 + (reflect x) 2^2 = x 0^2 + x 1^2 + x 2^2 := by
  simp [reflect]

theorem cd_eval (i : Fin 3) : ContDiff ℝ 2 (fun x : Fin 3 → ℝ => x i) :=
  contDiff_pi.mp contDiff_id i

theorem slice_contDiff (p : Fin 4 → ℝ) (j : Fin 3) : ContDiff ℝ 2 (slicePoint p j) := by
  apply contDiff_pi.mpr
  intro k
  refine Fin.cases ?_ (fun i => ?_) k
  · exact contDiff_const
  · exact contDiff_const.add (cd_eval ((Equiv.swap j 2) i))

theorem reflect_contDiff : ContDiff ℝ 2 reflect := by
  apply contDiff_pi.mpr
  intro i
  by_cases hi : i = 2
  · subst i; simpa only [reflect, Function.update_self] using (cd_eval (2 : Fin 3)).neg
  · simpa only [reflect, Function.update_of_ne hi] using (cd_eval i : ContDiff ℝ 2 (fun x : Fin 3 → ℝ => x i))

theorem halfBall_open (R : ℝ) : IsOpen (HalfBall R) := by
  exact (isOpen_lt (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2) |>.add ((continuous_apply 2).pow 2)) continuous_const).inter
    (isOpen_lt continuous_const (continuous_apply 2))

theorem closure_bounds (R : ℝ) (x : Fin 3 → ℝ) (hx : x ∈ closure (HalfBall R)) :
    x 0^2 + x 1^2 + x 2^2 ≤ R^2 ∧ 0 ≤ x 2 := by
  have hc : IsClosed {y : Fin 3 → ℝ | y 0^2 + y 1^2 + y 2^2 ≤ R^2 ∧ 0 ≤ y 2} :=
    (isClosed_le (((continuous_apply 0).pow 2).add ((continuous_apply 1).pow 2) |>.add ((continuous_apply 2).pow 2)) continuous_const).inter
      (isClosed_le continuous_const (continuous_apply 2))
  have hs : HalfBall R ⊆ {y : Fin 3 → ℝ | y 0^2 + y 1^2 + y 2^2 ≤ R^2 ∧ 0 ≤ y 2} :=
    fun y hy => ⟨hy.1.le, hy.2.le⟩
  exact closure_minimal hs hc hx

theorem frontier_cases (R : ℝ) (x : Fin 3 → ℝ) (hx : x ∈ frontier (HalfBall R)) :
    x 2 = 0 ∨ x 0^2 + x 1^2 + x 2^2 = R^2 := by
  have hb := closure_bounds R x hx.1
  have hn : x ∉ HalfBall R := by simpa only [(halfBall_open R).interior_eq] using hx.2
  by_cases he : x 2 = 0
  · exact Or.inl he
  · right
    apply le_antisymm hb.1
    by_contra hh
    exact hn ⟨lt_of_not_ge hh, lt_of_le_of_ne hb.2 (Ne.symm he)⟩

theorem phi_abs_le (h : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) (j : Fin 3)
    (R M0 : ℝ) (hamp : ∀ q, KWHGradGT313.sdist2 p q ≤ R^2 → |h q| ≤ M0)
    (x : Fin 3 → ℝ) (hx : x 0^2 + x 1^2 + x 2^2 ≤ R^2) : |phi h p j x| ≤ M0 := by
  have hp := hamp (slicePoint p j x) (by simpa only [sdist2_slice] using hx)
  have hm := hamp (slicePoint p j (reflect x)) (by simpa only [sdist2_slice, reflect_sq] using hx)
  rw [phi, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact (abs_sub _ _).trans (by linarith)

theorem frontier_sign (h : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) (j : Fin 3)
    (R M0 M2 : ℝ) (hR : 0 < R) (h0 : 0 ≤ M0) (h2 : 0 ≤ M2)
    (hamp : ∀ q, KWHGradGT313.sdist2 p q ≤ R^2 → |h q| ≤ M0)
    (e : ℝ) (he : e = 1 ∨ e = -1) (x : Fin 3 → ℝ) (hx : x ∈ frontier (HalfBall R)) :
    0 ≤ psi R M0 M2 x + e * phi h p j x := by
  have hb := closure_bounds R x hx.1
  rcases frontier_cases R x hx with hf | hs
  · have hr : reflect x = x := by
      ext i; by_cases hi : i = 2
      · subst i; simp [reflect, hf]
      · simp [reflect, hi]
    have hp : phi h p j x = 0 := by simp only [phi, hr, sub_self, zero_div]
    simp only [hp, mul_zero, add_zero]
    simp only [psi, hf, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero, add_zero]
    positivity
  · have hxr : x 2 ≤ R := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hp : M0 ≤ psi R M0 M2 x := by
      have hid := hemisphere_identity R M0 M2 hR.ne' x hs
      have hn : 0 ≤ (3 * M0 / R^2 + M2/2) * x 2 * (R-x 2) := by
        apply mul_nonneg (mul_nonneg (by positivity) hb.2) (sub_nonneg.mpr hxr)
      linarith
    have ha := abs_le.mp (phi_abs_le h p j R M0 hamp x hb.1)
    rcases he with rfl | rfl <;> nlinarith
end KWGT231Repair529
set_option autoImplicit false
namespace KWGT231Repair529
open KWGT231BarB

theorem psi_contDiff (R M0 M2 : ℝ) : ContDiff ℝ 2 (psi R M0 M2) := by
  unfold psi
  exact (contDiff_const.mul (((cd_eval 0).pow 2 |>.add ((cd_eval 1).pow 2) |>.add (contDiff_const.mul (cd_eval 2))).sub (contDiff_const.mul ((cd_eval 2).pow 2)))).add
    ((contDiff_const.mul (cd_eval 2)).mul (contDiff_const.sub (cd_eval 2)))

theorem cylinder_open (p : Fin 4 → ℝ) (R : ℝ) :
    IsOpen {q | KWHGradGT313.sdist2 p q < (3*R/2)^2} := by
  exact isOpen_lt ((((continuous_apply 1).sub continuous_const).pow 2 |>.add (((continuous_apply 2).sub continuous_const).pow 2)) |>.add (((continuous_apply 3).sub continuous_const).pow 2)) continuous_const

theorem comparison_regular (h : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) (j : Fin 3)
    (R M0 M2 e : ℝ) (hR : 0 < R)
    (hreg : ContDiffOn ℝ 2 h {q | KWHGradGT313.sdist2 p q < (3*R/2)^2}) :
    ContinuousOn (fun x => psi R M0 M2 x + e * phi h p j x) (closure (HalfBall R)) ∧
    ContDiffOn ℝ 2 (fun x => psi R M0 M2 x + e * phi h p j x) (HalfBall R) := by
  have hm : Set.MapsTo (slicePoint p j) (closure (HalfBall R)) {q | KWHGradGT313.sdist2 p q < (3*R/2)^2} := by
    intro x hx
    change KWHGradGT313.sdist2 p (slicePoint p j x) < _
    rw [sdist2_slice]
    have hb := closure_bounds R x hx
    nlinarith [sq_pos_of_pos hR]
  have hmr : Set.MapsTo (fun x => slicePoint p j (reflect x)) (closure (HalfBall R)) {q | KWHGradGT313.sdist2 p q < (3*R/2)^2} := by
    intro x hx
    change KWHGradGT313.sdist2 p (slicePoint p j (reflect x)) < _
    rw [sdist2_slice, reflect_sq]
    have hb := closure_bounds R x hx
    nlinarith [sq_pos_of_pos hR]
  have hs := hreg.comp (slice_contDiff p j).contDiffOn hm
  have hr := hreg.comp ((slice_contDiff p j).comp reflect_contDiff).contDiffOn hmr
  have hf : ContDiffOn ℝ 2 (phi h p j) (closure (HalfBall R)) := (hs.sub hr).div_const 2
  have hc : ContDiffOn ℝ 2 (fun x => psi R M0 M2 x + e * phi h p j x) (closure (HalfBall R)) :=
    (psi_contDiff R M0 M2).contDiffOn.add (contDiffOn_const.mul hf)
  exact ⟨hc.continuousOn, hc.mono subset_closure⟩

end KWGT231Repair529
set_option autoImplicit false
namespace KWGT231Repair529
open KWGT231BarB KWStaticKWReconstruction

theorem slice_axis (p : Fin 4 → ℝ) (j : Fin 3) (t : ℝ) :
    slicePoint p j (axis t) = Function.update p j.succ (p j.succ + t) := by
  have hz : slicePoint p j (fun _ => 0) = p := by
    ext k
    refine Fin.cases ?_ (fun i => ?_) k <;> simp [slicePoint]
  simpa only [axis, Equiv.swap_apply_right, hz] using slice_update p j 2 (fun _ => 0) t

theorem reflect_axis (t : ℝ) : reflect (axis t) = axis (-t) := by
  ext i; fin_cases i <;> simp [reflect, axis]

theorem phi_derivative (h : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) (j : Fin 3)
    (R : ℝ) (hR : 0 < R)
    (hreg : ContDiffOn ℝ 2 h {q | KWHGradGT313.sdist2 p q < (3*R/2)^2}) :
    HasDerivAt (fun t => phi h p j (axis t)) (gradient h j p) 0 := by
  have hp : p ∈ {q | KWHGradGT313.sdist2 p q < (3*R/2)^2} := by
    simp only [Set.mem_setOf_eq, KWHGradGT313.sdist2, sub_self, zero_pow (by decide : 2 ≠ 0), zero_add]
    positivity
  have hd : DifferentiableAt ℝ h p := (hreg.contDiffAt ((cylinder_open p R).mem_nhds hp)).differentiableAt (by norm_num)
  have hu := KWHGradGIn351.hasDerivAt_update p j.succ (p j.succ)
  have hh : DifferentiableAt ℝ (fun t => h (Function.update p j.succ t)) (p j.succ) := by
    have hd' : DifferentiableAt ℝ h (Function.update p j.succ (p j.succ)) := by simpa only [Function.update_eq_self] using hd
    exact hd'.comp _ hu.differentiableAt
  have hdline : HasDerivAt (fun t => h (Function.update p j.succ t)) (gradient h j p) (p j.succ) := hh.hasDerivAt
  have hp1 : HasDerivAt (fun t => h (Function.update p j.succ (p j.succ + t))) (gradient h j p) 0 := by
    apply HasDerivAt.comp_const_add (f := fun t => h (Function.update p j.succ t)) (p j.succ) 0
    simpa only [add_zero] using hdline
  have hm1 : HasDerivAt (fun t => h (Function.update p j.succ (p j.succ - t))) (-gradient h j p) 0 := by
    apply HasDerivAt.comp_const_sub (f := fun t => h (Function.update p j.succ t)) (p j.succ) 0
    simpa only [sub_zero] using hdline
  have hc := (hp1.sub hm1).div_const 2
  convert hc using 1
  · ext t
    simp only [phi, slice_axis, reflect_axis, sub_eq_add_neg]
  · ring
end KWGT231Repair529
set_option autoImplicit false
namespace KWGT231Repair529
open KWGT231BarB

/-- Only the Laplacian-sign clause group of the literal transfer remains. -/
noncomputable def LaplacianSign : Prop :=
  ∀ (h : (Fin 4 → ℝ) → ℝ) (p : Fin 4 → ℝ) (R M0 M2 : ℝ), 0 < R →
    ContDiffOn ℝ 2 h {q | KWHGradGT313.sdist2 p q < (3 * R / 2)^2} →
    (∀ q, KWHGradGT313.sdist2 p q ≤ R^2 → |h q| ≤ M0) →
    (∀ q, KWHGradGT313.sdist2 p q ≤ R^2 → |KWHGradGT313.lap h q| ≤ M2) →
    ∀ j : Fin 3, ∀ e : ℝ, e = 1 ∨ e = -1 →
      ∀ x ∈ HalfBall R, claplace (fun y => psi R M0 M2 y + e * phi h p j y) x ≤ 0

theorem transfer_of_laplacianSign (hL : LaplacianSign) : SliceComparisonTransfer := by
  intro h p R M0 M2 hR hreg hamp hlap j
  refine ⟨phi_derivative h p j R hR hreg, ?_⟩
  intro e he
  have hc := comparison_regular h p j R M0 M2 e hR hreg
  have hp : KWHGradGT313.sdist2 p p ≤ R^2 := by simp [KWHGradGT313.sdist2, sq_nonneg]
  have h0 : 0 ≤ M0 := (abs_nonneg (h p)).trans (hamp p hp)
  have h2 : 0 ≤ M2 := (abs_nonneg (KWHGradGT313.lap h p)).trans (hlap p hp)
  exact ⟨hc.1, hc.2, hL h p R M0 M2 hR hreg hamp hlap j e he,
    frontier_sign h p j R M0 M2 hR h0 h2 hamp e he⟩

theorem transfer_iff_laplacianSign : SliceComparisonTransfer ↔ LaplacianSign := by
  constructor
  · intro ht h p R M0 M2 hR hreg hamp hlap j e he
    exact ((ht h p R M0 M2 hR hreg hamp hlap j).2 e he).2.2.1
  · exact transfer_of_laplacianSign

theorem gt231_of_minPrinciple_laplacianSign (hMP : HalfBallMinPrinciple)
    (hL : LaplacianSign) : KWHGradGT313.GT231 :=
  gt231_of_minPrinciple_transfer hMP (transfer_of_laplacianSign hL)
end KWGT231Repair529
