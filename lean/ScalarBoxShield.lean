import WeakScalarComparison
import Bounds437

noncomputable section
open Set Filter KWCoordinateLaplacian
open scoped Topology
namespace KWScalarBox

/-- Horizontal half-width and top height are 1/t. The bottom height is t. -/
def box (t : ℝ) : Set Point :=
  Icc (-t⁻¹) t⁻¹ ×ˢ (Icc (-t⁻¹) t⁻¹ ×ˢ Icc t t⁻¹)

theorem compact_box (t : ℝ) : IsCompact (box t) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- A harmonic upper bound for the influence of all six faces of the box. -/
noncomputable def shield (t : ℝ) (p : Point) : ℝ :=
  t + (t*p.1)^2 + (t*p.2.1)^2 + t*p.2.2*(3-2*(t*p.2.2))

theorem continuous_shield (t : ℝ) : Continuous (shield t) := by
  unfold shield
  fun_prop

private theorem polynomial_jet (A B C z : ℝ) :
    SliceRegular1 (fun x : ℝ => A*x^2+B*x+C) z ∧
    deriv (deriv (fun x : ℝ => A*x^2+B*x+C)) z = 2*A := by
  have h (x : ℝ) : HasDerivAt (fun x : ℝ => A*x^2+B*x+C) (2*A*x+B) x := by
    convert ((((hasDerivAt_id x).pow 2).const_mul A).add
      ((hasDerivAt_id x).const_mul B)).add_const C using 1
    simp
    ring
  have e : deriv (fun x : ℝ => A*x^2+B*x+C) = fun x => 2*A*x+B :=
    funext fun x => (h x).deriv
  have h' : HasDerivAt (fun x : ℝ => 2*A*x+B) (2*A) z := by
    simpa using (((hasDerivAt_id z).const_mul (2*A)).add_const B)
  exact ⟨⟨Eventually.of_forall fun x => (h x).differentiableAt, e ▸ h'.differentiableAt⟩, by rw [e, h'.deriv]⟩

theorem shield_jet (t : ℝ) (p : Point) :
    SliceRegular (shield t) p ∧ laplacian (shield t) p = 0 := by
  let y := p.2.2
  have hx : xSlice (shield t) p = fun x => t^2*x^2+0*x+(t+(t*p.2.1)^2+t*y*(3-2*(t*y))) := by
    funext x; dsimp [xSlice,shield,y]; ring
  have hw : wSlice (shield t) p = fun w => t^2*w^2+0*w+(t+(t*p.1)^2+t*y*(3-2*(t*y))) := by
    funext w; dsimp [wSlice,shield,y]; ring
  have hy : ySlice (shield t) p = fun z => (-2*t^2)*z^2+(3*t)*z+(t+(t*p.1)^2+(t*p.2.1)^2) := by
    funext z; dsimp [ySlice,shield]; ring
  unfold SliceRegular laplacian
  rw [hx, hw, hy]
  exact ⟨⟨(polynomial_jet _ _ _ _).1, (polynomial_jet _ _ _ _).1, (polynomial_jet _ _ _ _).1⟩,
    by rw [(polynomial_jet _ _ _ _).2,(polynomial_jet _ _ _ _).2,(polynomial_jet _ _ _ _).2]; ring⟩

theorem shield_ge_bottom {t : ℝ} (ht : 0 < t) {p : Point} (hp : p ∈ box t) :
    t ≤ shield t p := by
  have hy : 0 ≤ t*p.2.2 := mul_nonneg ht.le (ht.le.trans hp.2.2.1)
  have ht1 : t*p.2.2 ≤ 1 := (mul_le_mul_of_nonneg_left hp.2.2.2 ht.le).trans_eq (mul_inv_cancel₀ ht.ne')
  exact le_add_of_nonneg_right (show 0 ≤ (t*p.1)^2+(t*p.2.1)^2+t*p.2.2*(3-2*(t*p.2.2)) by
    have := mul_nonneg hy (show 0 ≤ 3-2*(t*p.2.2) by linarith)
    positivity) |>.trans_eq (by unfold shield; ring)

theorem shield_on_outer_faces {t : ℝ} (ht : 0 < t) {p : Point}
    (hp : p ∈ box t) (hb : p ∉ interior (box t)) (hy : p.2.2 ≠ t) :
    1 ≤ shield t p := by
  have h0 : 0 ≤ t*p.2.2 := mul_nonneg ht.le (ht.le.trans hp.2.2.1)
  have h1 : t*p.2.2 ≤ 1 := (mul_le_mul_of_nonneg_left hp.2.2.2 ht.le).trans_eq (mul_inv_cancel₀ ht.ne')
  have hpos := mul_nonneg h0 (show 0 ≤ 3-2*(t*p.2.2) by linarith)
  have edge : p.1 = -t⁻¹ ∨ p.1 = t⁻¹ ∨ p.2.1 = -t⁻¹ ∨ p.2.1 = t⁻¹ ∨ p.2.2 = t⁻¹ := by
    by_contra! h
    apply hb
    simp only [box, interior_prod_eq, interior_Icc, mem_prod, mem_Ioo]
    exact ⟨⟨lt_of_le_of_ne hp.1.1 (Ne.symm h.1),lt_of_le_of_ne hp.1.2 h.2.1⟩,
      ⟨lt_of_le_of_ne hp.2.1.1 (Ne.symm h.2.2.1),lt_of_le_of_ne hp.2.1.2 h.2.2.2.1⟩,
      lt_of_le_of_ne hp.2.2.1 (Ne.symm hy),lt_of_le_of_ne hp.2.2.2 h.2.2.2.2⟩
  unfold shield
  rcases edge with e|e|e|e|e <;> rw [e] <;>
    simp only [mul_neg,mul_inv_cancel₀ ht.ne',neg_sq,one_pow,one_mul] <;>
    nlinarith [sq_nonneg (t*p.1),sq_nonneg (t*p.2.1)]

/-- The barrier width vanishes uniformly with height, including above both knot locations. -/
theorem gap_le_height (p : Point) (hy : 0 < p.2.2) :
    KWBarrier437.upper p - KWDataExist212.scal p ≤ p.2.2 / 12 := by
  have hprod : 4*p.2.2 ≤ KWBarrier437.prodR p := by
    unfold KWBarrier437.prodR
    by_cases hx : p.1 ≤ 0
    · have h : (4:ℝ) ≤ Real.sqrt ((p.1-4)^2+p.2.1^2+p.2.2^2) := by
        apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg p.1,sq_nonneg p.2.1,sq_nonneg p.2.2]
      exact mul_le_mul h (KWBarrier437.height_le_radius (-4) p hy) hy.le (le_trans (by norm_num) h)
    · have h : (4:ℝ) ≤ Real.sqrt ((p.1-(-4))^2+p.2.1^2+p.2.2^2) := by
        apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg p.1,sq_nonneg p.2.1,sq_nonneg p.2.2]
      rw [mul_comm (4:ℝ)]
      exact mul_le_mul (KWBarrier437.height_le_radius 4 p hy) h (by norm_num) (Real.sqrt_nonneg _)
  rw [KWBarrier437.upper_gap p hy]
  have hp := KWBarrier437.prodR_pos p hy
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1+p.2.2^2/(3*KWBarrier437.prodR p) by positivity)
  have hb : p.2.2^2/(3*KWBarrier437.prodR p) ≤ p.2.2/12 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hprod hy.le]
  linarith

end KWScalarBox
