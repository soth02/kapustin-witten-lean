import Input3CollarBlocks
open GmOffDiagSym159 Input3CollarColumns Input3CollarBlocks
set_option autoImplicit false
noncomputable section
namespace Input3UniformCollarColumns

private theorem segment (F G : ℝ → ℝ) (h : ∀ t, HasDerivAt F (G t) t) (h0 : F 0 = 0)
    (v M : ℝ) (hv : 0<v) (hb : ∀ t, 0 ≤ t → t ≤ v → |G t| ≤ M) : |F v| ≤ v*M := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t (_ : t ∈ Set.Icc 0 v) => (h t).hasDerivWithinAt)
    (fun t (ht : t ∈ Set.Ico 0 v) => (hb t ht.1 ht.2.le)) v ⟨hv.le,le_rfl⟩
  simpa [h0,mul_comm] using hh

theorem a2_bound (v : ℝ) (hv : 0<v) :
    |Rp 2 v| ≤ v^2*Real.exp v ∧ |Rm 2 v| ≤ v^2*Real.exp v := by
  let F := fun x : ℝ => x*Real.cosh x-Real.sinh x
  have hp (t : ℝ) : HasDerivAt F (t*Real.sinh t) t := by
    convert ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t) using 1
    dsimp; ring
  have hF := segment F (fun t => t*Real.sinh t) hp (by simp [F]) v (v^2*Real.exp v) hv (by
    intro t ht htv
    rcases ht.eq_or_lt with rfl|ht'
    · simp; positivity
    · have h := (regular 1 t ht').1.2
      rw [Rp_one] at h
      rw [abs_mul,abs_of_nonneg ht'.le]
      calc
        t*|Real.sinh t| ≤ t*(t*Real.exp t) := mul_le_mul_of_nonneg_left h ht'.le
        _ ≤ v*(v*Real.exp v) := by gcongr
        _ = _ := by ring)
  have hRp : Rp 2 v = F v / v := by
    dsimp [F,Rp]
    field_simp
    ring
  constructor
  · rw [hRp,abs_div,abs_of_pos hv,div_le_iff₀ hv]
    linarith
  · let G := fun x : ℝ => (x^2+3)*Real.sinh x-3*x*Real.cosh x
    have hg (t : ℝ) : HasDerivAt G (t*F t) t := by
      have a := ((hasDerivAt_pow 2 t).add_const 3).mul (Real.hasDerivAt_sinh t)
      have b := ((hasDerivAt_id t).const_mul 3).mul (Real.hasDerivAt_cosh t)
      convert a.sub b using 1
      dsimp [F]; ring
    have hG := segment G (fun t => t*F t) hg (by simp [G]) v (v^3*Real.exp v) hv (by
      intro t ht htv
      rcases ht.eq_or_lt with rfl|ht'
      · simp; positivity
      · have he : F t = t*Rp 2 t := by dsimp [F,Rp]; field_simp [ht'.ne']; ring
        have h := (regular 2 t ht').1.2
        change |t*F t| ≤ _
        rw [he,abs_mul,abs_mul,abs_of_pos ht']
        calc
          t*(t*|Rp 2 t|) ≤ t*(t*(t*Real.exp t)) := by gcongr
          _ ≤ v*(v*(v*Real.exp v)) := by gcongr
          _ = _ := by ring)
    have hRm : Rm 2 v = G v/v^2 := by dsimp [G,Rm]; field_simp [hv.ne']; ring
    rw [hRm,abs_div,abs_of_pos (sq_pos_of_pos hv),div_le_iff₀ (sq_pos_of_pos hv)]
    nlinarith only [hG]

theorem regular_order (p : Bool) (a : ℕ) (ha : a=1 ∨ a=2) (v : ℝ) (hv : 0<v) :
    |R p a v| ≤ v^a*Real.exp v := by
  rcases ha with rfl|rfl
  · rw [pow_one]; cases p
    · exact (regular 1 v hv).2.2
    · exact (regular 1 v hv).1.2
  · cases p
    · exact (a2_bound v hv).2
    · exact (a2_bound v hv).1

theorem decaying_order (p : Bool) (a : ℕ) (ha : a=1 ∨ a=2) (v : ℝ) (hv : 0<v) :
    |V p a v| ≤ 7*(1+(v⁻¹)^a)*Real.exp (-v) := by
  have hi : 0 ≤ v⁻¹ := (inv_pos.mpr hv).le
  have h1 : 1 ≤ 7*(1+v⁻¹) := by linarith
  have h2 : 1+v⁻¹ ≤ 7*(1+v⁻¹) := by linarith
  have h3 : 1+v⁻¹ ≤ 7*(1+(v⁻¹)^2) := by nlinarith [sq_nonneg (v⁻¹-1),sq_nonneg v⁻¹]
  have h4 : 1+3*v⁻¹+3*(v⁻¹)^2 ≤ 7*(1+(v⁻¹)^2) := by nlinarith [sq_nonneg (v⁻¹-1),sq_nonneg v⁻¹]
  rcases ha with rfl|rfl <;> cases p <;>
    simp only [V,if_false,if_true,Bool.false_eq_true,Vm,Vp,one_ne_zero,if_neg (by decide : ¬(2:ℕ)=1),
      abs_neg,abs_mul,abs_of_pos (Real.exp_pos _),one_div,div_eq_mul_inv,←inv_pow,pow_one,one_mul,
      abs_of_pos (show 0<1+v⁻¹ by positivity),
      abs_of_pos (show 0<1+3*v⁻¹+3*(v⁻¹)^2 by positivity)]
  · exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  · simpa using mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-v)).le
  · exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  · exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le

end Input3UniformCollarColumns
