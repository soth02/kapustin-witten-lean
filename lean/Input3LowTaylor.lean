import Input3UniformCollarColumns

open GmOffDiagSym159 Input3CollarColumns Input3UniformCollarColumns
set_option autoImplicit false
noncomputable section
namespace Input3LowTaylor

private theorem segment (F G : ℝ → ℝ) (h : ∀ t, HasDerivAt F (G t) t) (h0 : F 0 = 0)
    (v M : ℝ) (hv : 0<v) (hb : ∀ t, 0 ≤ t → t ≤ v → |G t| ≤ M) : |F v| ≤ v*M := by
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t (_ : t ∈ Set.Icc 0 v) => (h t).hasDerivWithinAt)
    (fun t (ht : t ∈ Set.Ico 0 v) => hb t ht.1 ht.2.le) v ⟨hv.le,le_rfl⟩
  simpa [h0,mul_comm] using hh

noncomputable def m (a : ℕ) : ℝ := if a=1 then 1 else 3

theorem sinh_error (v : ℝ) (hv : 0<v) (hv1 : v≤1) :
    |Real.sinh v-v| ≤ v^2*Real.exp 1 := by
  have hf t := (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
  have h := segment (fun t => Real.sinh t-t) (fun t => Real.cosh t-1) hf (by simp)
    v (v*Real.exp 1) hv (by
      intro t ht htv
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_cosh t))]
      have h1 : Real.cosh t-1 ≤ Real.sinh t := by
        linarith [Real.cosh_sub_sinh t,Real.exp_le_one_iff.2 (neg_nonpos.mpr ht)]
      rcases ht.eq_or_lt with rfl|ht'
      · simp; have := Real.exp_pos 1; positivity
      · have h2 := (regular 1 t ht').1.2
        rw [Rp_one] at h2
        exact h1.trans ((le_abs_self _).trans (h2.trans (by gcongr; exact htv.trans hv1))))
  nlinarith only [h]

theorem middle_error (v : ℝ) (hv : 0<v) (hv1 : v≤1) :
    |Rp 2 v-v^2/3| ≤ v^3*Real.exp 1 := by
  let F := fun t : ℝ => t*Real.cosh t-Real.sinh t-t^3/3
  have hf (t : ℝ) : HasDerivAt F (t*(Real.sinh t-t)) t := by
    have h := ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t)
    convert h.sub ((hasDerivAt_pow 3 t).div_const 3) using 1
    dsimp; ring
  have h := segment F _ hf (by simp [F]) v (v^3*Real.exp 1) hv (by
    intro t ht htv
    rcases ht.eq_or_lt with rfl|ht'
    · simp; positivity
    · rw [abs_mul,abs_of_pos ht']
      calc
        _ ≤ t*(t^2*Real.exp 1) := mul_le_mul_of_nonneg_left (sinh_error t ht' (htv.trans hv1)) ht'.le
        _ ≤ v*(v^2*Real.exp 1) := by gcongr
        _ = _ := by ring)
  have he : Rp 2 v-v^2/3 = F v/v := by dsimp [Rp,F]; field_simp; ring
  rw [he,abs_div,abs_of_pos hv,div_le_iff₀ hv]
  nlinarith only [h]

theorem last_bound (v : ℝ) (hv : 0<v) (hv1 : v≤1) : |Rm 2 v| ≤ v^3*Real.exp 1 := by
  let G := fun t : ℝ => (t^2+3)*Real.sinh t-3*t*Real.cosh t
  have hg (t : ℝ) : HasDerivAt G (t*(t*Real.cosh t-Real.sinh t)) t := by
    have ht := ((hasDerivAt_pow 2 t).add_const 3).mul (Real.hasDerivAt_sinh t)
    convert ht.sub (((hasDerivAt_id t).const_mul 3).mul (Real.hasDerivAt_cosh t)) using 1
    dsimp; ring
  have h := segment G _ hg (by simp [G]) v (v^4*Real.exp 1) hv (by
    intro t ht htv
    rcases ht.eq_or_lt with rfl|ht'
    · simp; positivity
    · rw [show t*Real.cosh t-Real.sinh t=t*Rp 2 t by dsimp [Rp]; field_simp; ring,abs_mul,abs_mul,abs_of_pos ht']
      have hR := (a2_bound t ht').1
      calc
        _ ≤ t*(t*(t^2*Real.exp t)) := by gcongr
        _ ≤ v*(v*(v^2*Real.exp 1)) := by gcongr; exact htv.trans hv1
        _ = _ := by ring)
  have he : Rm 2 v = G v/v^2 := by dsimp [Rm,G]; field_simp [hv.ne']; ring
  rw [he,abs_div,abs_of_pos (sq_pos_of_pos hv),div_le_iff₀ (sq_pos_of_pos hv)]
  nlinarith only [h]

theorem regular_normalized (a : ℕ) (ha : a=1 ∨ a=2) (v : ℝ) (hv : 0<v) (hv1 : v≤1) :
    |Rp a v/(v^a)-(m a)⁻¹| ≤ Real.exp 1*v ∧ |Rm a v| ≤ Real.exp 1*v^(a+1) := by
  have hR : |Rp a v-v^a*(m a)⁻¹| ≤ Real.exp 1*v^(a+1) := by
    rcases ha with rfl|rfl
    · simpa [Rp,m,mul_comm] using sinh_error v hv hv1
    · simpa [m,div_eq_mul_inv,mul_comm] using middle_error v hv hv1
  constructor
  · rw [show Rp a v/v^a - (m a)⁻¹ = (Rp a v-v^a*(m a)⁻¹)/v^a by field_simp,abs_div,
       abs_of_pos (pow_pos hv _),div_le_iff₀ (pow_pos hv _)]
    simpa only [pow_succ,mul_assoc,mul_left_comm,mul_comm] using hR
  · rcases ha with rfl|rfl
    · have h : |Rm 1 v| ≤ v^2*Real.exp v := (a2_bound v hv).1
      exact h.trans (by rw [mul_comm]; gcongr)
    · simpa [mul_comm] using last_bound v hv hv1

end Input3LowTaylor
