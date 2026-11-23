import Input3UniformModes
import GmOffDiagRadialDenominator160
open GmOffDiagSym159
set_option autoImplicit false
noncomputable section
namespace Input3CollarColumns

private theorem from_origin (f g : ℝ → ℝ) (h0 : f 0 = 0)
    (hf : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) (v : ℝ) (hv : 0 ≤ v) :
    0 ≤ f v := by
  have h := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    ((continuous_iff_continuousAt.mpr (fun x => (hf x).continuousAt)).continuousOn)
    (fun x _ => (hf x).hasDerivWithinAt) (fun x hx => hg x (interior_subset hx))
  simpa only [h0] using h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hv) hv

theorem regular (a : ℕ) (v : ℝ) (hv : 0 < v) :
    (|Rp a v| ≤ Real.exp v ∧ |Rp a v| ≤ v*Real.exp v) ∧
    (|Rm a v| ≤ Real.exp v ∧ |Rm a v| ≤ v*Real.exp v) := by
  have h1 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Real.sinh x - x :=
    from_origin (fun x => Real.sinh x-x) (fun x => Real.cosh x-1) (by simp)
      (fun t => (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t))
      (fun t _ => sub_nonneg.mpr (Real.one_le_cosh t)) x hx
  have h2 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ x*Real.cosh x-Real.sinh x :=
    from_origin (fun x => x*Real.cosh x-Real.sinh x) (fun x => x*Real.sinh x) (by simp)
      (fun t => by
        convert ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t) using 1
        dsimp
        ring) (fun t ht => mul_nonneg ht (by linarith [h1 t ht])) x hx
  have h3 : 0 ≤ (v^2+3)*Real.sinh v-3*v*Real.cosh v :=
    from_origin (fun x => (x^2+3)*Real.sinh x-3*x*Real.cosh x) (fun x => x*(x*Real.cosh x-Real.sinh x)) (by simp)
      (fun t => by
        have hleft := ((hasDerivAt_pow 2 t).add_const 3).mul (Real.hasDerivAt_sinh t)
        have hright := ((hasDerivAt_id t).const_mul 3).mul (Real.hasDerivAt_cosh t)
        convert hleft.sub hright using 1
        dsimp
        ring) (fun t ht => mul_nonneg ht (h2 t ht)) v hv.le
  have hc : Real.cosh v ≤ Real.exp v := by linarith [Real.cosh_add_sinh v,h1 v hv.le]
  have hs : Real.sinh v ≤ Real.exp v := by linarith [Real.cosh_add_sinh v,Real.one_le_cosh v]
  have hs' : Real.sinh v ≤ v*Real.exp v := by
    linarith [h2 v hv.le,mul_le_mul_of_nonneg_left hc hv.le]
  have hm0 : 0 ≤ Real.cosh v-Real.sinh v/v := by
    rw [sub_nonneg,div_le_iff₀ hv]; linarith [h2 v hv.le]
  have hm1 : Real.cosh v-Real.sinh v/v ≤ Real.sinh v := by
    have hdiv : 1 ≤ Real.sinh v/v := (le_div_iff₀ hv).2 (by linarith [h1 v hv.le])
    linarith [Real.cosh_sub_sinh v,(Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.le))]
  have hl0 : 0 ≤ Real.sinh v-3*Real.cosh v/v+3*Real.sinh v/v^2 := by
    field_simp [hv.ne']
    apply div_nonneg _ (by positivity)
    nlinarith only [mul_nonneg hv.le h3]
  have hl1 : Real.sinh v-3*Real.cosh v/v+3*Real.sinh v/v^2 ≤ Real.sinh v := by
    field_simp [hv.ne']
    apply (div_le_iff₀ (by positivity)).2
    nlinarith only [mul_nonneg hv.le (h2 v hv.le)]
  have bounds (r : ℝ) (hr : 0 ≤ r) (h : r ≤ Real.sinh v) :
      |r| ≤ Real.exp v ∧ |r| ≤ v*Real.exp v := by
    rw [abs_of_nonneg hr]
    exact ⟨h.trans hs,h.trans hs'⟩
  by_cases ha : a=1
  · simpa [Rp,Rm,ha] using And.intro (bounds _ (by linarith [h1 v hv.le]) le_rfl) (bounds _ hm0 hm1)
  · simpa [Rp,Rm,ha] using And.intro (bounds _ hm0 hm1) (bounds _ hl0 hl1)

noncomputable def D (y : ℝ) := 1+3*y⁻¹+3*(y⁻¹)^2

theorem decaying (a : ℕ) (y v : ℝ) (hy : 0<y) (hv : y≤v) :
    |Vp a v| ≤ D y*Real.exp (-v) ∧ |Vm a v| ≤ D y*Real.exp (-v) := by
  have hv' := hy.trans_le hv
  have hi : 0 < v⁻¹ := inv_pos.mpr hv'
  have hj : v⁻¹ ≤ y⁻¹ := (inv_le_inv₀ hv' hy).2 hv
  have hsq := pow_le_pow_left₀ hi.le hj 2
  have h1 : 1 ≤ D y := by dsimp [D]; nlinarith [inv_pos.mpr hy,sq_nonneg y⁻¹]
  have h2 : 1+1/v ≤ D y := by dsimp [D]; rw [one_div]; nlinarith [inv_pos.mpr hy]
  have h3 : 1+3/v+3/v^2 ≤ D y := by dsimp [D]; simp only [div_eq_mul_inv,←inv_pow]; linarith
  by_cases ha : a=1
  · simp only [Vp,Vm,if_pos ha,abs_neg,abs_mul,abs_of_pos (Real.exp_pos _),
      abs_of_pos (show 0<1+1/v by positivity)]
    constructor
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-v)).le
    · exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  · simp only [Vp,Vm,if_neg ha,abs_neg,abs_mul,abs_of_pos (Real.exp_pos _),
      abs_of_pos (show 0<1+1/v by positivity),abs_of_pos (show 0<1+3/v+3/v^2 by positivity)]
    exact ⟨mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le,
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le⟩

theorem correction (a : ℕ) (ha : a=1 ∨ a=2) (L : ℝ) (hL : 1 ≤ L) :
    |qa a L| ≤ 4*Real.exp (-8*L) := by
  rcases ha with rfl|rfl
  · have h := (GmOffDiagRadialDenominator160.column_one L hL).2.2.2.2
    exact (abs_of_pos h.1).trans_le h.2
  · have h := (GmOffDiagRadialDenominator160.column_two L hL).2.2.2.2
    exact (abs_of_pos h.1).trans_le h.2

end Input3CollarColumns
