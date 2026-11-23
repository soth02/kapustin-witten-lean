import Input3EulerBounds
open GmOffDiagSym159 Input3CollarBlocks Input3EulerColumns Input3EulerCorrection
open Filter
set_option autoImplicit false
noncomputable section
namespace Input3EulerDerivatives

theorem smooth (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) {x z L : ℝ}
    (hx : 0<x) (hz : 0<z) (hL : 1≤L) : ContDiffAt ℝ 6 (F p q a x z) L := by
  have hl : 0<L := by linarith
  have hs (p : Bool) (w : ℝ) (hw : 0<w) : ContDiffAt ℝ 6 (fun t => R p a (t*w)) L := by
    have harg : ContDiffAt ℝ 6 (fun t : ℝ => t*w) L := contDiffAt_id.mul contDiffAt_const
    have hsh : ContDiffAt ℝ 6 (fun t : ℝ => Real.sinh (t*w)) L := Real.contDiff_sinh.contDiffAt.comp L harg
    have hch : ContDiffAt ℝ 6 (fun t : ℝ => Real.cosh (t*w)) L := Real.contDiff_cosh.contDiffAt.comp L harg
    cases p <;> rcases ha with rfl|rfl <;> simp [R,Rp,Rm] <;>
      apply_rules [ContDiffAt.add, ContDiffAt.sub, ContDiffAt.neg, ContDiffAt.div, ContDiffAt.mul, ContDiffAt.pow,
        hsh,hch,harg,contDiffAt_const,contDiffAt_id] <;> try positivity
  have hv : ContDiffAt ℝ 6 (fun t => V p a (t*x)) L := by
    have harg : ContDiffAt ℝ 6 (fun t : ℝ => t*x) L := contDiffAt_id.mul contDiffAt_const
    have he : ContDiffAt ℝ 6 (fun t : ℝ => Real.exp (-(t*x))) L := Real.contDiff_exp.contDiffAt.comp L harg.neg
    cases p <;> rcases ha with rfl|rfl <;> simp [V,Vp,Vm] <;>
      apply_rules [ContDiffAt.add,ContDiffAt.sub,ContDiffAt.div,ContDiffAt.inv,ContDiffAt.neg,
        ContDiffAt.mul,ContDiffAt.pow,he,harg,contDiffAt_const,contDiffAt_id] <;> try positivity
  exact (hv.sub ((hs p x hx).mul (q_smooth a ha L hL))).mul (hs q z hz)

theorem second (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) {x z L : ℝ}
    (hx : 0<x) (hz : 0<z) (hL : 1<L) :
    iteratedDeriv 2 (F p q a x z) L=(F2 p q a x z L-F1 p q a x z L)/L^2 := by
  have hl : 0<L := by linarith
  have hev : deriv (F p q a x z) =ᶠ[nhds L] fun t => F1 p q a x z t/t := by
    filter_upwards [lt_mem_nhds hL] with t ht
    exact (fder p q a ha hx hz ht.le).deriv
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,hev.deriv_eq]
  have h := ((f1der p q a ha hx hz hL.le).div (hasDerivAt_id' L) hl.ne').deriv
  convert h using 1
  field_simp [hl.ne']

/-- Finite radial derivatives at the nonzero interior radii of high coordinate stencils. -/
theorem jets :
    ∃ C : ℝ, 0<C ∧ ∀ (p q : Bool) (a : ℕ), (a=1 ∨ a=2) → ∀ x z L : ℝ,
      0<z → 2*z≤x → x≤4 → 1<L →
      ∀ k : ℕ, 1≤k → k≤2 → |iteratedDeriv k (F p q a x z) L|≤
        C*((z/x)*(L*x)*(1+L*x)^3*Real.exp (-(L*x)/4))*(L⁻¹)^k := by
  obtain ⟨A,hA,H⟩ := Input3EulerBounds.scaled
  refine ⟨2*A,by positivity,?_⟩
  intro p q a ha x z L hz hzx hx4 hL k hk hk2
  have hx : 0<x := by linarith
  have hl : 0<L := by linarith
  have hu := mul_pos hl hx
  have ht := div_pos hz hx
  have HE := Real.exp_pos (-(L*x)/4)
  have ⟨h1,h2⟩ := H p q a ha x z L hz hzx hx4 hL.le
  let W := (z/x)*(L*x)*(1+L*x)^3*Real.exp (-(L*x)/4)
  have hs : A*(L*x)*P x z L ≤ A*W := by
    dsimp only [P,W]
    have hh : (1+L*x)^2≤(1+L*x)^3 := by rw [pow_succ]; apply le_mul_of_one_le_right (sq_nonneg _) (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0≤A*(z/x)*(L*x)*Real.exp (-(L*x)/4))]
  have hs2 : A*(L*x)*(1+L*x)*P x z L = A*W := by dsimp [P,W]; ring
  have hw : 0≤W := by dsimp [W]; positivity
  interval_cases k
  · rw [iteratedDeriv_one,(fder p q a ha hx hz hL.le).deriv,abs_div,abs_of_pos hl,pow_one]
    change _ ≤ (2*A)*W*L⁻¹
    rw [←div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ hl.le
    nlinarith only [h1.trans hs,mul_nonneg hA.le hw]
  · rw [second p q a ha hx hz hL,abs_div,abs_of_nonneg (sq_nonneg L),inv_pow,←div_eq_mul_inv]
    apply div_le_div_of_nonneg_right _ (sq_nonneg L)
    have h := (abs_sub _ _).trans (add_le_add (h2.trans_eq hs2) (h1.trans hs))
    change _ ≤ (2*A)*W
    linarith

end Input3EulerDerivatives
