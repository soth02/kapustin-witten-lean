import Input3ColumnODE
import Input3LowOuter
import GmOffDiagUpperCoefficientSixJet169
open GmOffDiagSym159 Input3CollarBlocks
set_option autoImplicit false
noncomputable section
namespace Input3EulerColumns

noncomputable def sig (p : Bool) : ℝ := if p then 1 else -1
noncomputable def d (p q : Bool) (a : ℕ) : ℝ := (sig p+sig q)*a
noncomputable def F (p q : Bool) (a : ℕ) (x z L : ℝ) :=
  (V p a (L*x)-R p a (L*x)*qa a L)*R q a (L*z)
noncomputable def B (p q : Bool) (a : ℕ) (x z L : ℝ) := R p a (L*x)*R q a (L*z)
noncomputable def q1 (a : ℕ) (L : ℝ) := L*deriv (qa a) L
noncomputable def q2 (a : ℕ) (L : ℝ) := q1 a L+L^2*iteratedDeriv 2 (qa a) L
noncomputable def B1 (p q : Bool) (a : ℕ) (x z L : ℝ) := d p q a*B p q a x z L+
  L*x*B (!p) q a x z L+L*z*B p (!q) a x z L
noncomputable def F1 (p q : Bool) (a : ℕ) (x z L : ℝ) := d p q a*F p q a x z L+
  L*x*F (!p) q a x z L+L*z*F p (!q) a x z L-q1 a L*B p q a x z L
noncomputable def F2 (p q : Bool) (a : ℕ) (x z L : ℝ) := d p q a*F1 p q a x z L+
  L*x*(F (!p) q a x z L+F1 (!p) q a x z L)+L*z*(F p (!q) a x z L+F1 p (!q) a x z L)-
  q2 a L*B p q a x z L-q1 a L*B1 p q a x z L

private theorem scaleD (p : Bool) {a : ℕ} {x L : ℝ} {f g : ℝ → ℝ}
    (h : Input3ColumnODE.ColumnEq a 1 (L*x) f g) (hx : 0<x) (hL : 0<L) :
    let H := fun (b : Bool) t => if b then f t else g t
    HasDerivAt (fun t => H p (t*x)) (sig p*a/L * H p (L*x)+x*H (!p) (L*x)) L := by
  intro H
  have hh : Input3ColumnODE.ColumnEq a 1 (x*L) f g := mul_comm L x ▸ h
  have hs := Input3ColumnODE.scale hh hx hL
  cases p
  · convert hs.2 using 1
    · funext t; simp [H,mul_comm]
    · simp [sig,H,mul_comm L x]; ring
  · convert hs.1 using 1
    · funext t; simp [H,mul_comm]
    · simp [sig,H,mul_comm L x]

theorem Rder (p : Bool) (a : ℕ) (ha : a=1 ∨ a=2) {x L : ℝ} (hx : 0<x) (hL : 0<L) :
    HasDerivAt (fun t => R p a (t*x)) (sig p*a/L*R p a (L*x)+x*R (!p) a (L*x)) L := by
  have h := scaleD p (Input3ColumnODE.regular_eq a ha (mul_pos hL hx)) hx hL
  cases p <;> exact h

theorem Vder (p : Bool) (a : ℕ) (ha : a=1 ∨ a=2) {x L : ℝ} (hx : 0<x) (hL : 0<L) :
    HasDerivAt (fun t => V p a (t*x)) (sig p*a/L*V p a (L*x)+x*V (!p) a (L*x)) L := by
  have h := scaleD p (Input3ColumnODE.decaying_eq a ha (mul_pos hL hx)) hx hL
  cases p <;> exact h

theorem q_smooth (a : ℕ) (ha : a=1 ∨ a=2) (L : ℝ) (hL : 1≤L) :
    ContDiffAt ℝ 6 (qa a) L := GmOffDiagUpperCoefficientSixJet169.q_smooth 6 a ha L hL

theorem fder (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) {x z L : ℝ} (hx : 0<x) (hz : 0<z) (hL : 1≤L) :
    HasDerivAt (F p q a x z) (F1 p q a x z L/L) L := by
  have hl : 0<L := by linarith
  have hq := ((q_smooth a ha L hL).differentiableAt (by norm_num)).hasDerivAt
  apply (((Vder p a ha hx hl).sub ((Rder p a ha hx hl).mul hq)).mul (Rder q a ha hz hl)).congr_deriv
  dsimp only [F1,d,F,q1,B]
  field_simp [hl.ne']
  ring

theorem bder (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) {x z L : ℝ} (hx : 0<x) (hz : 0<z) (hL : 0<L) :
    HasDerivAt (B p q a x z) (B1 p q a x z L/L) L := by
  apply ((Rder p a ha hx hL).mul (Rder q a ha hz hL)).congr_deriv
  dsimp only [B1,d,B]
  field_simp [hL.ne']
  ring

theorem q1der (a : ℕ) (ha : a=1 ∨ a=2) (L : ℝ) (hL : 1≤L) :
    HasDerivAt (q1 a) (q2 a L/L) L := by
  have hl : 0<L := by linarith
  have hs : ContDiffAt ℝ 1 (deriv (qa a)) L :=
    ((q_smooth a ha L hL).fderiv_right (m:=1) (by exact_mod_cast (by decide : 1+1≤6))).clm_apply contDiffAt_const
  have h := hs.differentiableAt (by norm_num)
  apply ((hasDerivAt_id' L).mul h.hasDerivAt).congr_deriv
  simp only [q2,q1,iteratedDeriv_succ,iteratedDeriv_zero]
  field_simp [hl.ne']
  ring

theorem f1der (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) {x z L : ℝ} (hx : 0<x) (hz : 0<z) (hL : 1≤L) :
    HasDerivAt (F1 p q a x z) (F2 p q a x z L/L) L := by
  have hl : 0<L := by linarith
  have hp := (fder p q a ha hx hz hL).const_mul (d p q a)
  have hu := ((hasDerivAt_id' L).mul_const x).mul (fder (!p) q a ha hx hz hL)
  have hv := ((hasDerivAt_id' L).mul_const z).mul (fder p (!q) a ha hx hz hL)
  have hb := (q1der a ha L hL).mul (bder p q a ha hx hz hl)
  apply (((hp.add hu).add hv).sub hb).congr_deriv
  dsimp only [F2,id]
  field_simp [hl.ne']
  ring

end Input3EulerColumns
