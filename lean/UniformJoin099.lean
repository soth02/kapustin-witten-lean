/-
Packet 099 -- the parent JOIN, stated with its three suppliers as explicit
hypotheses.  Compiling this module fixes the exact interfaces lanes A, B and C
must deliver, before any of them returns.  `UniformFinal099` then discharges the
hypotheses and states the unconditional P099.

No structural premise about R096 appears anywhere: the untouched diagonal block
cancels identically in the family difference.
-/
import UniformData099

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWUniform099

open Finset

/-- `p = 1 - h^2` is positive on the open interval. -/
theorem p_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < KWPhysK2096.p096 h := by
  have : h ^ 2 < 1 := by nlinarith
  simpa [KWPhysK2096.p096] using sub_pos.mpr this

/-- `p ≤ 1`, hence the crude bound `2 + 2/p ≤ 4/p` used to simplify the constant. -/
theorem two_add_le_four_div {h : ℝ} (h0 : 0 < h) (h1 : h < 1) :
    2 + 2 / KWPhysK2096.p096 h ≤ 4 / KWPhysK2096.p096 h := by
  have hp : 0 < KWPhysK2096.p096 h := p_pos h0 h1
  have hle : KWPhysK2096.p096 h ≤ 1 := by
    have : 0 ≤ h ^ 2 := sq_nonneg h
    simp only [KWPhysK2096.p096]; linarith
  have h2 : (2 : ℝ) ≤ 2 / KWPhysK2096.p096 h := by
    rw [le_div_iff₀ hp]; linarith
  have : 4 / KWPhysK2096.p096 h = 2 / KWPhysK2096.p096 h + 2 / KWPhysK2096.p096 h := by
    field_simp; ring
  linarith [this ▸ (le_refl (4 / KWPhysK2096.p096 h))]

/-- **The parent join.**  Given
  * `hdiff` : the exact family-difference identity (lane C),
  * `hQ`    : the absolute bound on the coupling quadratic form (lanes A+B+C),
the frozen comparison follows by elementary algebra and `n ≥ 2`. -/
theorem comparison_of_suppliers {n h : ℝ} (hn : 2 ≤ n) (h0 : 0 < h) (h1 : h < 1)
    (z : Fin 48 → ℝ)
    (hdiff : physFormN099 n h z - KWPhysK2096.physForm096 h z
      = ((n ^ 2 - 4) / KWPhysK2096.p096 h) * (∑ a : Fin 48, (z a) ^ 2)
        + (n - 2) * qForm099 h z)
    (hQ : |qForm099 h z| ≤ (4 / KWPhysK2096.p096 h) * (∑ a : Fin 48, (z a) ^ 2)) :
    (n - 2) ^ 2 / KWPhysK2096.p096 h * (∑ a : Fin 48, (z a) ^ 2)
      ≤ physFormN099 n h z - KWPhysK2096.physForm096 h z := by
  have hp : 0 < KWPhysK2096.p096 h := p_pos h0 h1
  set Z : ℝ := ∑ a : Fin 48, (z a) ^ 2 with hZdef
  have hZ : 0 ≤ Z := Finset.sum_nonneg (fun a _ => sq_nonneg (z a))
  have hn0 : 0 ≤ n - 2 := by linarith
  -- lower bound on the coupling contribution
  have hlow : -((4 / KWPhysK2096.p096 h) * Z) ≤ qForm099 h z :=
    neg_le_of_abs_le hQ
  have hmul : (n - 2) * (-((4 / KWPhysK2096.p096 h) * Z)) ≤ (n - 2) * qForm099 h z :=
    mul_le_mul_of_nonneg_left hlow hn0
  rw [hdiff]
  have hkey : (n - 2) ^ 2 / KWPhysK2096.p096 h * Z
      = ((n ^ 2 - 4) / KWPhysK2096.p096 h) * Z
        + (n - 2) * (-((4 / KWPhysK2096.p096 h) * Z)) := by
    field_simp
    ring
  rw [hkey]
  exact add_le_add_left hmul _

end KWUniform099
