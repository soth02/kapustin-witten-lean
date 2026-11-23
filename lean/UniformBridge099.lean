/-
Packet 099 -- parent bridge.  Consumes lane B (generic Schur estimate) and
lane C (exact family difference and S -> Q transport) and reduces the frozen
comparison P099 to lane A's two ACTUAL coupling bounds and nothing else.

After this module the only remaining premise is
  `∀ i, ∑ j, |S096 h i j| ≤ 2 + 2/p`  and its column twin.
-/
import UniformJoin099
import FiniteSchur099
import ModeDifference099

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWUniform099

open Finset

/-- The coupling quadratic form is bounded by `4/p` times the Euclidean square,
given the actual row and column bounds on `S096`. -/
theorem qForm_abs_le {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (z : Fin 48 → ℝ)
    (hrow : ∀ i : Fin 24, ∑ j : Fin 24, |KWPhysK2096.S096 h i j|
      ≤ 2 + 2 / KWPhysK2096.p096 h)
    (hcol : ∀ j : Fin 24, ∑ i : Fin 24, |KWPhysK2096.S096 h i j|
      ≤ 2 + 2 / KWPhysK2096.p096 h) :
    |qForm099 h z| ≤ (4 / KWPhysK2096.p096 h) * (∑ a : Fin 48, (z a) ^ 2) := by
  have hb := two_add_le_four_div h0 h1
  have hQr : ∀ a : Fin 48, ∑ b : Fin 48, |Q099 h a b| ≤ 4 / KWPhysK2096.p096 h :=
    fun a => le_trans (KWModeDiff099.Q_row_abs_le hrow a) hb
  have hQc : ∀ b : Fin 48, ∑ a : Fin 48, |Q099 h a b| ≤ 4 / KWPhysK2096.p096 h :=
    fun b => le_trans (KWModeDiff099.Q_col_abs_le hcol b) hb
  have := KWSchur099.quad_abs_le (Q099 h) (4 / KWPhysK2096.p096 h) z hQr hQc
  simpa [qForm099] using this

/-- **P099 reduced to the actual coupling bounds.**  No other premise remains:
the diagonal block `R096` never appears, because it cancels in the difference. -/
theorem comparison_of_S_bounds {n h : ℝ} (hn : 2 ≤ n) (h0 : 0 < h) (h1 : h < 1)
    (z : Fin 48 → ℝ)
    (hrow : ∀ i : Fin 24, ∑ j : Fin 24, |KWPhysK2096.S096 h i j|
      ≤ 2 + 2 / KWPhysK2096.p096 h)
    (hcol : ∀ j : Fin 24, ∑ i : Fin 24, |KWPhysK2096.S096 h i j|
      ≤ 2 + 2 / KWPhysK2096.p096 h) :
    (n - 2) ^ 2 / KWPhysK2096.p096 h * (∑ a : Fin 48, (z a) ^ 2)
      ≤ physFormN099 n h z - KWPhysK2096.physForm096 h z :=
  comparison_of_suppliers hn h0 h1 z (KWModeDiff099.physFormN_sub n h z)
    (qForm_abs_le h0 h1 z hrow hcol)

end KWUniform099
