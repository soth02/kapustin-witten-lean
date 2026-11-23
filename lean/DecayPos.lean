import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory

namespace DecayPos

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem weighted_derivative {v g : ℝ → E} {lam b : ℝ} (hb : 0 < b)
    (hv : HasDerivAt v ((lam / b) • v b + g b) b) :
    HasDerivAt (fun s => s ^ (-lam) • v s) (b ^ (-lam) • g b) b := by
  have hp := Real.hasDerivAt_rpow_const (p := -lam) (Or.inl hb.ne')
  convert hp.smul hv using 1
  rw [smul_add, smul_smul]
  have he : (-lam) * b ^ (-lam - 1) + b ^ (-lam) * (lam / b) = 0 := by
    rw [Real.rpow_sub hb, Real.rpow_one]
    field_simp
    <;> ring
  rw [add_right_comm, ← add_smul, add_comm (b ^ (-lam) * (lam / b)), he,
    zero_smul, zero_add]

theorem variation {v g : ℝ → E} {lam b d : ℝ} (hb : 0 < b) (hbd : b ≤ d)
    (hg : ContinuousOn g (Ioc 0 d))
    (hv : ∀ s ∈ Ioc 0 d, HasDerivAt v ((lam / s) • v s + g s) s) :
    b ^ (-lam) • v b = d ^ (-lam) • v d -
      ∫ s in b..d, s ^ (-lam) • g s := by
  have hi : Icc b d ⊆ Ioc 0 d := fun s hs => ⟨hb.trans_le hs.1, hs.2⟩
  have hw : ContinuousOn (fun s : ℝ => s ^ (-lam)) (Icc b d) :=
    continuousOn_id.rpow_const (fun s hs => Or.inl (hb.trans_le hs.1).ne')
  have hint : IntervalIntegrable (fun s => s ^ (-lam) • g s) volume b d :=
    (hw.smul (hg.mono hi)).intervalIntegrable_of_Icc hbd
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => weighted_derivative (hb.trans_le ((uIcc_of_le hbd) ▸ hs).1)
      (hv s (hi ((uIcc_of_le hbd) ▸ hs)))) hint
  rw [ht]
  abel

theorem kernel_integral {lam b d : ℝ} (hl : 1 / 2 < lam)
    (hb : 0 < b) (hbd : b ≤ d) :
    (∫ s in b..d, s ^ (-2 * lam)) ≤ b ^ (1 - 2 * lam) / (2 * lam - 1) := by
  have hn : -2 * lam ≠ -1 := by linarith
  have hz : (0 : ℝ) ∉ uIcc b d := by
    rw [uIcc_of_le hbd]
    intro h
    linarith [h.1]
  rw [integral_rpow (Or.inr ⟨hn, hz⟩)]
  have hd : 0 ≤ d ^ (1 - 2 * lam) := Real.rpow_nonneg (le_trans hb.le hbd) _
  have he : -2 * lam + 1 = 1 - 2 * lam := by ring
  rw [he]
  have hp : 0 < 2 * lam - 1 := by linarith
  have heq : (d ^ (1 - 2 * lam) - b ^ (1 - 2 * lam)) / (1 - 2 * lam) =
      (b ^ (1 - 2 * lam) - d ^ (1 - 2 * lam)) / (2 * lam - 1) := by
    rw [show 1 - 2 * lam = -(2 * lam - 1) by ring, div_neg]
    ring
  rw [heq]
  exact div_le_div_of_nonneg_right (sub_le_self _ hd) hp.le

end DecayPos
