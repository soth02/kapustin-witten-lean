import Cover449
import Codomain388
import Review272
noncomputable section
set_option autoImplicit false
open Set Filter Topology
namespace KWSeam449
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272

theorem shift_height (k : ℕ) (z : Fin 3 → ℤ) (p : Point) : shift k z p 3 = p 3 := by
  have hn : ¬ (3 : Fin 4).val < 3 := by decide
  simp only [shift, hn, dite_false]

theorem circle_shift (b x : ℝ) (m : ℤ) :
    ((x + b * m : ℝ) : AddCircle b) = (x : AddCircle b) := by
  have he : b * (m : ℝ) = m • b := (mul_comm b (m : ℝ)).trans (zsmul_eq_mul b m).symm
  rw [he, AddCircle.coe_add b, AddCircle.coe_zsmul b, AddCircle.coe_period b, smul_zero, add_zero]

theorem lift_shift (k : ℕ) (u : MState k) (z : Fin 3 → ℤ) (p : Point) :
    lift k u (shift k z p) = lift k u p := by
  have h3 := shift_height k z p
  unfold lift
  split_ifs with h1 h2 h2
  · congr 1
    apply Prod.ext
    · funext j
      simp only [proj, shift, show j.castSucc.val < 3 from j.isLt, dite_true]
      change ((p j.castSucc + 2 * a k * (z j : ℝ) : ℝ) : AddCircle (2 * a k)) =
        ((p j.castSucc : ℝ) : AddCircle (2 * a k))
      exact circle_shift (2 * a k) (p j.castSucc) (z j)
    · exact Subtype.ext h3
  · exact (h2 (h3 ▸ h1)).elim
  · exact (h1 (h3.symm ▸ h2)).elim
  · rfl

theorem lift_shift_eq_T268 (k : ℕ) (u : MState k) (z : Fin 3 → ℤ)
    {q : Point} (hq : q ∈ Q0box k) :
    lift k u (shift k z q) = T268 k u q :=
  (lift_shift k u z q).trans (KWC388.lift_eq_T268 k u hq)
end KWSeam449
