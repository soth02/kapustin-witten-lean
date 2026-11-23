/-
compact-leaf-o-repair-lean-117: the pointwise divergence certificate behind (E-O1) and Hardy.
Pure fiber algebra on ℝ^24 with formal first-derivative data `dx dw dy` and formal mixed second
derivatives `hxw hxy hwy`, `s` standing for `1/y`. `divG` is the product-rule expansion of
`∂x Gx + ∂w Gw + ∂y Gy` for
  Gx =  ⟨Px u, Pw ∂w u⟩ + ⟨Px u, Py ∂y u⟩ + s⟨Px u, M u⟩,
  Gw = −⟨Px u, Pw ∂x u⟩ + ⟨Pw u, Py ∂y u⟩ + s⟨Pw u, M u⟩,
  Gy = −⟨Px u, Py ∂x u⟩ − ⟨Pw u, Py ∂w u⟩ + s⟨Py u, M u⟩     (∂y s = −s²),
and `divH` is that of `∂y (s |u|²)`.  Identity: |H0|² = |∇u|² + divG + s²⟨u,Qu⟩ (E-O1, pointwise);
inequality: 5|H0|² − (|∇u|² + s²|u|²) ≥ 5 divG + 2 divH (O1 with constant 5 = 1 + Hardy's 4).
-/
import LeafOR1

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
namespace KWLeafO117

open KWLeafO112 KWLeafO112Review

def H0Vec (u dx dw dy : Fin 24 → ℝ) (s : ℝ) : Fin 24 → ℝ :=
  fun n => PxV dx n + PwV dw n + PyV dy n + s * MtV u n

def divG (u dx dw dy hxw hxy hwy : Fin 24 → ℝ) (s : ℝ) : ℝ :=
  (dot (PxV dx) (PwV dw) + dot (PxV u) (PwV hxw) + dot (PxV dx) (PyV dy) + dot (PxV u) (PyV hxy)
      + s * (dot (PxV dx) (MtV u) + dot (PxV u) (MtV dx)))
  + (-(dot (PxV dw) (PwV dx)) - dot (PxV u) (PwV hxw) + dot (PwV dw) (PyV dy) + dot (PwV u) (PyV hwy)
      + s * (dot (PwV dw) (MtV u) + dot (PwV u) (MtV dw)))
  + (-(dot (PxV dy) (PyV dx)) - dot (PxV u) (PyV hxy) - dot (PwV dy) (PyV dw) - dot (PwV u) (PyV hwy)
      + s * (dot (PyV dy) (MtV u) + dot (PyV u) (MtV dy)) - s ^ 2 * dot (PyV u) (MtV u))

def divH (u dy : Fin 24 → ℝ) (s : ℝ) : ℝ := 2 * s * dot u dy - s ^ 2 * dot u u

/-- Pointwise (E-O1): the cross terms are an exact divergence (null Lagrangian + symmetric `B_i`). -/
theorem cert_identity (u dx dw dy hxw hxy hwy : Fin 24 → ℝ) (s : ℝ) :
    dot (H0Vec u dx dw dy s) (H0Vec u dx dw dy s)
      = dot dx dx + dot dw dw + dot dy dy + divG u dx dw dy hxw hxy hwy s
        + s ^ 2 * (dot (MtV u) (MtV u) + dot (PyV u) (MtV u)) := by
  unfold H0Vec
  rw [H0_sq_expand]
  unfold divG
  linear_combination (cliff_xw dw dx) - dot_comm' (PwV dw) (PxV dx) + cliff_xy dy dx
    - dot_comm' (PyV dy) (PxV dx) + cliff_wy dy dw - dot_comm' (PyV dy) (PwV dw)
    + s * Bx_symm dx u + s * Bw_symm dw u + s * By_symm dy u

theorem dot_self_nonneg (x : Fin 24 → ℝ) : 0 ≤ dot x x := by
  unfold dot; exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))

theorem dot_hardy_square (u dy : Fin 24 → ℝ) (s : ℝ) :
    dot (fun n => 2 * dy n - s * u n) (fun n => 2 * dy n - s * u n)
      = 4 * dot dy dy - 4 * s * dot u dy + s ^ 2 * dot u u := by
  simp only [dot, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- Pointwise O1 certificate: `5|H0|² − (|∇u|² + s²|u|²) ≥ 5 divG + 2 divH`. -/
theorem cert_ineq (u dx dw dy hxw hxy hwy : Fin 24 → ℝ) (s : ℝ) :
    5 * divG u dx dw dy hxw hxy hwy s + 2 * divH u dy s
      ≤ 5 * dot (H0Vec u dx dw dy s) (H0Vec u dx dw dy s)
        - (dot dx dx + dot dw dw + dot dy dy + s ^ 2 * dot u u) := by
  rw [cert_identity u dx dw dy hxw hxy hwy s]
  have hQ := mul_nonneg (sq_nonneg s) (Q_corpus_nonneg u)
  have hsq := dot_self_nonneg (fun n => 2 * dy n - s * u n)
  rw [dot_hardy_square] at hsq
  have hx := dot_self_nonneg dx
  have hw := dot_self_nonneg dw
  unfold divH
  nlinarith

end KWLeafO117

#print axioms KWLeafO117.cert_identity
#print axioms KWLeafO117.cert_ineq
