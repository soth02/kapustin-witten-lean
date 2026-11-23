import BoxMod318
/-! Job 328 (repair attempt 2 of ORDINARY-HMU-SEAM-G2-Lean): lattice translates of the accepted 305 chart box.
`TBox k α β τ` is the translate of `Box k α β` by `-τ` (membership: `p + τ ∈ Box k α β`).  For a lattice vector τ
(τ 3 = 0, tangential coordinates in 2·a k·ℤ) the accepted `fderiv_FwS_transl` transports the accepted per-partial
modulus `partial_modulus_box` to the translate.  No arbitrary sets: every piece is a lattice translate. -/
noncomputable section
open Set Filter Metric
open scoped Topology

namespace KWG2328
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHoelder283S KWG1305S KWG2318

/-- Lattice vector: zero height component, tangential components in `2·a k·ℤ` (the hypothesis of `fderiv_FwS_transl`). -/
def IsLattice (k : ℕ) (τ : Point) : Prop :=
  τ 3 = 0 ∧ ∀ i : Fin 4, i ≠ 3 → ∃ n : ℤ, τ i = n * (2 * a k)

/-- The translate of `Box k α β` by `-τ`: `p ∈ TBox ↔ p + τ ∈ Box`. -/
def TBox (k : ℕ) (α β : ℝ) (τ : Point) : Set Point := (fun p : Point => p + τ) ⁻¹' Box k α β

theorem mem_TBox {k : ℕ} {α β : ℝ} {τ p : Point} : p ∈ TBox k α β τ ↔ p + τ ∈ Box k α β := Iff.rfl

theorem Box_open (k : ℕ) (α β : ℝ) : IsOpen (Box k α β) := by
  unfold Box
  exact isOpen_set_pi finite_univ fun i _ => by split_ifs <;> exact isOpen_Ioo

theorem Box_convex (k : ℕ) (α β : ℝ) : Convex ℝ (Box k α β) := by
  unfold Box
  exact convex_pi fun i _ => by split_ifs <;> exact convex_Ioo _ _

theorem TBox_open (k : ℕ) (α β : ℝ) (τ : Point) : IsOpen (TBox k α β τ) :=
  (Box_open k α β).preimage (continuous_id.add continuous_const)

theorem TBox_convex (k : ℕ) (α β : ℝ) (τ : Point) : Convex ℝ (TBox k α β τ) := by
  have := (Box_convex k α β).translate_preimage_right τ
  convert this using 2
  ext p; rw [mem_TBox, mem_preimage, add_comm]

theorem closure_TBox (k : ℕ) (α β : ℝ) (τ : Point) :
    closure (TBox k α β τ) = (fun p : Point => p + τ) ⁻¹' closure (Box k α β) :=
  ((Homeomorph.addRight τ).preimage_closure (Box k α β)).symm

theorem closure_TBox_slab {k : ℕ} {α β : ℝ} (hab : α < β) (hα : 0 < α) (hβ : β < 4) {τ : Point} (h3 : τ 3 = 0) :
    closure (TBox k α β τ) ⊆ Slab := by
  intro x hx
  rw [closure_TBox] at hx
  have := closure_Box_slab hab hα hβ hx
  simpa [Slab, h3] using this

/-- First test: the accepted per-partial modulus transfers to every lattice translate of the chart box. -/
theorem partial_modulus_tbox {k : ℕ} {mu : ℝ} {v : MState k} (hv : v ∈ HmuS k mu) {α β : ℝ}
    (h0 : 0 < α) (hab : α < β) (h4 : β < 4) {τ : Point} (hτ : IsLattice k τ) (i : Fin 4) :
    ∀ ε > 0, ∃ δ > 0, ∀ y ∈ TBox k α β τ, ∀ z ∈ TBox k α β τ, dist y z < δ →
      ‖fderiv ℝ (FwS k mu v) y (Pi.single i 1) - fderiv ℝ (FwS k mu v) z (Pi.single i 1)‖ < ε := by
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := partial_modulus_box hv h0 hab h4 i ε hε
  refine ⟨δ, hδ, fun y hy z hz hyz => ?_⟩
  have ey := fderiv_FwS_transl k mu v y τ hτ.1 hτ.2
  have ez := fderiv_FwS_transl k mu v z τ hτ.1 hτ.2
  rw [← ey, ← ez]
  exact h (y + τ) hy (z + τ) hz (by rwa [dist_add_right])

end KWG2328
