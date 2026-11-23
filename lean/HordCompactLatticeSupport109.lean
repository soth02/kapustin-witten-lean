import HordCompactLocalIntegrability843

/-!
# HordCompactLatticeSupport109 (`ORDINARY-GM-P-PORT-A-UNIFORM-FINITE-LATTICE-SUPPORT-BO-Lean`)

Planner unit gm/109/U109F. For any compactly supported scalar `chi` on `ℝ⁴`, any original `k`
and any `R ≥ 0`, ONE natural `M` works for every point `p` of the closed horizontal box
`|p_j| ≤ R` (`j = 0,1,2`, height unrestricted) and every lattice index `m ∉ [-M, M]³`:
`chi (p + tau k m) = 0`.

Proof: `HordCompactLocalIntegrability843.compact_coord_bound` on `tsupport chi` gives `B ≥ 0`
with `|z_j| ≤ B` on the support. If `chi (p + tau k m) ≠ 0` then
`|p_j + 2 a_k m_j| ≤ B`, so `2 a_k |m_j| ≤ B + R`, hence `|m_j| ≤ ⌈(B + R) / (2 a_k)⌉₊ =: M`.
`M` is chosen before `p` and `m`. No smoothness, Green identity or solver is involved.
-/

set_option autoImplicit false

open HordCompactLocalIntegrability843

namespace HordCompactLatticeSupport109

/-- Coordinatewise step: a translate inside the support bound forces `|m_j| ≤ ⌈(B+R)/(2a_k)⌉₊`. -/
theorem coord_index_bound (k : ℕ) {B R x : ℝ} (n : ℤ)
    (h1 : |x + (n : ℝ) * (2 * KWMW268.a k)| ≤ B) (h2 : |x| ≤ R) :
    n ∈ Finset.Icc (-((⌈(B + R) / (2 * KWMW268.a k)⌉₊ : ℕ) : ℤ))
      ((⌈(B + R) / (2 * KWMW268.a k)⌉₊ : ℕ) : ℤ) := by
  have h2a : 0 < 2 * KWMW268.a k := by have := KWMW268.a_pos k; linarith
  obtain ⟨h1l, h1r⟩ := abs_le.mp h1
  obtain ⟨h2l, h2r⟩ := abs_le.mp h2
  have hN : (B + R) / (2 * KWMW268.a k) ≤ ((⌈(B + R) / (2 * KWMW268.a k)⌉₊ : ℕ) : ℝ) :=
    Nat.le_ceil _
  have hu : (n : ℝ) ≤ (B + R) / (2 * KWMW268.a k) := by
    rw [le_div_iff₀ h2a]; linarith
  have hl : (-(B + R)) / (2 * KWMW268.a k) ≤ (n : ℝ) := by
    rw [div_le_iff₀ h2a]; linarith
  rw [neg_div] at hl
  rw [Finset.mem_Icc]
  constructor
  · have : (-(((⌈(B + R) / (2 * KWMW268.a k)⌉₊ : ℕ) : ℤ)) : ℝ) ≤ (n : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  · have : (n : ℝ) ≤ ((((⌈(B + R) / (2 * KWMW268.a k)⌉₊ : ℕ) : ℤ)) : ℝ) := by
      push_cast; linarith
    exact_mod_cast this

theorem finite_translates_on_tangential_box (k : ℕ)
    (chi : KWTargetPerturbation.Point → ℝ) (hcs : HasCompactSupport chi)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ M : ℕ, ∀ p : KWTargetPerturbation.Point,
      (∀ j : Fin 3, |p (Fin.castSucc j)| ≤ R) →
        ∀ m : Fin 3 → ℤ, m ∉ indexBox M → chi (p + tau k m) = 0 := by
  obtain ⟨B, -, hB⟩ := compact_coord_bound (K := tsupport chi) hcs
  refine ⟨⌈(B + R) / (2 * KWMW268.a k)⌉₊, fun p hp m hm => ?_⟩
  by_contra hne
  apply hm
  have hmem : p + tau k m ∈ tsupport chi := subset_tsupport chi hne
  rw [indexBox, Fintype.mem_piFinset]
  intro j
  have h1 := hB _ hmem j
  simp only [Pi.add_apply, tau_castSucc] at h1
  exact coord_index_bound k (m j) h1 (hp j)

end HordCompactLatticeSupport109
