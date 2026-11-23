/-
Packet 097 -- the structural assembly and the parent's critical path.

`KtabAsm097` is the SAME block assembly as `Kphys2_096`, with the two
derivative-carrying blocks replaced by the frozen tables `Rtab097` / `Stab097`.
Because the assembly is structural, `phys_eq_asm097` needs only the two universal
lane identities and no per-entry case analysis: the 2304-case literal bridge
`Ktab097 = KtabAsm097` is NOT on the critical path.

`noncomputable` on every real-valued definition (PI check angular-054-claude-02).
-/
import PhysicalK2Join097

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWJoin097

open Finset KWPhysK2096 KWCoords096 KWMatrix062

/-- `[[Rtab + (4/p+2) I, -2 Stab], [2 Stab, Rtab + (4/p+2) I]]`. -/
noncomputable def RdTab097 (h : ℝ) (i j : Fin 24) : ℝ :=
  KWSparse097.Rtab097 h i j + (if i = j then 4 / p096 h + 2 else 0)

noncomputable def KtabAsm097 (h : ℝ) (a b : Fin 48) : ℝ :=
  if a.val < 24 then
    (if b.val < 24 then RdTab097 h (half096 a) (half096 b)
     else -2 * KWSparse097.Stab097 h (half096 a) (half096 b))
  else
    (if b.val < 24 then 2 * KWSparse097.Stab097 h (half096 a) (half096 b)
     else RdTab097 h (half096 a) (half096 b))

/-- **The physical matrix IS the structural table**, given only the two universal
lane identities.  No positivity, no per-entry enumeration, no premise on the
block signs. -/
theorem phys_eq_asm097 (h : ℝ)
    (hR : ∀ i j : Fin 24, R096 h i j = KWSparse097.Rtab097 h i j)
    (hS : ∀ i j : Fin 24, S096 h i j = KWSparse097.Stab097 h i j)
    (a b : Fin 48) :
    Kphys2_096 h a b = KtabAsm097 h a b := by
  simp only [Kphys2_096, KtabAsm097, Rd096, RdTab097, hR, hS]

/-- **P097, reduced to lane A, lane B and lane C on the structural table.** -/
theorem physicalK2_nonneg097_of_lanes (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hR : ∀ i j : Fin 24, R096 h i j = KWSparse097.Rtab097 h i j)
    (hS : ∀ i j : Fin 24, S096 h i j = KWSparse097.Stab097 h i j)
    (hcross : ∀ a b : Fin 48, blockOf062 a ≠ blockOf062 b → Kc096 (KtabAsm097 h) a b = 0)
    (hblocks : ∀ (y : Fin 48 → ℝ) (p : Fin 14),
      0 ≤ ∑ a ∈ blockSet062 p, ∑ b ∈ blockSet062 p,
            y a * Kc096 (KtabAsm097 h) a b * y b)
    (z : Fin 48 → ℝ) :
    0 ≤ physForm096 h z := by
  have hK : ∀ a b : Fin 48, Kphys2_096 h a b = KtabAsm097 h a b := phys_eq_asm097 h hR hS
  have hcg : ∀ a b : Fin 48, Kc096 (Kphys2_096 h) a b = Kc096 (KtabAsm097 h) a b := by
    intro a b
    have : (fun i j => Kphys2_096 h i j) = (fun i j => KtabAsm097 h i j) := by
      funext i j; exact hK i j
    simp only [this]
  refine physicalK2_nonneg096_of_blockSets h h0 h1 (fun a b hab => ?_) (fun y p => ?_) z
  · rw [hcg a b]; exact hcross a b hab
  · have := hblocks y p
    calc (0 : ℝ) ≤ ∑ a ∈ blockSet062 p, ∑ b ∈ blockSet062 p,
              y a * Kc096 (KtabAsm097 h) a b * y b := this
      _ = ∑ a ∈ blockSet062 p, ∑ b ∈ blockSet062 p,
              y a * Kc096 (Kphys2_096 h) a b * y b := by
            refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
            rw [hcg a b]

end KWJoin097
