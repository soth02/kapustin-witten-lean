/-
Packet 097 -- the single conditional capstone.

`physicalK2_nonneg097_of_ABC` takes exactly the three lane outputs and nothing
else: lane A's universal `R096 = Rtab097`, lane B's universal `S096 = Stab097`,
and lane C's exhaustive restriction / cross-block statements about the STRUCTURAL
table `KtabAsm097`.  The fourteen accepted 094/095 block signs, the coordinate
transport, its surjectivity and the 062 partition are all discharged inside.

Discharging `hR` and `hS` turns this into the unconditional P097 target.

`noncomputable` on every real-valued definition (PI check angular-054-claude-02).
-/
import BlockSigns097

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSigns097

open Finset KWPhysK2096 KWCoords096 KWMatrix062 KWJoin097

/-- Column restriction is insensitive to replacing the physical matrix by the
structural table, once lanes A and B have supplied the two universal identities. -/
theorem Kc_asm097 (h : ℝ)
    (hR : ∀ i j : Fin 24, R096 h i j = KWSparse097.Rtab097 h i j)
    (hS : ∀ i j : Fin 24, S096 h i j = KWSparse097.Stab097 h i j)
    (a b : Fin 48) :
    Kc096 (Kphys2_096 h) a b = Kc096 (KtabAsm097 h) a b := by
  have : (fun i j => Kphys2_096 h i j) = (fun i j => KtabAsm097 h i j) := by
    funext i j; exact phys_eq_asm097 h hR hS i j
  simp only [this]

/-- **P097 conditional on lanes A, B and C only.** -/
theorem physicalK2_nonneg097_of_ABC (h : ℝ) (h0 : 0 < h) (h1 : h < 1)
    (hR : ∀ i j : Fin 24, R096 h i j = KWSparse097.Rtab097 h i j)
    (hS : ∀ i j : Fin 24, S096 h i j = KWSparse097.Stab097 h i j)
    (hcross : ∀ a b : Fin 48, blockOf062 a ≠ blockOf062 b → Kc096 (KtabAsm097 h) a b = 0)
    (hhard : ∀ (b : Fin 4) (i j : Fin 6),
      Kc096 (KtabAsm097 h) (hardSlot096 b i) (hardSlot096 b j) = KWHardK2094.K2block094 b h i j)
    (hpair : ∀ (b : Fin 8) (i j : Fin 2),
      Kc096 (KtabAsm097 h) (pairSlot096 b i) (pairSlot096 b j) = KWRemaining095.K2pair095 b h i j)
    (hquart : ∀ (b : Fin 2) (i j : Fin 4),
      Kc096 (KtabAsm097 h) (quartSlot096 b i) (quartSlot096 b j) = KWRemaining095.K2quartet095 b h i j)
    (z : Fin 48 → ℝ) :
    0 ≤ physForm096 h z := by
  refine physicalK2_nonneg097_of_restrictions h h0 h1 (fun a b hab => ?_)
    (fun b i j => ?_) (fun b i j => ?_) (fun b i j => ?_) z
  · rw [Kc_asm097 h hR hS a b]; exact hcross a b hab
  · rw [Kc_asm097 h hR hS]; exact hhard b i j
  · rw [Kc_asm097 h hR hS]; exact hpair b i j
  · rw [Kc_asm097 h hR hS]; exact hquart b i j

end KWSigns097
