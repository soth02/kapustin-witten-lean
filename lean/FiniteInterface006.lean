/-
Branch finite-block-sparse-006 -- the four-way universal structural block
interface.  `finite_interface006` packages exactly the four premises
`hcross`, `hhard`, `hpair`, `hquart` of `KWSigns097.physicalK2_nonneg097_of_ABC`.
No structural, derivative, sign, partition or coverage assumption is added:
the only hypotheses are `0 < h` and `h < 1`.
-/
import CrossDispatch006
import RestrictionDispatch006
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace KWFinite006
open Finset KWMatrix062 KWCoords096 KWSparse097 KWPhysK2096 KWJoin097

/-- **The finite structural block interface.** -/
theorem finite_interface006 (h : ℝ) (h0 : 0 < h) (h1 : h < 1) :
    (∀ a b : Fin 48, blockOf062 a ≠ blockOf062 b → Kc096 (KtabAsm097 h) a b = 0) ∧
    (∀ (b : Fin 4) (i j : Fin 6),
      Kc096 (KtabAsm097 h) (hardSlot096 b i) (hardSlot096 b j) = KWHardK2094.K2block094 b h i j) ∧
    (∀ (b : Fin 8) (i j : Fin 2),
      Kc096 (KtabAsm097 h) (pairSlot096 b i) (pairSlot096 b j) = KWRemaining095.K2pair095 b h i j) ∧
    (∀ (b : Fin 2) (i j : Fin 4),
      Kc096 (KtabAsm097 h) (quartSlot096 b i) (quartSlot096 b j) = KWRemaining095.K2quartet095 b h i j) :=
  ⟨cross_all006 h h0 h1, hard_all006 h h0 h1, pair_all006 h h0 h1, quartet_all006 h h0 h1⟩

end KWFinite006
