import Input3PhysicalKernel
import GmLiteralReal271

open KWTargetPerturbation GmOffDiagSym159 GmOffDiagOverlap159
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3PhysicalKernel

theorem row_separated (i : Fin 5) {y s : ℝ} (hy : 0 < y) (hy4 : y < 4)
    (hs : 0 < s) (hs4 : s < 4) (hne : y ≠ s) (r : Fin 3 → ℝ) :
    complexRow i (y,s) r = F216 (coeff i (y,s)) r :=
  GmSepAgree264.sep_agree264 i ((y,s),r) ⟨⟨hy,hy4,hs,hs4,hne⟩, Set.mem_univ _⟩

theorem flat_action (i : Fin 5) (p q : Point) (h : Guard p q) (u : KWFmu370.St) :
    KWXprimeU0.flat (physical i p q u) =
      (realRow i (disp p q) (p 3) (q 3)).mulVec (KWXprimeU0.flat u) := by
  rw [onGuard _ _ _ h.1 h.2.1 h.2.2]
  change KWXprimeU0.flat (KWXprimeU0.flat.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- The matrix of the physical operator on the fixed fibre, entry by entry. -/
theorem physical_entry (i : Fin 5) (p q : Point) (h : Guard p q) (k l : Fin 24) :
    ((KWXprimeU0.flat (physical i p q (KWXprimeU0.flat.symm (Pi.single l 1))) k : ℝ) : ℂ) =
      complexRow i (p 3,q 3) (disp p q) k l := by
  rw [flat_action _ _ _ h, LinearEquiv.apply_symm_apply]
  rw [Matrix.mulVec_single_one]
  exact congrArg (fun A : M24 => A k l)
    (GmLiteralReal271.literal_real271 i (p 3,q 3) (disp p q)).2.2

theorem separated_entry (i : Fin 5) (p q : Point) (hp : p ∈ KWMW272.Slab)
    (hq : q ∈ KWMW272.Slab) (hne : p 3 ≠ q 3) (k l : Fin 24) :
    ((KWXprimeU0.flat (physical i p q (KWXprimeU0.flat.symm (Pi.single l 1))) k : ℝ) : ℂ) =
      F216 (coeff i (p 3,q 3)) (disp p q) k l := by
  rw [physical_entry i p q ⟨hp,hq,(guard_iff p q).2 (Or.inr hne)⟩,
    row_separated i hp.1 hp.2 hq.1 hq.2 hne]

/-- The five symbols satisfy the normalized homogeneous row relation at every frequency. -/
theorem symbol_residual (K : M24) (n : Fin 3 → ℤ) (y : ℝ) :
    mult 4 K n y - Ac * mult 0 K n y +
      (Jc 0 * mult 1 K n y + Jc 1 * mult 2 K n y + Jc 2 * mult 3 K n y) = 0 := by
  simp [mult, Hn, Fin.sum_univ_succ, add_mul, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_smul, Complex.ofReal_mul]
  match_scalars <;> ring_nf <;> apply neg_add_cancel

end Input3PhysicalKernel
