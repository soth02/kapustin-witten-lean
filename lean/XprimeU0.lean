import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Basic

/-!
# Xprime U0 (job xprime-u0-279-cf782f): literal flattening and the physical projector

Datum CONTRACT665 D0-D2. `St` is stated at the literal type
`(Fin 4 → Fin 3 → ℝ) × (Fin 4 → Fin 3 → ℝ)` (body of `KWFmu370.St`; not imported).
Input flattening order `(a0,a1,a2,a3,b0,b1,b2,b3)`, three components per row:
`flat (a,b) (3*i+c) = a i c`, `flat (a,b) (12+3*i+c) = b i c`.
`M i`, `B1` are the exact coefficient matrices of the literal operator rows of
`KWOperatorConjugation.linearQ/linearG/gaugeS` at `A = 0`, `P = (e0,e1,e2,0)`
(transcribed from the pinned 07-algebra.json; row match is a written/script check).
-/

set_option autoImplicit false

namespace KWXprimeU0

/-- The literal fibre type (body of `KWFmu370.St`). -/
abbrev St : Type := (Fin 4 → Fin 3 → ℝ) × (Fin 4 → Fin 3 → ℝ)

/-- Flattening `St → (Fin 24 → ℝ)`, a-rows first. -/
noncomputable def flatFun (x : St) : Fin 24 → ℝ := fun k =>
  if h : k.val < 12 then x.1 ⟨k.val / 3, by omega⟩ ⟨k.val % 3, by omega⟩
  else x.2 ⟨(k.val - 12) / 3, by omega⟩ ⟨(k.val - 12) % 3, by omega⟩

/-- Inverse of the flattening; reads the same slots. -/
noncomputable def unflatFun (v : Fin 24 → ℝ) : St :=
  (fun i c => v ⟨3 * i.val + c.val, by omega⟩,
   fun i c => v ⟨12 + 3 * i.val + c.val, by omega⟩)

/-- The explicit linear flattening equivalence. -/
noncomputable def flat : St ≃ₗ[ℝ] (Fin 24 → ℝ) where
  toFun := flatFun
  invFun := unflatFun
  map_add' x y := by
    funext k; simp only [flatFun, Pi.add_apply, Prod.fst_add, Prod.snd_add]; split_ifs <;> rfl
  map_smul' r x := by
    funext k; simp only [flatFun, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply]
    split_ifs <;> rfl
  left_inv x := by
    obtain ⟨a, b⟩ := x
    simp only [flatFun, unflatFun]
    refine Prod.ext ?_ ?_ <;> funext i c <;> simp only
    · rw [dif_pos (by omega)]; congr 1 <;> ext <;> simp <;> omega
    · rw [dif_neg (by omega)]; congr 1 <;> ext <;> simp <;> omega
  right_inv v := by
    funext k
    simp only [flatFun, unflatFun]
    split_ifs with h
    · congr 1; ext; simp; omega
    · congr 1; ext; simp; omega

theorem flat_a (a b : Fin 4 → Fin 3 → ℝ) (i : Fin 4) (c : Fin 3) :
    flat (a, b) ⟨3 * i.val + c.val, by omega⟩ = a i c := by
  show flatFun (a, b) _ = _
  simp only [flatFun]
  rw [dif_pos (by omega)]; congr 1 <;> ext <;> simp <;> omega

theorem flat_b (a b : Fin 4 → Fin 3 → ℝ) (i : Fin 4) (c : Fin 3) :
    flat (a, b) ⟨12 + 3 * i.val + c.val, by omega⟩ = b i c := by
  show flatFun (a, b) _ = _
  simp only [flatFun]
  rw [dif_neg (by omega)]; congr 1 <;> ext <;> simp <;> omega

theorem flat_symm_apply (v : Fin 24 → ℝ) :
    flat.symm v = (fun i c => v ⟨3 * i.val + c.val, by omega⟩,
      fun i c => v ⟨12 + 3 * i.val + c.val, by omega⟩) := rfl

/-- (a) The flattening preserves the product/Pi maximum norm. -/
theorem norm_flat (x : St) : ‖flat x‖ = ‖x‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2 fun k => ?_
    show ‖flatFun x k‖ ≤ ‖x‖
    simp only [flatFun]
    split_ifs
    · exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (norm_fst_le x))
    · exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm _ _).trans (norm_snd_le x))
  · obtain ⟨a, b⟩ := x
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => ?_
      show ‖a i c‖ ≤ _
      rw [← flat_a a b i c]; exact norm_le_pi_norm _ _
    · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => ?_
      show ‖b i c‖ ≤ _
      rw [← flat_b a b i c]; exact norm_le_pi_norm _ _

/-- exact literal (07-algebra.json) -/
noncomputable def M0 : Matrix (Fin 24) (Fin 24) ℚ :=
  !![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- exact literal (07-algebra.json) -/
noncomputable def M1 : Matrix (Fin 24) (Fin 24) ℚ :=
  !![-1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- exact literal (07-algebra.json) -/
noncomputable def M2 : Matrix (Fin 24) (Fin 24) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- exact literal (07-algebra.json) -/
noncomputable def M3 : Matrix (Fin 24) (Fin 24) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- exact literal (07-algebra.json) -/
noncomputable def B1 : Matrix (Fin 24) (Fin 24) ℚ :=
  !![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0]

/-- exact literal (07-algebra.json) -/
noncomputable def Alit : Matrix (Fin 24) (Fin 24) ℚ :=
  !![0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- exact literal (07-algebra.json) -/
noncomputable def A2lit : Matrix (Fin 24) (Fin 24) ℚ :=
  !![2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1;
    0, 0, 2, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0;
    0, -1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1;
    1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0;
    0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0;
    0, 0, 0, 0, 0, -1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0;
    1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, -1, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, -1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0, 1, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 2, 0, -1, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 2, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 2, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 2, 0, 0, 0;
    0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0;
    0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0;
    0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]


/-- (b) The four derivative coefficient matrices `M i` (operator `Σ_i M_i ∂_i + y⁻¹ B1`). -/
noncomputable def M : Fin 4 → Matrix (Fin 24) (Fin 24) ℚ := ![M0, M1, M2, M3]

/-- (b) `Acoord = -M₃ᵀ B1`, a 24×24 rational matrix (not the background connection). -/
noncomputable def Acoord : Matrix (Fin 24) (Fin 24) ℚ := -(M 3).transpose * B1

/-- (b) `Scoord = (7 Acoord - Acoord³)/6`. -/
noncomputable def Scoord : Matrix (Fin 24) (Fin 24) ℚ := (1/6 : ℚ) • (7 * Acoord - Acoord ^ 3)

/-- (b) `PiCoord = (1 + Scoord)/2`. -/
noncomputable def PiCoord : Matrix (Fin 24) (Fin 24) ℚ := (1/2 : ℚ) • (1 + Scoord)

set_option maxRecDepth 100000 in
theorem Acoord_eq : Acoord = Alit := by decide +kernel

set_option maxRecDepth 100000 in
theorem Alit_sq : Alit * Alit = A2lit := by decide +kernel

set_option maxRecDepth 100000 in
theorem A2lit_quartic : A2lit * A2lit - 5 * A2lit + 4 = 0 := by decide +kernel

/-- `(A² - 1)(A² - 4) = 0` for the physical `Acoord`. -/
theorem Acoord_quartic : Acoord ^ 4 - 5 * Acoord ^ 2 + 4 = 0 := by
  have h2 : Acoord ^ 2 = A2lit := by rw [sq, Acoord_eq, Alit_sq]
  have h4 : Acoord ^ 4 = A2lit * A2lit := by
    rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, h2]
  rw [h4, h2, A2lit_quartic]

/-- Generic algebra: a quartic `(A²-1)(A²-4)=0` makes `(1 + (7A - A³)/6)/2` idempotent. -/
theorem idem_of_quartic {K R : Type*} [Field K] [CharZero K] [Ring R] [Algebra K R] (A : R)
    (hA : A ^ 4 - 5 * A ^ 2 + 4 = 0) :
    ((1/2 : K) • (1 + (1/6 : K) • (7 * A - A ^ 3))) *
      ((1/2 : K) • (1 + (1/6 : K) • (7 * A - A ^ 3))) =
      (1/2 : K) • (1 + (1/6 : K) • (7 * A - A ^ 3)) := by
  set T := 7 * A - A ^ 3 with hT
  have hTT : T * T = 36 := by
    have e : T * T = 36 + (A ^ 2 - 9) * (A ^ 4 - 5 * A ^ 2 + 4) := by
      rw [hT]; noncomm_ring <;> simp only [zsmul_eq_mul, Int.cast_neg, Int.cast_ofNat] <;> norm_num
    rw [e, hA, mul_zero, add_zero]
  have hSS : ((1/6 : K) • T) * ((1/6 : K) • T) = 1 := by
    rw [smul_mul_smul_comm, hTT, Algebra.smul_def, ← map_ofNat (algebraMap K R) 36, ← map_mul]
    norm_num
  set S := (1/6 : K) • T
  rw [smul_mul_smul_comm]
  have e2 : (1 + S) * (1 + S) = (2 : K) • (1 + S) := by
    rw [two_smul]
    calc (1 + S) * (1 + S) = 1 + S + S + S * S := by noncomm_ring
      _ = (1 + S) + (1 + S) := by rw [hSS]; abel
  rw [e2, smul_smul]
  norm_num

/-- `PiCoord` is idempotent (exact rational identity). -/
theorem PiCoord_idem : PiCoord * PiCoord = PiCoord :=
  idem_of_quartic (K := ℚ) Acoord Acoord_quartic

/-- Real image of `Acoord`. -/
noncomputable def AR : Matrix (Fin 24) (Fin 24) ℝ := Acoord.map (Rat.cast : ℚ → ℝ)

/-- `Acoord` as a real linear map on `Fin 24 → ℝ`. -/
noncomputable def AcoordL : (Fin 24 → ℝ) →ₗ[ℝ] (Fin 24 → ℝ) := Matrix.toLin' AR

/-- (c) The physical projector on the literal fibre: the real image of `PiCoord`
transported through `flat`. -/
noncomputable def PiPlus : St →ₗ[ℝ] St :=
  flat.symm.toLinearMap ∘ₗ Matrix.toLin' (PiCoord.map (Rat.cast : ℚ → ℝ)) ∘ₗ flat.toLinearMap

theorem PiCoord_map :
    PiCoord.map (Rat.cast : ℚ → ℝ) = (1/2 : ℝ) • (1 + (1/6 : ℝ) • (7 * AR - AR ^ 3)) := by
  have h : ∀ X : Matrix (Fin 24) (Fin 24) ℚ,
      X.map (Rat.cast : ℚ → ℝ) = (Rat.castHom ℝ).mapMatrix X := fun _ => rfl
  rw [PiCoord, Matrix.map_smul' _ _ _ (fun a b => Rat.cast_mul a b), h, map_add, map_one, ← h,
    Scoord, Matrix.map_smul' _ _ _ (fun a b => Rat.cast_mul a b), h, map_sub, map_mul, map_pow,
    map_ofNat, ← h]
  push_cast
  rfl

/-- (c) Literal correspondence. -/
theorem PiPlus_flat (v : Fin 24 → ℝ) :
    flat (PiPlus (flat.symm v)) = (1/2 : ℝ) • (v + (1/6 : ℝ) • ((7 : ℝ) • AcoordL v -
      AcoordL (AcoordL (AcoordL v)))) := by
  have e : flat (PiPlus (flat.symm v)) = Matrix.toLinAlgEquiv' (PiCoord.map (Rat.cast : ℚ → ℝ)) v := by
    simp [PiPlus, Matrix.toLinAlgEquiv'_apply, Matrix.toLin'_apply]
  rw [e, PiCoord_map, map_smul, map_add, map_one, map_smul, map_sub, map_mul, map_pow, map_ofNat]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, LinearMap.sub_apply,
    Module.End.mul_apply, Module.End.ofNat_apply, pow_succ, pow_zero, one_mul]
  rw [← Nat.cast_smul_eq_nsmul ℝ]
  rfl

/-- (d) Idempotence of the physical projector. -/
theorem PiPlus_idem : PiPlus.comp PiPlus = PiPlus := by
  have hP := congrArg (Matrix.map · (Rat.cast : ℚ → ℝ)) PiCoord_idem
  simp only at hP
  rw [show (PiCoord * PiCoord).map (Rat.cast : ℚ → ℝ) =
      PiCoord.map (Rat.cast : ℚ → ℝ) * PiCoord.map (Rat.cast : ℚ → ℝ) from
      (Matrix.map_mul (f := Rat.castHom ℝ))] at hP
  apply LinearMap.ext; intro x
  simp only [PiPlus, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
    Matrix.toLin'_apply, Matrix.mulVec_mulVec, hP]

/-! ## (e) exact values at the flattened input basis vector `e0` -/

/-- `e0` in the literal fibre: `a 0 0 = 1`, all other slots zero. -/
noncomputable def e0St : St := (fun i c => if i.val = 0 ∧ c.val = 0 then 1 else 0, 0)

/-- §5 `vplus = (((1/3)e0, (1/3)e1, (1/3)e2, 0), 0)`: the three diagonal a-slots. -/
noncomputable def vplusSt : St := (fun i c => if i.val = c.val then 1/3 else 0, 0)

/-- §5 `vminus = (((2/3)e0, -(1/3)e1, -(1/3)e2, 0), 0)`. -/
noncomputable def vminusSt : St :=
  (fun i c => if i.val = 0 ∧ c.val = 0 then 2/3 else if i.val = c.val then -1/3 else 0, 0)

/-- Column 0 of `PiCoord` (flattened `vplus`). -/
noncomputable def vplusQ : Fin 24 → ℚ := fun k => if k.val = 0 ∨ k.val = 4 ∨ k.val = 8 then 1/3 else 0

theorem flat_symm_e0 : flat.symm (Pi.single 0 1) = e0St := by
  rw [flat_symm_apply, e0St]
  refine Prod.ext ?_ ?_ <;> funext i c <;> fin_cases i <;> fin_cases c <;> simp

theorem Acoord_cube : Acoord ^ 3 = A2lit * Alit := by
  rw [pow_succ, sq, Acoord_eq, Alit_sq]

theorem PiCoord_eq_lit :
    PiCoord = (1/2 : ℚ) • (1 + (1/6 : ℚ) • (7 * Alit - A2lit * Alit)) := by
  rw [PiCoord, Scoord, Acoord_cube, Acoord_eq]

set_option maxRecDepth 100000 in
theorem PiCoord_col0 : ∀ i : Fin 24, PiCoord i 0 = vplusQ i := by
  rw [PiCoord_eq_lit]; decide +kernel

/-- (e) `PiPlus e0 = vplus`. -/
theorem PiPlus_e0 : PiPlus e0St = vplusSt := by
  have hcol : Matrix.mulVec (PiCoord.map (Rat.cast : ℚ → ℝ)) (Pi.single 0 1) = fun i => ((vplusQ i : ℚ) : ℝ) := by
    funext i; rw [Matrix.mulVec_single_one]; simp [Matrix.transpose_apply, PiCoord_col0]
  rw [← flat_symm_e0]
  show flat.symm (Matrix.toLin' (PiCoord.map (Rat.cast : ℚ → ℝ)) (flat (flat.symm (Pi.single 0 1)))) = _
  rw [LinearEquiv.apply_symm_apply, Matrix.toLin'_apply, hcol, flat_symm_apply, vplusSt]
  refine Prod.ext ?_ ?_ <;> funext i c <;> fin_cases i <;> fin_cases c <;>
    simp (config := {decide := true}) [vplusQ] <;> norm_num

/-- (e) `(id - PiPlus) e0 = vminus`. -/
theorem PiPlus_compl_e0 : ((LinearMap.id : St →ₗ[ℝ] St) - PiPlus) e0St = vminusSt := by
  rw [LinearMap.sub_apply, LinearMap.id_apply, PiPlus_e0, e0St, vplusSt, vminusSt]
  refine Prod.ext ?_ ?_ <;> funext i c <;> fin_cases i <;> fin_cases c <;>
    simp (config := {decide := true}) <;> norm_num

/-- The §5 splitting: `PiPlus vminus = 0`, `PiPlus vplus = vplus` (from (d),(e)). -/
theorem PiPlus_vminus : PiPlus vminusSt = 0 := by
  rw [← PiPlus_compl_e0, LinearMap.sub_apply, LinearMap.id_apply, map_sub,
    ← LinearMap.comp_apply PiPlus PiPlus, PiPlus_idem, sub_self]

theorem PiPlus_vplus : PiPlus vplusSt = vplusSt := by
  rw [← PiPlus_e0, ← LinearMap.comp_apply PiPlus PiPlus, PiPlus_idem]

/-! ## Controls -/

/-- Non-vacuity: `PiPlus` is neither zero nor the identity; `e0` is not fixed and
its image is not the selected slot `a 0 0` alone (slot `a 1 1` is `1/3`). -/
theorem vplus_a11 : vplusSt.1 1 1 = 1/3 ∧ e0St.1 1 1 = 0 := by
  simp [vplusSt, e0St]

theorem PiPlus_ne_id : PiPlus ≠ LinearMap.id := by
  intro h
  have := congrArg (fun x : St => x.1 1 1) (PiPlus_e0.symm.trans (by rw [h]; rfl : PiPlus e0St = e0St))
  simp [vplusSt, e0St] at this

theorem PiPlus_ne_zero : PiPlus ≠ 0 := by
  intro h
  have := congrArg (fun x : St => x.1 0 0) PiPlus_e0
  simp [h, vplusSt] at this

/-- The 7→6 coefficient mutant. -/
noncomputable def PiMut : Matrix (Fin 24) (Fin 24) ℚ :=
  (1/2 : ℚ) • (1 + (1/6 : ℚ) • (6 * Acoord - Acoord ^ 3))

set_option maxRecDepth 100000 in
theorem PiMut_entry : (PiMut * PiMut) 0 0 = 17/72 ∧ PiMut 0 0 = 1/3 := by
  rw [PiMut, Acoord_cube, Acoord_eq]; decide +kernel

/-- Compiled negation at entry (0,0): the mutant is not idempotent. -/
theorem PiMut_not_idem : PiMut * PiMut ≠ PiMut := by
  intro h
  have := congrFun (congrFun h 0) 0
  rw [PiMut_entry.1, PiMut_entry.2] at this
  norm_num at this

set_option maxRecDepth 100000 in
/-- Same harness at the authentic coefficient: entry (0,0) agrees. -/
theorem PiCoord_entry : (PiCoord * PiCoord) 0 0 = 1/3 ∧ PiCoord 0 0 = 1/3 := by
  rw [PiCoord_eq_lit]; decide +kernel

end KWXprimeU0
