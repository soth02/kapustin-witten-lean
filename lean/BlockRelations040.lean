/-
Packet 040, parent first order: the finite block identities needed to turn the accepted
structural identity `KWClifford039.m2Structure` into the frozen annihilating cubic
`KWCubic038A.CubicTarget`.

Writing `P = lieProj0`, `Z = N₁N₂ ad(e₀)`, `V = N₀N₁ ad(v)`, `U = N₀N₂ ad(u)`,
`W = V - U + s Z` and `Θ = P + Z`, with `s = n₀² + n₁²`, the accepted structural identity is

    M² = (1+s) - (1-s) P + W.

This file proves, for the LITERAL accepted operators, exactly the relations consumed downstream:

* Lie-index (slot) identities   : `lie_e0_sq`, `proj_lie_e0`, `lie_e0_proj`, `proj_proj`,
                                  `proj_formAct`, `proj_lie_u_add`, `proj_lie_v_add`,
                                  `lie_v_proj_sub`, `lie_u_proj_add`, `lie_uv_sq`.
* Clifford word reductions      : `VV`, `UU`, `UV_VU`, `ZZ`, `VZ_ZV`, `UZ_ZU`, `VZ`, `UZ`.
* Block relations              : `Th_invol`, `Th_symm`, `proj_Wop_add`, `Wop_Wop`, `Wop_Th`.

Every relation was first verified as an exact identity over `Z[n₀,n₁]` on the literal 24x24
representation in `computation/cubic_chain_040.py` (all 576 entries, residual 0) BEFORE it was
stated here.  Nothing about the cubic, `hLow` or `SixthTarget` is claimed in this file.
-/
import MSquareStructure039
import SingularCubic038

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace KWBlock040

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B
open KWSingular035I KWSingular036P KWSingular036B KWSingular037 KWClifford039
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. Lie-index (slot) identities

All by the accepted `lieSum_sq` tactic pattern: expand the literal `bracket` on the three
Lie components and close by `ring`. -/

/-- `ad(e₀)² = P₀ - 1`. -/
theorem lie_e0_sq (x : ValueVec) :
    lieAct ![1, 0, 0] (lieAct ![1, 0, 0] x) = lieProj0 x - x := by
  ext s
  obtain ⟨p, q, k⟩ := s
  simp only [PiLp.sub_apply, lieAct_apply, lieProj0_apply, bracket]
  fin_cases k <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> ring

/-- `P₀ ∘ ad(e₀) = 0`. -/
theorem proj_lie_e0 (x : ValueVec) : lieProj0 (lieAct ![1, 0, 0] x) = 0 := by
  ext s
  obtain ⟨p, q, k⟩ := s
  simp only [PiLp.zero_apply, lieAct_apply, lieProj0_apply, bracket]
  fin_cases k <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons]

/-- `ad(e₀) ∘ P₀ = 0`. -/
theorem lie_e0_proj (x : ValueVec) : lieAct ![1, 0, 0] (lieProj0 x) = 0 := by
  ext s
  obtain ⟨p, q, k⟩ := s
  simp only [PiLp.zero_apply, lieAct_apply, lieProj0_apply, bracket]
  fin_cases k <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons]

/-- `P₀` is idempotent. -/
theorem proj_proj (x : ValueVec) : lieProj0 (lieProj0 x) = lieProj0 x := by
  ext s
  obtain ⟨p, q, k⟩ := s
  simp only [lieProj0_apply]
  split <;> simp

/-- `P₀` commutes with every form-slot action. -/
theorem proj_formAct (Mt : Fin 8 → Fin 8 → ℝ) (x : ValueVec) :
    lieProj0 (formAct Mt x) = formAct Mt (lieProj0 x) := by
  ext s
  obtain ⟨p, q, k⟩ := s
  simp only [lieProj0_apply, formAct_apply]
  split
  · rfl
  · simp

/-- `P₀ ad(u) + ad(u) P₀ = ad(u)`. -/
theorem proj_lie_u_add (n : E3) (x : ValueVec) :
    lieProj0 (lieAct (uSeed n) x) + lieAct (uSeed n) (lieProj0 x) = lieAct (uSeed n) x := by
  ext s
  obtain ⟨p, q, k⟩ := s
  simp only [PiLp.add_apply, lieAct_apply, lieProj0_apply, bracket, uSeed]
  fin_cases k <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> ring

/-- `P₀ ad(v) + ad(v) P₀ = ad(v)`. -/
theorem proj_lie_v_add (n : E3) (x : ValueVec) :
    lieProj0 (lieAct (vSeed n) x) + lieAct (vSeed n) (lieProj0 x) = lieAct (vSeed n) x := by
  ext s
  obtain ⟨p, q, k⟩ := s
  simp only [PiLp.add_apply, lieAct_apply, lieProj0_apply, bracket, vSeed]
  fin_cases k <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> ring

/-- **L1** : `ad(v) P₀ - ad(u) ad(e₀) = ad(v)`. -/
theorem lie_v_proj_sub (n : E3) (x : ValueVec) :
    lieAct (vSeed n) (lieProj0 x) - lieAct (uSeed n) (lieAct ![1, 0, 0] x)
      = lieAct (vSeed n) x := by
  ext s
  obtain ⟨p, q, k⟩ := s
  simp only [PiLp.sub_apply, lieAct_apply, lieProj0_apply, bracket, uSeed, vSeed]
  fin_cases k <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> ring

/-- **L2** : `ad(u) P₀ + ad(v) ad(e₀) = ad(u)`. -/
theorem lie_u_proj_add (n : E3) (x : ValueVec) :
    lieAct (uSeed n) (lieProj0 x) + lieAct (vSeed n) (lieAct ![1, 0, 0] x)
      = lieAct (uSeed n) x := by
  ext s
  obtain ⟨p, q, k⟩ := s
  simp only [PiLp.add_apply, lieAct_apply, lieProj0_apply, bracket, uSeed, vSeed]
  fin_cases k <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.cons_val, Matrix.cons_val_succ, Matrix.tail_cons] <;> ring

/-- `ad(u)² + ad(v)² = -s (1 + P₀)`, from the accepted `lieSum_sq` and `lie_e0_sq`. -/
theorem lie_uv_sq (n : E3) (x : ValueVec) :
    lieAct (uSeed n) (lieAct (uSeed n) x) + lieAct (vSeed n) (lieAct (vSeed n) x)
      = -((n 0 ^ 2 + n 1 ^ 2) • (x + lieProj0 x)) := by
  have h1 := lieSum_sq n x
  rw [lie_e0_sq x] at h1
  have h3 : lieAct (uSeed n) (lieAct (uSeed n) x) + lieAct (vSeed n) (lieAct (vSeed n) x)
      = ((1 - (n 0 ^ 2 + n 1 ^ 2)) • lieProj0 x - (1 + (n 0 ^ 2 + n 1 ^ 2)) • x)
        - (lieProj0 x - x) := by
    rw [← h1]; abel
  rw [h3]; module

/-! ## 2. Clifford word reductions -/

theorem N1N0 (z : ValueVec) :
    formAct (N 1) (formAct (N 0) z) = - formAct (N 0) (formAct (N 1) z) := by
  rw [formAct_N0_N1_anticomm, neg_neg]

theorem N2N0 (z : ValueVec) :
    formAct (N 2) (formAct (N 0) z) = - formAct (N 0) (formAct (N 2) z) := by
  rw [formAct_N0_N2_anticomm, neg_neg]

theorem N2N1 (z : ValueVec) :
    formAct (N 2) (formAct (N 1) z) = - formAct (N 1) (formAct (N 2) z) := by
  rw [formAct_N1_N2_anticomm, neg_neg]

/-! ## 3. The four blocks -/

/-- `V = N₀N₁ ad(v)`. -/
noncomputable def Vop (n : E3) (x : ValueVec) : ValueVec :=
  formAct (N 0) (formAct (N 1) (lieAct (vSeed n) x))

/-- `U = N₀N₂ ad(u)`. -/
noncomputable def Uop (n : E3) (x : ValueVec) : ValueVec :=
  formAct (N 0) (formAct (N 2) (lieAct (uSeed n) x))

/-- `Z = N₁N₂ ad(e₀)`.  `Z` does not depend on `n`. -/
noncomputable def Zop (x : ValueVec) : ValueVec :=
  formAct (N 1) (formAct (N 2) (lieAct ![1, 0, 0] x))

/-- `W = V - U + s Z`, the off-diagonal part of `M²`. -/
noncomputable def Wop (n : E3) (x : ValueVec) : ValueVec :=
  Vop n x - Uop n x + (n 0 ^ 2 + n 1 ^ 2) • Zop x

/-- `Θ = P₀ + Z`.  `Θ` does not depend on `n`. -/
noncomputable def Th (x : ValueVec) : ValueVec := lieProj0 x + Zop x

/-- The accepted structural identity, repackaged with `Wop`. -/
theorem M2_eq (n : E3) (x : ValueVec) :
    M n (M n x)
      = (1 + (n 0 ^ 2 + n 1 ^ 2)) • x - (1 - (n 0 ^ 2 + n 1 ^ 2)) • lieProj0 x + Wop n x := by
  rw [m2Structure n x]
  simp only [Wop, Vop, Uop, Zop]
  abel

/-! ## 4. Products of the blocks -/

/-- `-a + b = -c` from `a - b = c`. -/
theorem negadd {a b c : ValueVec} (h : a - b = c) : -a + b = -c := by
  rw [← h]; abel

/-- `a + -b = c` from `a - b = c`. -/
theorem addneg {a b c : ValueVec} (h : a - b = c) : a + -b = c := by
  rw [← sub_eq_add_neg]; exact h

theorem lieAct_sub_right (φ : Fin 3 → ℝ) (x y : ValueVec) :
    lieAct φ (x - y) = lieAct φ x - lieAct φ y := by
  rw [show x - y = x + (-1 : ℝ) • y from by module,
    KWPotentialSymmetry.lieAct_add_right, KWPotentialSymmetry.lieAct_smul_right]
  module

theorem Vop_add (n : E3) (a b : ValueVec) : Vop n (a + b) = Vop n a + Vop n b := by
  simp only [Vop, KWPotentialSymmetry.lieAct_add_right, KWPotentialSymmetry.formAct_add]
theorem Vop_sub (n : E3) (a b : ValueVec) : Vop n (a - b) = Vop n a - Vop n b := by
  simp only [Vop, lieAct_sub_right, formAct_sub']
theorem Vop_smul (n : E3) (c : ℝ) (a : ValueVec) : Vop n (c • a) = c • Vop n a := by
  simp only [Vop, KWPotentialSymmetry.lieAct_smul_right, KWPotentialSymmetry.formAct_smul]
theorem Uop_add (n : E3) (a b : ValueVec) : Uop n (a + b) = Uop n a + Uop n b := by
  simp only [Uop, KWPotentialSymmetry.lieAct_add_right, KWPotentialSymmetry.formAct_add]
theorem Uop_sub (n : E3) (a b : ValueVec) : Uop n (a - b) = Uop n a - Uop n b := by
  simp only [Uop, lieAct_sub_right, formAct_sub']
theorem Uop_smul (n : E3) (c : ℝ) (a : ValueVec) : Uop n (c • a) = c • Uop n a := by
  simp only [Uop, KWPotentialSymmetry.lieAct_smul_right, KWPotentialSymmetry.formAct_smul]
theorem Zop_add (a b : ValueVec) : Zop (a + b) = Zop a + Zop b := by
  simp only [Zop, KWPotentialSymmetry.lieAct_add_right, KWPotentialSymmetry.formAct_add]
theorem Zop_sub (a b : ValueVec) : Zop (a - b) = Zop a - Zop b := by
  simp only [Zop, lieAct_sub_right, formAct_sub']
theorem Zop_smul (c : ℝ) (a : ValueVec) : Zop (c • a) = c • Zop a := by
  simp only [Zop, KWPotentialSymmetry.lieAct_smul_right, KWPotentialSymmetry.formAct_smul]

theorem VV (n : E3) (x : ValueVec) :
    Vop n (Vop n x) = -(lieAct (vSeed n) (lieAct (vSeed n) x)) := by
  simp only [Vop, ← formAct_lieAct, N1N0, formAct_N1_sq, formAct_neg, neg_neg, formAct_N0_sq]

theorem UU (n : E3) (x : ValueVec) :
    Uop n (Uop n x) = -(lieAct (uSeed n) (lieAct (uSeed n) x)) := by
  simp only [Uop, ← formAct_lieAct, N2N0, formAct_N2_sq, formAct_neg, neg_neg, formAct_N0_sq]

theorem ZZ (x : ValueVec) : Zop (Zop x) = x - lieProj0 x := by
  simp only [Zop, ← formAct_lieAct, N2N1, formAct_N2_sq, formAct_neg, neg_neg, formAct_N1_sq]
  rw [lie_e0_sq]
  abel

theorem UV (n : E3) (x : ValueVec) :
    Uop n (Vop n x)
      = - formAct (N 1) (formAct (N 2) (lieAct (uSeed n) (lieAct (vSeed n) x))) := by
  simp only [Uop, Vop, ← formAct_lieAct, N2N0, formAct_neg, neg_neg, formAct_N0_sq, N2N1]

theorem VU (n : E3) (x : ValueVec) :
    Vop n (Uop n x)
      = formAct (N 1) (formAct (N 2) (lieAct (vSeed n) (lieAct (uSeed n) x))) := by
  simp only [Vop, Uop, ← formAct_lieAct, N1N0, formAct_neg, neg_neg, formAct_N0_sq]

theorem UV_VU (n : E3) (x : ValueVec) :
    Uop n (Vop n x) + Vop n (Uop n x) = -((n 0 ^ 2 + n 1 ^ 2) • Zop x) := by
  have hj := lieAct_jacobi (uSeed n) (vSeed n) x
  rw [bracket_u_v n, KWPotentialSymmetry.lieAct_smul_left] at hj
  rw [UV, VU]
  simp only [Zop]
  exact negadd (by
    rw [← formAct_sub', ← formAct_sub', hj, KWPotentialSymmetry.formAct_smul,
      KWPotentialSymmetry.formAct_smul])

theorem VZ (n : E3) (x : ValueVec) :
    Vop n (Zop x) = - formAct (N 0) (formAct (N 2) (lieAct (vSeed n) (lieAct ![1, 0, 0] x))) := by
  simp only [Vop, Zop, ← formAct_lieAct, formAct_N1_sq, formAct_neg, neg_neg]

theorem UZ (n : E3) (x : ValueVec) :
    Uop n (Zop x) = formAct (N 0) (formAct (N 1) (lieAct (uSeed n) (lieAct ![1, 0, 0] x))) := by
  simp only [Uop, Zop, ← formAct_lieAct, N2N1, formAct_N2_sq, formAct_neg, neg_neg]

theorem ZV (n : E3) (x : ValueVec) :
    Zop (Vop n x) = formAct (N 0) (formAct (N 2) (lieAct ![1, 0, 0] (lieAct (vSeed n) x))) := by
  simp only [Zop, Vop, ← formAct_lieAct, N1N0, N2N0, N2N1, formAct_N1_sq, formAct_neg, neg_neg]

theorem ZU (n : E3) (x : ValueVec) :
    Zop (Uop n x) = - formAct (N 0) (formAct (N 1) (lieAct ![1, 0, 0] (lieAct (uSeed n) x))) := by
  simp only [Zop, Uop, ← formAct_lieAct, N1N0, N2N0, N2N1, formAct_N2_sq, formAct_neg, neg_neg]

theorem VZ_ZV (n : E3) (x : ValueVec) : Vop n (Zop x) + Zop (Vop n x) = -(Uop n x) := by
  have hj := lieAct_jacobi ![1, 0, 0] (vSeed n) x
  rw [bracket_e_v n, KWPotentialSymmetry.lieAct_smul_left] at hj
  have hlie : lieAct (vSeed n) (lieAct ![1, 0, 0] x) - lieAct ![1, 0, 0] (lieAct (vSeed n) x)
      = lieAct (uSeed n) x := by
    rw [show lieAct (vSeed n) (lieAct ![1, 0, 0] x) - lieAct ![1, 0, 0] (lieAct (vSeed n) x)
        = -(lieAct ![1, 0, 0] (lieAct (vSeed n) x) - lieAct (vSeed n) (lieAct ![1, 0, 0] x)) from by
      abel, hj]
    module
  rw [VZ, ZV]
  simp only [Uop]
  exact negadd (by rw [← formAct_sub', ← formAct_sub', hlie])

theorem UZ_ZU (n : E3) (x : ValueVec) : Uop n (Zop x) + Zop (Uop n x) = -(Vop n x) := by
  have hj := lieAct_jacobi ![1, 0, 0] (uSeed n) x
  rw [bracket_e_u n] at hj
  have hlie : lieAct (uSeed n) (lieAct ![1, 0, 0] x) - lieAct ![1, 0, 0] (lieAct (uSeed n) x)
      = -(lieAct (vSeed n) x) := by
    rw [show lieAct (uSeed n) (lieAct ![1, 0, 0] x) - lieAct ![1, 0, 0] (lieAct (uSeed n) x)
        = -(lieAct ![1, 0, 0] (lieAct (uSeed n) x) - lieAct (uSeed n) (lieAct ![1, 0, 0] x)) from by
      abel, hj]
  rw [UZ, ZU]
  simp only [Vop]
  exact addneg (by
    rw [← formAct_sub', ← formAct_sub', hlie, formAct_neg, formAct_neg])

/-! ## 5. The block relations consumed by the cubic -/

theorem proj_Zop (x : ValueVec) : lieProj0 (Zop x) = 0 := by
  simp only [Zop, proj_formAct, proj_lie_e0]
  simp [KWPotentialSymmetry.formAct_zero]

theorem Zop_proj (x : ValueVec) : Zop (lieProj0 x) = 0 := by
  simp only [Zop, lie_e0_proj]
  simp [KWPotentialSymmetry.formAct_zero]

/-- **Θ is an involution.** -/
theorem Th_invol (x : ValueVec) : Th (Th x) = x := by
  simp only [Th, KWPotentialSymmetry.formAct_add]
  rw [show lieProj0 (lieProj0 x + Zop x) = lieProj0 (lieProj0 x) + lieProj0 (Zop x) from by
    ext s; obtain ⟨p, q, k⟩ := s; simp only [lieProj0_apply, PiLp.add_apply]; split <;> simp]
  rw [show Zop (lieProj0 x + Zop x) = Zop (lieProj0 x) + Zop (Zop x) from by
    simp only [Zop, KWPotentialSymmetry.lieAct_add_right, KWPotentialSymmetry.formAct_add]]
  rw [proj_proj, proj_Zop, Zop_proj, ZZ]
  abel

/-- `P₀ W + W P₀ = W - s Z`. -/
theorem proj_Wop_add (n : E3) (x : ValueVec) :
    lieProj0 (Wop n x) + Wop n (lieProj0 x) = Wop n x - (n 0 ^ 2 + n 1 ^ 2) • Zop x := by
  have hV : lieProj0 (Vop n x) + Vop n (lieProj0 x) = Vop n x := by
    simp only [Vop, proj_formAct]
    rw [← KWPotentialSymmetry.formAct_add, ← KWPotentialSymmetry.formAct_add, proj_lie_v_add]
  have hU : lieProj0 (Uop n x) + Uop n (lieProj0 x) = Uop n x := by
    simp only [Uop, proj_formAct]
    rw [← KWPotentialSymmetry.formAct_add, ← KWPotentialSymmetry.formAct_add, proj_lie_u_add]
  have hW : lieProj0 (Wop n x)
      = lieProj0 (Vop n x) - lieProj0 (Uop n x) + (n 0 ^ 2 + n 1 ^ 2) • lieProj0 (Zop x) := by
    simp only [Wop]
    ext s; obtain ⟨p, q, k⟩ := s
    simp only [lieProj0_apply, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    split <;> simp
  rw [hW, proj_Zop, Wop, Wop]
  rw [show Vop n (lieProj0 x) - Uop n (lieProj0 x) + (n 0 ^ 2 + n 1 ^ 2) • Zop (lieProj0 x)
      = Vop n (lieProj0 x) - Uop n (lieProj0 x) from by rw [Zop_proj]; simp]
  rw [show lieProj0 (Vop n x) - lieProj0 (Uop n x) + (n 0 ^ 2 + n 1 ^ 2) • (0 : ValueVec)
        + (Vop n (lieProj0 x) - Uop n (lieProj0 x))
      = (lieProj0 (Vop n x) + Vop n (lieProj0 x)) - (lieProj0 (Uop n x) + Uop n (lieProj0 x))
        from by simp; abel]
  rw [hV, hU]
  abel

/-- `W Θ = W + s (1 - Θ)`. -/
theorem Wop_Th (n : E3) (x : ValueVec) :
    Wop n (Th x) = Wop n x + (n 0 ^ 2 + n 1 ^ 2) • x - (n 0 ^ 2 + n 1 ^ 2) • Th x := by
  have hlin : Wop n (Th x) = Wop n (lieProj0 x) + Wop n (Zop x) := by
    simp only [Wop, Vop, Uop, Zop, Th, KWPotentialSymmetry.lieAct_add_right,
      KWPotentialSymmetry.formAct_add, smul_add]
    abel
  have hj1 : Vop n (lieProj0 x) - Uop n (Zop x) = Vop n x := by
    rw [UZ, Vop, Vop, ← formAct_sub', ← formAct_sub', lie_v_proj_sub]
  have hj2 : Vop n (Zop x) - Uop n (lieProj0 x) = -(Uop n x) := by
    rw [VZ, Uop, Uop]
    rw [show -formAct (N 0) (formAct (N 2) (lieAct (vSeed n) (lieAct ![1, 0, 0] x)))
          - formAct (N 0) (formAct (N 2) (lieAct (uSeed n) (lieProj0 x)))
        = -(formAct (N 0) (formAct (N 2)
            (lieAct (uSeed n) (lieProj0 x) + lieAct (vSeed n) (lieAct ![1, 0, 0] x)))) from by
      rw [KWPotentialSymmetry.formAct_add, KWPotentialSymmetry.formAct_add]; abel]
    rw [lie_u_proj_add]
  rw [hlin, Wop, Wop, Wop, Zop_proj, ZZ, Th]
  rw [show Vop n (lieProj0 x) - Uop n (lieProj0 x) + (n 0 ^ 2 + n 1 ^ 2) • (0 : ValueVec)
        + (Vop n (Zop x) - Uop n (Zop x) + (n 0 ^ 2 + n 1 ^ 2) • (x - lieProj0 x))
      = (Vop n (lieProj0 x) - Uop n (Zop x)) + (Vop n (Zop x) - Uop n (lieProj0 x))
        + (n 0 ^ 2 + n 1 ^ 2) • (x - lieProj0 x) from by simp; abel]
  rw [hj1, hj2]
  module

/-- `W² = s W + s(1+s) + s(1-s) Θ`. -/
theorem Wop_Wop (n : E3) (x : ValueVec) :
    Wop n (Wop n x)
      = (n 0 ^ 2 + n 1 ^ 2) • Wop n x
        + ((n 0 ^ 2 + n 1 ^ 2) * (1 + (n 0 ^ 2 + n 1 ^ 2))) • x
        + ((n 0 ^ 2 + n 1 ^ 2) * (1 - (n 0 ^ 2 + n 1 ^ 2))) • Th x := by
  have hw : Wop n x = Vop n x - Uop n x + (n 0 ^ 2 + n 1 ^ 2) • Zop x := rfl
  have hV : Vop n (Wop n x)
      = Vop n (Vop n x) - Vop n (Uop n x) + (n 0 ^ 2 + n 1 ^ 2) • Vop n (Zop x) := by
    rw [hw, Vop_add, Vop_sub, Vop_smul]
  have hU : Uop n (Wop n x)
      = Uop n (Vop n x) - Uop n (Uop n x) + (n 0 ^ 2 + n 1 ^ 2) • Uop n (Zop x) := by
    rw [hw, Uop_add, Uop_sub, Uop_smul]
  have hZ : Zop (Wop n x)
      = Zop (Vop n x) - Zop (Uop n x) + (n 0 ^ 2 + n 1 ^ 2) • Zop (Zop x) := by
    rw [hw, Zop_add, Zop_sub, Zop_smul]
  have hlin : Wop n (Wop n x)
      = Vop n (Wop n x) - Uop n (Wop n x) + (n 0 ^ 2 + n 1 ^ 2) • Zop (Wop n x) := rfl
  have r1 := eq_sub_of_add_eq (UV_VU n x)
  have r2 := eq_sub_of_add_eq (VZ_ZV n x)
  have r3 := eq_sub_of_add_eq (UZ_ZU n x)
  have r4 := eq_sub_of_add_eq (lie_uv_sq n x)
  rw [hlin, hV, hU, hZ, VV, UU, ZZ, r1, r2, r3, r4]
  simp only [Th, Wop]
  module

/-! ## 6. Symmetry of Θ (consumed by the norm lane) -/

theorem inner_lieProj0 (x y : ValueVec) : ⟪lieProj0 x, y⟫_ℝ = ⟪x, lieProj0 y⟫_ℝ := by
  have hin : ∀ a b : ValueVec, ⟪a, b⟫_ℝ = ∑ s : Slot, a s * b s := fun a b => by
    simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  rw [hin, hin]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [lieProj0_apply]
  split <;> simp

theorem inner_Zop (x y : ValueVec) : ⟪Zop x, y⟫_ℝ = ⟪x, Zop y⟫_ℝ := by
  simp only [Zop]
  rw [inner_formAct_N, inner_formAct_N, inner_lieAct, neg_neg, ← formAct_lieAct,
    ← formAct_lieAct, N2N1, inner_neg_right, neg_neg]

/-- **Θ is self-adjoint.** -/
theorem Th_symm (x y : ValueVec) : ⟪Th x, y⟫_ℝ = ⟪x, Th y⟫_ℝ := by
  simp only [Th, inner_add_left, inner_add_right, inner_lieProj0, inner_Zop]

end KWBlock040

#print axioms KWBlock040.Th_invol
#print axioms KWBlock040.Th_symm
#print axioms KWBlock040.Wop_Wop
#print axioms KWBlock040.Wop_Th
