import ShellAngularPairing

/-! # Packet 019, parent: the pointwise bridge on positive height

`coreShell_matrix_generator_eq`: for `0 < q 2`, with `ρ = rad q`, `u = dirOf q hq`,

    LM (shellField v R) q = η₀ ρ • gammaFiber u (tangentialTerm (angularOutput v R u)).

Route: `fieldDeriv_shellField` is the accepted 008 literal derivative
`∂_j F_s = η₀'(ρ) u_j valueOutput_s + η₀(ρ)/ρ · derivSlot_(s,j)`; `formAct_Cmat` expands the linear
coefficient matrix as `Σ_k q_k • formAct (Mmat k j)`; with `q_k = ρ u_k` the `η₀'` term is
`(η₀' ρ) • Σ_jk (u_j u_k) • formAct (Mmat k j) V = 0` by k/j antisymmetry (`formAct_Mmat_swap`), and
the angular term's `ρ · η₀/ρ = η₀` leaves `η₀ • Σ_k Σ_j u_k • formAct (Mmat k j) D_j`, which is
`gammaFiber u (tangentialTerm …)` by `matrix_sum_eq_gamma_tangential_angularOutput` (tangent-slot
identity supplied, not assumed). -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWShellAngularPairing

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

variable {v : SliceCorrection}

theorem formAct_Cmat (j : Fin 3) (q : SpatialPoint) (x : ValueVec) :
    formAct (Cmat j q) x = ∑ k : Fin 3, q k • formAct (Mmat k j) x := by
  ext s
  rw [sum_apply_slot]
  simp only [formAct_apply, Cmat, PiLp.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem formAct_Mmat_swap (k j : Fin 3) (x : ValueVec) :
    formAct (Mmat j k) x = -formAct (Mmat k j) x := by
  have h : Mmat j k = fun a b => -(Mmat k j a b) := by
    funext a b; exact Mmat_antisymm k j a b
  rw [h, formAct_negMatrix]

/-- The accepted 008 literal shell derivative, packaged as a fibre vector. -/
theorem fieldDeriv_shellField (hv : SliceCore v) {R : ℝ} (q : SpatialPoint) (hq : 0 < q 2) (j : Fin 3) :
    fieldDeriv (shellField v R) q j
      = (deriv η₀ (rad q) * (dirOf q hq : E3) j) • valueOutput v R (dirOf q hq)
        + (η₀ (rad q) / rad q) • derivPart (angularOutput v R (dirOf q hq)) j := by
  ext s
  simp only [fieldDeriv_apply, shellField_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, derivPart_apply]
  exact spatialCoordDeriv_coreShell hv s q hq j

/-- Symmetric weights against an antisymmetric matrix table sum to zero. -/
theorem sum_uu_formAct_Mmat (u : sphere (0 : E3) 1) (x : ValueVec) :
    ∑ j : Fin 3, ∑ k : Fin 3, ((u : E3) j * (u : E3) k) • formAct (Mmat k j) x = 0 := by
  set S := ∑ j : Fin 3, ∑ k : Fin 3, ((u : E3) j * (u : E3) k) • formAct (Mmat k j) x with hS
  have hneg : S = -S := by
    calc S = ∑ k : Fin 3, ∑ j : Fin 3, ((u : E3) j * (u : E3) k) • formAct (Mmat k j) x := Finset.sum_comm
      _ = -S := by
        rw [hS, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [formAct_Mmat_swap k j, smul_neg, neg_neg, mul_comm]
  have h2 : S + S = 0 := by
    calc S + S = S + -S := by rw [← hneg]
      _ = 0 := by abel
  have h3 : (2 : ℝ) • S = 0 := by rw [two_smul]; exact h2
  exact (smul_eq_zero.mp h3).resolve_left two_ne_zero

/-- **Pointwise bridge on positive height.** -/
theorem coreShell_matrix_generator_eq (hv : SliceCore v) {R : ℝ} (q : SpatialPoint) (hq : 0 < q 2) :
    LM (shellField v R) q
      = η₀ (rad q) • gammaFiber (dirOf q hq : E3) (tangentialTerm (angularOutput v R (dirOf q hq))) := by
  have hρ : rad q ≠ 0 := (rad_pos_of_pos_height hq).ne'
  have hqk : ∀ k : Fin 3, q k = rad q * (dirOf q hq : E3) k := by
    intro k; rw [dirOf_apply, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
  rw [← matrix_sum_eq_gamma_tangential_angularOutput]
  unfold LM
  simp_rw [fieldDeriv_shellField hv q hq, formAct_add, formAct_smul, formAct_Cmat]
  rw [Finset.sum_add_distrib]
  have hfirst : ∑ j : Fin 3, (deriv η₀ (rad q) * (dirOf q hq : E3) j)
      • ∑ k : Fin 3, q k • formAct (Mmat k j) (valueOutput v R (dirOf q hq)) = 0 := by
    have hterm : ∀ j k : Fin 3, (deriv η₀ (rad q) * (dirOf q hq : E3) j)
        • (q k • formAct (Mmat k j) (valueOutput v R (dirOf q hq)))
        = (deriv η₀ (rad q) * rad q)
          • (((dirOf q hq : E3) j * (dirOf q hq : E3) k) • formAct (Mmat k j) (valueOutput v R (dirOf q hq))) := by
      intro j k; rw [hqk k, smul_smul, smul_smul]; congr 1; ring
    simp_rw [Finset.smul_sum]
    simp_rw [hterm]
    simp_rw [← Finset.smul_sum]
    rw [sum_uu_formAct_Mmat, smul_zero]
  have hsecond : ∑ j : Fin 3, (η₀ (rad q) / rad q)
      • ∑ k : Fin 3, q k • formAct (Mmat k j) (derivPart (angularOutput v R (dirOf q hq)) j)
      = η₀ (rad q) • ∑ k : Fin 3, ∑ j : Fin 3,
          (dirOf q hq : E3) k • formAct (Mmat k j) (derivPart (angularOutput v R (dirOf q hq)) j) := by
    conv_rhs => rw [Finset.sum_comm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hqk k, smul_smul, smul_smul]
    congr 1
    field_simp
    ring
  rw [hfirst, hsecond, zero_add]

end KWShellAngularPairing

#print axioms KWShellAngularPairing.coreShell_matrix_generator_eq
