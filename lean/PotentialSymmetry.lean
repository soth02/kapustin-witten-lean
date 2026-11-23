import FiniteSymmetry
import FormAdjoint
import LieAdjoint

/-! # Packet 018: symmetry of the actual zero-order potential `Γ(n) V(n)`

Pointwise theorem on the frozen 014 fibre definitions: with the Hardy slots of each field tied to the
field itself by `hardyPart y = (n 2)⁻¹ • x`, the zero-order term `Γ(n) V(n)(x, y)` of the frozen `B₁`
map is symmetric for the real Euclidean inner product of `ValueVec` (24 real slots).

Route (PI-018, signs tracked separately):
* form-index transpose (`inner_formAct`, helper A) and the checked skewness `K_skew`/`N_skew` give
  `⟪K x, x'⟫ = -⟪x, K x'⟫` and the same for `N`;
* Lie-index skew adjointness `inner_lieAct` (helper B) and the commutation `formAct_lieAct`;
* `K_anticomm` / `KN_anticomm` (checked review-017 object) turn the operator minus its formal transpose
  into `-2 Σ_j n_j ad(A_j(n))`, which `seedA_radial_cancel` kills.

The height premise `0 < n 2` is stated as in the plan; the algebra itself holds for every `n` and every
Hardy scale `c` (see `inner_gamma_symm`).  Nothing here is `SymmetricPair J B`, positivity, an inverse or
KW existence; the derivative transport `T` and the graph extension are separate work. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWPotentialSymmetry

open MeasureTheory Set Finset Metric
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets KWStaticKWAlgebra
open KWAngularCarrier KWValueCarrier KWAngularClosedGraph KWAngularJointAdmission KWRegularityImports
open KWAngularOperator KWAngularFinite
open scoped RealInnerProductSpace InnerProductSpace

/-! ## 1. Transposes of the actual tables (`K_skew`, `N_skew`) and the `K`/`N` adjoint signs -/

theorem formAct_K_transpose (k : Fin 3) (x : ValueVec) :
    formAct (fun a b => K k b a) x = -formAct (K k) x := by
  have h : (fun a b => K k b a) = fun a b => -(K k a b) := by
    funext a b; exact K_skew k b a
  rw [h, formAct_negMatrix]

theorem formAct_N_transpose (i : Fin 4) (x : ValueVec) :
    formAct (fun a b => N i b a) x = -formAct (N i) x := by
  have h : (fun a b => N i b a) = fun a b => -(N i a b) := by
    funext a b; exact N_skew i b a
  rw [h, formAct_negMatrix]

theorem inner_formAct_K (k : Fin 3) (x x' : ValueVec) :
    ⟪formAct (K k) x, x'⟫_ℝ = -⟪x, formAct (K k) x'⟫_ℝ := by
  rw [inner_formAct, formAct_K_transpose, inner_neg_right]

theorem inner_formAct_N (i : Fin 4) (x x' : ValueVec) :
    ⟪formAct (N i) x, x'⟫_ℝ = -⟪x, formAct (N i) x'⟫_ℝ := by
  rw [inner_formAct, formAct_N_transpose, inner_neg_right]

/-! ## 2. Fibre anticommutators from the checked finite identities -/

theorem formAct_K_K_anticomm (k j : Fin 3) (z : ValueVec) :
    formAct (K k) (formAct (K j) z) + formAct (K j) (formAct (K k) z)
      = if k = j then ((-2 : ℝ) • z) else 0 := by
  by_cases hkj : k = j
  · rw [hkj, if_pos rfl]
    have h : (fun a b => (∑ l : Fin 8, K j a l * K j l b) + ∑ l : Fin 8, K j a l * K j l b)
        = fun a b => if a = b then (-2 : ℝ) else 0 := by
      funext a b
      have := K_anticomm j j a b
      simpa using this
    -- after `rw [hkj]` both factors coincide, so one `formAct_formAct` rewrites both occurrences
    rw [formAct_formAct, ← formAct_addMatrix, h, formAct_diag]
  · rw [if_neg hkj]
    have h : (fun a b => (∑ l : Fin 8, K k a l * K j l b) + ∑ l : Fin 8, K j a l * K k l b)
        = fun _ _ => (0 : ℝ) := by
      funext a b
      have := K_anticomm k j a b
      simpa [hkj] using this
    rw [formAct_formAct, formAct_formAct, ← formAct_addMatrix, h, formAct_zeroMatrix]

theorem formAct_K_N_anticomm (k : Fin 3) (i : Fin 4) (z : ValueVec) :
    formAct (K k) (formAct (N i) z) + formAct (N i) (formAct (K k) z) = 0 := by
  have h : (fun a b => (∑ l : Fin 8, K k a l * N i l b) + ∑ l : Fin 8, N i a l * K k l b)
      = fun _ _ => (0 : ℝ) := by
    funext a b; exact KN_anticomm k i a b
  rw [formAct_formAct, formAct_formAct, ← formAct_addMatrix, h, formAct_zeroMatrix]

/-- `K_k (Σ_j K_j w_j + Σ_i N_i v_i) + (Σ_j K_j K_k w_j + Σ_i N_i K_k v_i) = -2 w_k`. -/
theorem K_anticomm_fibre (k : Fin 3) (w : Fin 3 → ValueVec) (v : Fin 4 → ValueVec) :
    formAct (K k) ((∑ j : Fin 3, formAct (K j) (w j)) + ∑ i : Fin 4, formAct (N i) (v i))
      + ((∑ j : Fin 3, formAct (K j) (formAct (K k) (w j)))
          + ∑ i : Fin 4, formAct (N i) (formAct (K k) (v i)))
      = (-2 : ℝ) • w k := by
  rw [formAct_add, formAct_sum, formAct_sum, add_add_add_comm, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  simp only [formAct_K_K_anticomm, formAct_K_N_anticomm, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ k)]

/-! ## 3. Pairing moves: one `K`, one table, one bracket -/

theorem inner_K_M_lie (k : Fin 3) (M : Fin 8 → Fin 8 → ℝ) (φ : Fin 3 → ℝ) (x x' : ValueVec) :
    ⟪formAct (K k) (formAct M (lieAct φ x)), x'⟫_ℝ
      = ⟪x, formAct (fun a b => M b a) (formAct (K k) (lieAct φ x'))⟫_ℝ := by
  rw [inner_formAct_K, inner_formAct, inner_lieAct, neg_neg, ← formAct_lieAct, ← formAct_lieAct]

theorem inner_KK_lie (k j : Fin 3) (φ : Fin 3 → ℝ) (x x' : ValueVec) :
    ⟪formAct (K k) (formAct (K j) (lieAct φ x)), x'⟫_ℝ
      = -⟪x, formAct (K j) (formAct (K k) (lieAct φ x'))⟫_ℝ := by
  rw [inner_K_M_lie, formAct_K_transpose, inner_neg_right]

theorem inner_KN_lie (k : Fin 3) (i : Fin 4) (φ : Fin 3 → ℝ) (x x' : ValueVec) :
    ⟪formAct (K k) (formAct (N i) (lieAct φ x)), x'⟫_ℝ
      = -⟪x, formAct (N i) (formAct (K k) (lieAct φ x'))⟫_ℝ := by
  rw [inner_K_M_lie, formAct_N_transpose, inner_neg_right]

/-! ## 4. The abstract zero-order operator is formally symmetric when `Σ_j n_j A_j = 0` -/

/-- Vector identity: `Γ(n)(Σ_j K_j ad(A_j) x' + Σ_i N_i ad(Φ_i) x')` plus its formal-transpose
expression equals `-2 ad(Σ_k n_k A_k) x' = 0`. -/
theorem gamma_op_add_transpose (n : E3) (A : Fin 3 → Fin 3 → ℝ) (Φ : Fin 4 → Fin 3 → ℝ)
    (hA : (∑ j : Fin 3, n j • A j) = 0) (x' : ValueVec) :
    gammaFiber n ((∑ j : Fin 3, formAct (K j) (lieAct (A j) x'))
        + ∑ i : Fin 4, formAct (N i) (lieAct (Φ i) x'))
      + ∑ k : Fin 3, n k • ((∑ j : Fin 3, formAct (K j) (formAct (K k) (lieAct (A j) x')))
          + ∑ i : Fin 4, formAct (N i) (formAct (K k) (lieAct (Φ i) x'))) = 0 := by
  unfold gammaFiber
  rw [← Finset.sum_add_distrib]
  have h2 : ∀ k : Fin 3,
      n k • formAct (K k) ((∑ j : Fin 3, formAct (K j) (lieAct (A j) x'))
          + ∑ i : Fin 4, formAct (N i) (lieAct (Φ i) x'))
        + n k • ((∑ j : Fin 3, formAct (K j) (formAct (K k) (lieAct (A j) x')))
          + ∑ i : Fin 4, formAct (N i) (formAct (K k) (lieAct (Φ i) x')))
        = (-2 : ℝ) • lieAct (n k • A k) x' := by
    intro k
    rw [← smul_add, K_anticomm_fibre, smul_comm, lieAct_smul_left]
  rw [Finset.sum_congr rfl fun k _ => h2 k, ← Finset.smul_sum, ← lieAct_sum_left, hA,
    lieAct_zero_left, smul_zero]

/-- Pairing identity: for any connection coefficients with `Σ_j n_j A_j = 0` and any Higgs coefficients. -/
theorem inner_gamma_symm (n : E3) (A : Fin 3 → Fin 3 → ℝ) (Φ : Fin 4 → Fin 3 → ℝ)
    (hA : (∑ j : Fin 3, n j • A j) = 0) (x x' : ValueVec) :
    ⟪gammaFiber n ((∑ j : Fin 3, formAct (K j) (lieAct (A j) x))
        + ∑ i : Fin 4, formAct (N i) (lieAct (Φ i) x)), x'⟫_ℝ
      = ⟪x, gammaFiber n ((∑ j : Fin 3, formAct (K j) (lieAct (A j) x'))
        + ∑ i : Fin 4, formAct (N i) (lieAct (Φ i) x'))⟫_ℝ := by
  have hT : ∀ k : Fin 3,
      ⟪formAct (K k) ((∑ j : Fin 3, formAct (K j) (lieAct (A j) x))
          + ∑ i : Fin 4, formAct (N i) (lieAct (Φ i) x)), x'⟫_ℝ
        = -⟪x, (∑ j : Fin 3, formAct (K j) (formAct (K k) (lieAct (A j) x')))
          + ∑ i : Fin 4, formAct (N i) (formAct (K k) (lieAct (Φ i) x'))⟫_ℝ := by
    intro k
    rw [formAct_add, formAct_sum, formAct_sum, inner_add_left, sum_inner, sum_inner, inner_add_right,
      inner_sum, inner_sum, neg_add, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => inner_KK_lie k j (A j) x x'
    · exact Finset.sum_congr rfl fun i _ => inner_KN_lie k i (Φ i) x x'
  have hG := gamma_op_add_transpose n A Φ hA x'
  rw [add_eq_zero_iff_eq_neg] at hG
  rw [hG, inner_neg_right, inner_sum]
  unfold gammaFiber
  rw [sum_inner, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [real_inner_smul_left, real_inner_smul_right, hT k, mul_neg]

/-! ## 5. The actual potential under the Hardy constraint -/

/-- `potentialTerm n x y` with `hardyPart y = c • x`: the Hardy slots become the Higgs coefficient
`Φ_i(n) = seedPhiReg n i + c • seedPhiSing n i` acting on `x`. -/
theorem potentialTerm_of_hardy (n : E3) (c : ℝ) (x : ValueVec) (y : AngularValue)
    (hy : hardyPart y = c • x) :
    potentialTerm n x y
      = (∑ j : Fin 3, formAct (K j) (lieAct (seedA n (spatialConnectionIndex j)) x))
        + ∑ i : Fin 4, formAct (N i) (lieAct (seedPhiReg n i + c • seedPhiSing n i) x) := by
  unfold potentialTerm
  rw [hy, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lieAct_add_left, lieAct_smul_left, lieAct_smul_right, formAct_add]

/-- The constrained zero-order operator is symmetric for every `n : E3` and every Hardy scale `c`. -/
theorem inner_gamma_potentialC (n : E3) (c : ℝ) (x x' : ValueVec) :
    ⟪gammaFiber n ((∑ j : Fin 3, formAct (K j) (lieAct (seedA n (spatialConnectionIndex j)) x))
        + ∑ i : Fin 4, formAct (N i) (lieAct (seedPhiReg n i + c • seedPhiSing n i) x)), x'⟫_ℝ
      = ⟪x, gammaFiber n ((∑ j : Fin 3, formAct (K j) (lieAct (seedA n (spatialConnectionIndex j)) x'))
        + ∑ i : Fin 4, formAct (N i) (lieAct (seedPhiReg n i + c • seedPhiSing n i) x'))⟫_ℝ :=
  inner_gamma_symm n (fun j => seedA n (spatialConnectionIndex j))
    (fun i => seedPhiReg n i + c • seedPhiSing n i) (seedA_radial_cancel n) x x'

/-- **Pointwise symmetry of the actual zero-order potential** (frozen target of packet 018).
`hn : 0 < n 2` is the hemisphere height premise of the plan; the algebra does not consume it. -/
theorem gamma_potential_pairing (n : E3) (hn : 0 < n 2) (x x' : ValueVec) (y y' : AngularValue)
    (hy : hardyPart y = (n 2)⁻¹ • x) (hy' : hardyPart y' = (n 2)⁻¹ • x') :
    ⟪gammaFiber n (potentialTerm n x y), x'⟫_ℝ = ⟪x, gammaFiber n (potentialTerm n x' y')⟫_ℝ := by
  rw [potentialTerm_of_hardy n ((n 2)⁻¹) x y hy, potentialTerm_of_hardy n ((n 2)⁻¹) x' y' hy']
  exact inner_gamma_potentialC n ((n 2)⁻¹) x x'

/-! ## 6. Literal core specialization: two independent fields and sampling radii -/

theorem hardyPart_angularOutput_eq (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    hardyPart (angularOutput v r u) = ((u : E3) 2)⁻¹ • valueOutput v r u := by
  ext s
  rw [hardyPart_angularOutput, PiLp.smul_apply, valueOutput_apply, smul_eq_mul, div_eq_inv_mul]

/-- The actual core: `x = valueOutput v r u`, `y = angularOutput v r u` and independently
`x' = valueOutput v' r' u`, `y' = angularOutput v' r' u`, at a direction `u` of the upper hemisphere
(`0 < u 2`), with independent positive sampling radii. -/
theorem core_gamma_potential_pairing (v v' : SliceCorrection) (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r')
    (u : sphere (0 : E3) 1) (hu : 0 < (u : E3) 2) :
    ⟪gammaFiber u (potentialTerm u (valueOutput v r u) (angularOutput v r u)), valueOutput v' r' u⟫_ℝ
      = ⟪valueOutput v r u,
          gammaFiber u (potentialTerm u (valueOutput v' r' u) (angularOutput v' r' u))⟫_ℝ :=
  gamma_potential_pairing u hu _ _ _ _ (hardyPart_angularOutput_eq v r u) (hardyPart_angularOutput_eq v' r' u)

end KWPotentialSymmetry

end

#print axioms KWPotentialSymmetry.gamma_potential_pairing
#print axioms KWPotentialSymmetry.core_gamma_potential_pairing
#print axioms KWPotentialSymmetry.inner_gamma_symm
#print axioms KWPotentialSymmetry.K_anticomm_fibre
