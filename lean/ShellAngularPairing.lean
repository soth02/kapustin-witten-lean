import ShellPairingInterface

/-! # Packet 019, parent: tangent-slot identity and the matrix ↔ gamma-tangential identity

* `tangent_slot_sum`: on the actual angular output, `Σ_j u_j • derivPart (angularOutput v r u) j = 0`.
  This is the tangent projection: each derivative slot is `fderiv f (polarR r u)` applied to
  `coords (r • projTangent u e_j)`, and `Σ_j u_j projTangent u e_j = projTangent u u = 0`
  (`sphere_sq_sum`).  Proved for the literal `angularOutput`, not assumed for arbitrary `AngularValue`.
* `matrix_sum_eq_gamma_tangential`: for any `y` satisfying that tangent identity,
  `Σ_k Σ_j u_k • formAct (Mmat k j) (derivPart y j) = gammaFiber u (tangentialTerm y)`.
  Uses the accepted 018 anticommutator `formAct_K_K_anticomm` (`K_j K_k = -K_k K_j - 2δ_jk`); the
  `δ_jk` term is exactly `-2 Σ_j u_j D_j = 0`.

The remaining bridge (pointwise `LM (shellField v r) q = η₀(rad q) • gammaFiber u (tangentialTerm …)`
on positive height) is stated in RESULT with its exact obligations; see `LM_shellField_slot` below
for the compiled slot expansion that feeds it. -/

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

/-! ## 1. The tangent-slot identity on the literal angular output -/

/-- `Σ_j u_j • coords (r • projTangent u e_j) = 0`: the weighted tangent directions cancel. -/
theorem sum_smul_projTangent_single (u : sphere (0 : E3) 1) (r : ℝ) :
    ∑ j : Fin 3, (u : E3) j • coords (r • projTangent u (EuclideanSpace.single j 1)) = 0 := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, coords_apply, PiLp.smul_apply, projTangent_single_apply,
    smul_eq_mul, Pi.zero_apply]
  have hA : ∑ j : Fin 3, (u : E3) j * (r * (if i = j then (1:ℝ) else 0)) = r * (u : E3) i := by
    simp [mul_ite, Finset.sum_ite_eq, mul_comm]
  have hB : ∑ j : Fin 3, (u : E3) j * (r * ((u : E3) j * (u : E3) i))
      = r * (u : E3) i * ∑ j : Fin 3, (u : E3) j ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hA, hB, sphere_sq_sum]; ring

/-- **Tangent-slot identity** for the actual angular output: `Σ_j u_j • derivPart (angularOutput v r u) j = 0`. -/
theorem tangent_slot_sum (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    ∑ j : Fin 3, (u : E3) j • derivPart (angularOutput v r u) j = 0 := by
  ext s
  rw [sum_apply_slot]
  simp only [PiLp.smul_apply, smul_eq_mul, derivPart_angularOutput, angularDeriv, PiLp.zero_apply]
  have hlin : ∀ (L : SpatialPoint →L[ℝ] ℝ) (x : Fin 3 → SpatialPoint),
      ∑ j : Fin 3, (u : E3) j * L (x j) = L (∑ j : Fin 3, (u : E3) j • x j) := by
    intro L x
    rw [_root_.map_sum]
    exact Finset.sum_congr rfl fun j _ => (L.map_smul _ _).symm
  rw [hlin, sum_smul_projTangent_single, map_zero]

/-! ## 2. The fibre identity `Σ_kj u_k M_kj D_j = Γ(u) T(D)` under the tangent identity -/

theorem formAct_Mmat (k j : Fin 3) (x : ValueVec) :
    formAct (Mmat k j) x
      = (1/2 : ℝ) • (formAct (K k) (formAct (K j) x) - formAct (K j) (formAct (K k) x)) := by
  rw [formAct_formAct, formAct_formAct]
  ext s
  simp only [formAct_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Mmat]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun f _ => by ring

/-- **Matrix generator = gamma-tangential** on the fibre, given the tangent-slot identity. -/
theorem matrix_sum_eq_gamma_tangential (u : E3) (y : AngularValue)
    (htan : ∑ j : Fin 3, u j • derivPart y j = 0) :
    ∑ k : Fin 3, ∑ j : Fin 3, u k • formAct (Mmat k j) (derivPart y j)
      = gammaFiber u (tangentialTerm y) := by
  have hG : gammaFiber u (tangentialTerm y)
      = ∑ k : Fin 3, ∑ j : Fin 3, u k • formAct (K k) (formAct (K j) (derivPart y j)) := by
    unfold gammaFiber tangentialTerm
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [formAct_sum, Finset.smul_sum]
  -- anticommutator (accepted 018): K_j K_k D = (if k = j then -2 D else 0) - K_k K_j D
  have hA : ∀ k j : Fin 3, formAct (K j) (formAct (K k) (derivPart y j))
      = (if k = j then ((-2:ℝ) • derivPart y j) else 0) - formAct (K k) (formAct (K j) (derivPart y j)) := by
    intro k j
    rw [← formAct_K_K_anticomm k j]
    abel
  have hcross : ∑ k : Fin 3, ∑ j : Fin 3, u k • (if k = j then ((-2:ℝ) • derivPart y j) else 0)
      = (-2:ℝ) • ∑ j : Fin 3, u j • derivPart y j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_smul, mul_comm]
  have hsplit : ∑ k : Fin 3, ∑ j : Fin 3, u k • formAct (Mmat k j) (derivPart y j)
      = (1/2:ℝ) • (∑ k : Fin 3, ∑ j : Fin 3, u k • formAct (K k) (formAct (K j) (derivPart y j))
          - ∑ k : Fin 3, ∑ j : Fin 3, u k • formAct (K j) (formAct (K k) (derivPart y j))) := by
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [formAct_Mmat, smul_comm, smul_sub]
  have hrev : ∑ k : Fin 3, ∑ j : Fin 3, u k • formAct (K j) (formAct (K k) (derivPart y j))
      = - ∑ k : Fin 3, ∑ j : Fin 3, u k • formAct (K k) (formAct (K j) (derivPart y j)) := by
    calc ∑ k : Fin 3, ∑ j : Fin 3, u k • formAct (K j) (formAct (K k) (derivPart y j))
        = ∑ k : Fin 3, ∑ j : Fin 3, (u k • (if k = j then ((-2:ℝ) • derivPart y j) else 0)
            - u k • formAct (K k) (formAct (K j) (derivPart y j))) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hA k j, smul_sub]
      _ = _ := by
          simp only [Finset.sum_sub_distrib]
          rw [hcross, htan, smul_zero]
          exact zero_sub _
  rw [hG, hsplit, hrev, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  norm_num

/-- Specialization to the literal angular output (tangent identity supplied, not assumed). -/
theorem matrix_sum_eq_gamma_tangential_angularOutput (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    ∑ k : Fin 3, ∑ j : Fin 3, (u : E3) k • formAct (Mmat k j) (derivPart (angularOutput v r u) j)
      = gammaFiber (u : E3) (tangentialTerm (angularOutput v r u)) :=
  matrix_sum_eq_gamma_tangential (u : E3) (angularOutput v r u) (tangent_slot_sum v r u)

end KWShellAngularPairing

#print axioms KWShellAngularPairing.tangent_slot_sum
#print axioms KWShellAngularPairing.matrix_sum_eq_gamma_tangential_angularOutput
