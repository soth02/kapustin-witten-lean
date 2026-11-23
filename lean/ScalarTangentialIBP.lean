import AllScalarRotations
import CoordinateMultiplier
import ScalarIBPIntegrability

/-! # Packet 032 — the scalar tangential integration by parts on the actual core

**Target** (plan `work/auto-kw-angular-review-031/NEXT-PLAN.md`, slot 6 of `angular-027-036`):
for arbitrary actual `SliceCore v`, `SliceCore w`, scalar slots `a b`, independent positive radii
`r s`, and **every** `j : Fin 3`,

    ∫ D_j F · G dσ⁺  =  - ∫ F · D_j G dσ⁺  +  2 ∫ n_j F G dσ⁺

with `F = slotFun v a` sampled at `r`, `G = slotFun w b` sampled at `s`, `D = angularDeriv`,
`n = (u : E3)`, and the actual hemisphere measure `σplus`.

The proof is the one fixed in `agents/CONTRACT.md` before dispatch:

1. `rot k j` is the angular rotation `n_k D_j - n_j D_k`.  Lane A extends the accepted review-030
   skew pairing to every index pair (`KWScalarIBP032A.rotation_skew_pairing_all`).
2. Apply that pairing to `v` and to `coordMul k w` — multiplication by the normalized coordinate
   `n_k` — and sum over `k`.
3. On the left, `∑ₖ nₖ L_kj F = D_j F` (`sum_coord_mul_rot`), which is the first gate.
4. On the right, the product rule gives `∑ₖ L_kj(nₖ G) = D_j G - 2 n_j G` (`sum_rot_coordMul`);
   the literal `2` is `3 - 1`, three coordinates minus the unit-sphere constraint.

Every integral that is split or summed is shown integrable **separately** in
`ScalarIBPIntegrability`; nothing is inferred from an integrable difference.
No new axiom. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace KWScalarIBP032

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. The pointwise rotation sum of the coordinate-multiplied field -/

/-- **The correction identity, pointwise**: `∑ₖ L_kj(nₖ G) = D_j G - 2 n_j G`.
The coefficient `2` is `3 - ∑ₖ nₖ² = 3 - 1`. -/
theorem sum_rot_coordMul {w : SliceCorrection} (hw : SliceCore w) (b : Slot) (j : Fin 3)
    {s : ℝ} (hs : 0 < s) (u : sphere (0 : E3) 1) :
    ∑ k : Fin 3, rot k j (slotFun (coordMul k w) b) u s
      = angularDeriv (slotFun w b) u s j - 2 * ((u : E3) j * slotFun w b (polarR s u)) := by
  have hsq := sphere_sq_sum u
  have ht := sum_coord_mul_angularDeriv_eq_zero hw b s u
  have hexp : ∀ k : Fin 3, rot k j (slotFun (coordMul k w) b) u s
      = (u : E3) k * (((if j = k then (1 : ℝ) else 0) - (u : E3) j * (u : E3) k)
            * slotFun w b (polarR s u) + (u : E3) k * angularDeriv (slotFun w b) u s j)
        - (u : E3) j * (((if k = k then (1 : ℝ) else 0) - (u : E3) k * (u : E3) k)
            * slotFun w b (polarR s u) + (u : E3) k * angularDeriv (slotFun w b) u s k) := by
    intro k
    rw [rot, KWScalarIBP032B.angularDeriv_coordMul hw b k j hs u,
      KWScalarIBP032B.angularDeriv_coordMul hw b k k hs u]
  rw [Fin.sum_univ_three] at hsq ht
  rcases (by decide : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2) j with rfl | rfl | rfl
  · simp only [hexp]
    rw [Fin.sum_univ_three]
    norm_num [show ((0 : Fin 3) ≠ 1) from by decide, show ((0 : Fin 3) ≠ 2) from by decide]
    linear_combination (angularDeriv (slotFun w b) u s 0) * hsq - ((u : E3) 0) * ht
  · simp only [hexp]
    rw [Fin.sum_univ_three]
    norm_num [show ((1 : Fin 3) ≠ 0) from by decide, show ((1 : Fin 3) ≠ 2) from by decide]
    linear_combination (angularDeriv (slotFun w b) u s 1) * hsq - ((u : E3) 1) * ht
  · simp only [hexp]
    rw [Fin.sum_univ_three]
    norm_num [show ((2 : Fin 3) ≠ 0) from by decide, show ((2 : Fin 3) ≠ 1) from by decide]
    linear_combination (angularDeriv (slotFun w b) u s 2) * hsq - ((u : E3) 2) * ht

/-! ## 2. The theorem -/

/-- **Scalar tangential integration by parts on the actual core.**
`∫ D_j F · G = - ∫ F · D_j G + 2 ∫ n_j F G`, for every direction `j`, arbitrary actual core
fields, arbitrary scalar slots and **independent** positive sampling radii. -/
theorem scalar_tangential_ibp {v w : SliceCorrection} (hv : SliceCore v) (hw : SliceCore w)
    (a b : Slot) (j : Fin 3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (∫ u, angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u) ∂σplus)
      = -(∫ u, slotFun v a (polarR r u) * angularDeriv (slotFun w b) u s j ∂σplus)
        + 2 * ∫ u, (u : E3) j * slotFun v a (polarR r u) * slotFun w b (polarR s u) ∂σplus := by
  -- (i) the pairing applied to `v` and `coordMul k w`, with the sampled coordinate pulled out
  have key : ∀ k : Fin 3,
      (∫ u, rot k j (slotFun v a) u r * ((u : E3) k * slotFun w b (polarR s u)) ∂σplus)
        = -∫ u, slotFun v a (polarR r u) * rot k j (slotFun (coordMul k w) b) u s ∂σplus := by
    intro k
    have h := KWScalarIBP032A.rotation_skew_pairing_all hv
      (KWScalarIBP032B.coordMul_core hw k) a b k j hr hs
    rw [← h]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by
      simp only [KWScalarIBP032B.slotFun_coordMul_polarR k w b hs u])
  -- (ii) the left-hand sum collapses by the first gate
  have hL : ∑ k : Fin 3,
      (∫ u, rot k j (slotFun v a) u r * ((u : E3) k * slotFun w b (polarR s u)) ∂σplus)
      = ∫ u, angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u) ∂σplus := by
    rw [← integral_finset_sum _ (fun k _ => integrable_rot_mul_coord hv hw a b k j r s)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show (∑ k : Fin 3, rot k j (slotFun v a) u r * ((u : E3) k * slotFun w b (polarR s u)))
      = angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u)
    rw [← sum_coord_mul_rot hv a j r u, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  -- (iii) the right-hand sum produces the derivative and the sphere correction
  have hR : ∑ k : Fin 3,
      (-∫ u, slotFun v a (polarR r u) * rot k j (slotFun (coordMul k w) b) u s ∂σplus)
      = -(∫ u, slotFun v a (polarR r u) * angularDeriv (slotFun w b) u s j ∂σplus)
        + 2 * ∫ u, (u : E3) j * slotFun v a (polarR r u) * slotFun w b (polarR s u) ∂σplus := by
    have hneg : ∑ k : Fin 3,
        (-∫ u, slotFun v a (polarR r u) * rot k j (slotFun (coordMul k w) b) u s ∂σplus)
        = -∑ k : Fin 3,
          (∫ u, slotFun v a (polarR r u) * rot k j (slotFun (coordMul k w) b) u s ∂σplus) := by
      simp
    rw [hneg, ← integral_finset_sum _ (fun k _ =>
      integrable_mul_rot hv (KWScalarIBP032B.coordMul_core hw k) a b k j r s)]
    have hpt : ∀ u : sphere (0 : E3) 1,
        (∑ k : Fin 3, slotFun v a (polarR r u) * rot k j (slotFun (coordMul k w) b) u s)
          = slotFun v a (polarR r u) * angularDeriv (slotFun w b) u s j
            - 2 * ((u : E3) j * slotFun v a (polarR r u) * slotFun w b (polarR s u)) := by
      intro u
      rw [← Finset.mul_sum, sum_rot_coordMul hw b j hs u]
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_sub (integrable_mul_angularDeriv hv hw a b j r s)
        ((integrable_coord_mul_mul hv hw a b j r s).const_mul 2),
      integral_const_mul]
    ring
  calc (∫ u, angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u) ∂σplus)
      = ∑ k : Fin 3,
        (∫ u, rot k j (slotFun v a) u r * ((u : E3) k * slotFun w b (polarR s u)) ∂σplus) := hL.symm
    _ = ∑ k : Fin 3,
        (-∫ u, slotFun v a (polarR r u) * rot k j (slotFun (coordMul k w) b) u s ∂σplus) :=
      Finset.sum_congr rfl fun k _ => key k
    _ = _ := hR

end KWScalarIBP032

end

#print axioms KWScalarIBP032.sum_rot_coordMul
#print axioms KWScalarIBP032.scalar_tangential_ibp
