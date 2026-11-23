/-
Packet 034, lane B — the ordered-pair scalar IBP identity feeding the `W` remainder.

Inputs (accepted, never restated):
* `KWAngularLift033.scalar_tangential_ibp_derivative` (supplier 1),
* `KWAngularLift033B.angularDeriv_commutator`         (supplier 2),
* the accepted integrability wrappers of `KWScalarIBP032` / `KWAngularLift033`.

Output: the antisymmetric part of the ordered pair `(D_j F_a, D_k F_b)` is a pure
first-order boundary expression.  Writing `F_a u = slotFun v a (polarR r u)` and
`D_j a = angularDeriv (slotFun v a) u r j`, the elimination of the two second-order
integrals gives, for EVERY pair `j k` (no `j ≠ k` needed):

  ∫ D_j a · D_k b − ∫ D_k a · D_j b = ∫ n_j F_a D_k b − ∫ n_k F_a D_j b.

NOTE ON COEFFICIENTS (do not silently reconcile): the parent's provisional target had a
four-term right-hand side with coefficient 1.  The algebra gives a TWO-term right-hand
side; the symmetric four-term form is the same identity with a factor 2 on the left and
the `b`-terms carrying the OPPOSITE sign to the provisional statement — see
`ibp_antisym_pair_symm` below, which is proved, not assumed.
-/
import PrincipalInterface

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWPrincipal034B

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B
open KWPrincipal034
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. Integrability of the four scalar integrand shapes

Every one of these is an accepted wrapper, transported across the accepted sampling identity
`slotFun_angularLift_polarR` inside an `Integrable.congr` lambda. -/

/-- `D_j F_a · D_k F_b` is integrable on the upper hemisphere. -/
theorem integrable_deriv_mul_deriv {v : SliceCorrection} (hv : SliceCore v) (a b : Slot)
    (j k : Fin 3) {r : ℝ} (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      angularDeriv (slotFun v a) u r j * angularDeriv (slotFun v b) u r k) σplus := by
  refine (integrable_angularDeriv_mul_angularDeriv hv hv a b j k r r).congr
    (Filter.Eventually.of_forall (fun u => ?_))
  simp only [slotFun_angularLift_polarR k v b hr u]

/-- `n_j · F_a · D_k F_b` is integrable on the upper hemisphere. -/
theorem integrable_coord_mul_deriv {v : SliceCorrection} (hv : SliceCore v) (a b : Slot)
    (j k : Fin 3) {r : ℝ} (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      (u : E3) j * slotFun v a (polarR r u) * angularDeriv (slotFun v b) u r k) σplus := by
  refine (integrable_coord_mul_mul_lift hv hv a b j k r r).congr
    (Filter.Eventually.of_forall (fun u => ?_))
  simp only [slotFun_angularLift_polarR k v b hr u]

/-- `F_a · D_j D_k F_b` (the retained second-order integrand) is integrable. -/
theorem integrable_mul_deriv_lift {v : SliceCorrection} (hv : SliceCore v) (a b : Slot)
    (j k : Fin 3) (r : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      slotFun v a (polarR r u) * angularDeriv (slotFun (angularLift k v) b) u r j) σplus :=
  integrable_mul_angularDeriv_lift hv hv a b j k r r

/-! ## 2. The commutator, integrated over `σplus` -/

/-- The difference of the two second-order integrals is first order.  This is supplier 2
multiplied by `F_a` and integrated; both `integral_sub` steps are justified by section 1. -/
theorem lift_second_order_diff {v : SliceCorrection} (hv : SliceCore v) (a b : Slot)
    (j k : Fin 3) {r : ℝ} (hr : 0 < r) :
    (∫ u, slotFun v a (polarR r u) *
        angularDeriv (slotFun (angularLift k v) b) u r j ∂σplus)
      - (∫ u, slotFun v a (polarR r u) *
          angularDeriv (slotFun (angularLift j v) b) u r k ∂σplus)
    = (∫ u, (u : E3) j * slotFun v a (polarR r u) *
          angularDeriv (slotFun v b) u r k ∂σplus)
      - (∫ u, (u : E3) k * slotFun v a (polarR r u) *
          angularDeriv (slotFun v b) u r j ∂σplus) := by
  have hI1 := integrable_mul_deriv_lift hv a b j k r
  have hI2 := integrable_mul_deriv_lift hv a b k j r
  have hJ1 := integrable_coord_mul_deriv hv a b j k hr
  have hJ2 := integrable_coord_mul_deriv hv a b k j hr
  have e1 : (∫ u, slotFun v a (polarR r u) *
        angularDeriv (slotFun (angularLift k v) b) u r j ∂σplus)
      - (∫ u, slotFun v a (polarR r u) *
          angularDeriv (slotFun (angularLift j v) b) u r k ∂σplus)
      = ∫ u, (slotFun v a (polarR r u) *
            angularDeriv (slotFun (angularLift k v) b) u r j
          - slotFun v a (polarR r u) *
            angularDeriv (slotFun (angularLift j v) b) u r k) ∂σplus :=
    (integral_sub hI1 hI2).symm
  have e3 : (∫ u, (u : E3) j * slotFun v a (polarR r u) *
        angularDeriv (slotFun v b) u r k ∂σplus)
      - (∫ u, (u : E3) k * slotFun v a (polarR r u) *
          angularDeriv (slotFun v b) u r j ∂σplus)
      = ∫ u, ((u : E3) j * slotFun v a (polarR r u) * angularDeriv (slotFun v b) u r k
          - (u : E3) k * slotFun v a (polarR r u) * angularDeriv (slotFun v b) u r j) ∂σplus :=
    (integral_sub hJ1 hJ2).symm
  have e2 : (∫ u, (slotFun v a (polarR r u) *
            angularDeriv (slotFun (angularLift k v) b) u r j
          - slotFun v a (polarR r u) *
            angularDeriv (slotFun (angularLift j v) b) u r k) ∂σplus)
      = ∫ u, ((u : E3) j * slotFun v a (polarR r u) * angularDeriv (slotFun v b) u r k
          - (u : E3) k * slotFun v a (polarR r u) * angularDeriv (slotFun v b) u r j) ∂σplus := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    have hc := angularDeriv_commutator hv b j k hr u
    linear_combination (slotFun v a (polarR r u)) * hc
  rw [e1, e3, e2]

/-! ## 3. The ordered-pair identity -/

/-- **Main deliverable.**  The antisymmetric part of the ordered derivative pair is the
first-order boundary difference.  Valid for all `j k`, including `j = k` (both sides are
then `0`).  Two terms on the right, not four. -/
theorem ibp_antisym_pair {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r)
    (a b : Slot) (j k : Fin 3) :
    (∫ u, angularDeriv (slotFun v a) u r j * angularDeriv (slotFun v b) u r k ∂σplus)
      - (∫ u, angularDeriv (slotFun v a) u r k * angularDeriv (slotFun v b) u r j ∂σplus)
    = (∫ u, (u : E3) j * slotFun v a (polarR r u) *
          angularDeriv (slotFun v b) u r k ∂σplus)
      - (∫ u, (u : E3) k * slotFun v a (polarR r u) *
          angularDeriv (slotFun v b) u r j ∂σplus) := by
  have h1 := scalar_tangential_ibp_derivative hv hv a b j k hr hr
  have h2 := scalar_tangential_ibp_derivative hv hv a b k j hr hr
  have h3 := lift_second_order_diff hv a b j k hr
  linarith

/-! ## 4. Commuted / symmetrised restatements -/

/-- Pointwise commutation of the two derivative factors under the integral. -/
theorem integral_deriv_mul_comm (v : SliceCorrection) (a b : Slot) (j k : Fin 3) (r : ℝ) :
    (∫ u, angularDeriv (slotFun v a) u r j * angularDeriv (slotFun v b) u r k ∂σplus)
      = ∫ u, angularDeriv (slotFun v b) u r k * angularDeriv (slotFun v a) u r j ∂σplus :=
  integral_congr_ae (Filter.Eventually.of_forall (fun u => mul_comm _ _))

/-- The same identity with the slot-swapped second integral, which is the shape the
assembly meets when it symmetrises over `(a,b)`. -/
theorem ibp_pair_commuted {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r)
    (a b : Slot) (j k : Fin 3) :
    (∫ u, angularDeriv (slotFun v a) u r j * angularDeriv (slotFun v b) u r k ∂σplus)
      - (∫ u, angularDeriv (slotFun v b) u r j * angularDeriv (slotFun v a) u r k ∂σplus)
    = (∫ u, (u : E3) j * slotFun v a (polarR r u) *
          angularDeriv (slotFun v b) u r k ∂σplus)
      - (∫ u, (u : E3) k * slotFun v a (polarR r u) *
          angularDeriv (slotFun v b) u r j ∂σplus) := by
  have hswap := integral_deriv_mul_comm v b a j k r
  have h := ibp_antisym_pair hv hr a b j k
  rw [← hswap] at h
  exact h

/-- The four-term symmetric form, with the coefficients the algebra actually produces:
the left-hand side carries a factor `2`, and the `b`-terms enter with the sign opposite to
the `a`-terms.  Obtained by adding `ibp_antisym_pair` for `(a,b)` and for `(b,a)`. -/
theorem ibp_antisym_pair_symm {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r)
    (a b : Slot) (j k : Fin 3) :
    2 * ((∫ u, angularDeriv (slotFun v a) u r j * angularDeriv (slotFun v b) u r k ∂σplus)
        - (∫ u, angularDeriv (slotFun v b) u r j * angularDeriv (slotFun v a) u r k ∂σplus))
    = (∫ u, (u : E3) j * slotFun v a (polarR r u) *
          angularDeriv (slotFun v b) u r k ∂σplus)
      - (∫ u, (u : E3) k * slotFun v a (polarR r u) *
          angularDeriv (slotFun v b) u r j ∂σplus)
      - (∫ u, (u : E3) j * slotFun v b (polarR r u) *
          angularDeriv (slotFun v a) u r k ∂σplus)
      + (∫ u, (u : E3) k * slotFun v b (polarR r u) *
          angularDeriv (slotFun v a) u r j ∂σplus) := by
  have hab := ibp_pair_commuted hv hr a b j k
  have hba := ibp_pair_commuted hv hr b a j k
  linarith

/-! ## 5. The antisymmetrically weighted ordered-pair sum

The `W`-shaped consumer sums the ordered pair over `(j,k)` against a weight that is
antisymmetric in the index pair.  Against such a weight the whole second-order content
cancels and the derivative-pair sum equals its first-order boundary counterpart. -/

/-- **Step 2.**  For any constant weight `c` with `c k j = -c j k`, the weighted ordered-pair
sum of `D_j F_a · D_k F_b` equals the weighted sum of the boundary integrand
`n_j F_a · D_k F_b`.  (Only `ibp_antisym_pair` and antisymmetry of `c` are used.) -/
theorem weighted_sum_antisym {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r)
    (a b : Slot) (c : Fin 3 → Fin 3 → ℝ) (hc : ∀ j k, c k j = - c j k) :
    (∑ j : Fin 3, ∑ k : Fin 3, c j k *
        ∫ u, angularDeriv (slotFun v a) u r j * angularDeriv (slotFun v b) u r k ∂σplus)
    = ∑ j : Fin 3, ∑ k : Fin 3, c j k *
        ∫ u, (u : E3) j * slotFun v a (polarR r u) *
          angularDeriv (slotFun v b) u r k ∂σplus := by
  have h01 := ibp_antisym_pair hv hr a b 0 1
  have h02 := ibp_antisym_pair hv hr a b 0 2
  have h12 := ibp_antisym_pair hv hr a b 1 2
  have d0 : c 0 0 = 0 := by linarith [hc 0 0]
  have d1 : c 1 1 = 0 := by linarith [hc 1 1]
  have d2 : c 2 2 = 0 := by linarith [hc 2 2]
  simp only [Fin.sum_univ_three]
  rw [hc 0 1, hc 0 2, hc 1 2, d0, d1, d2]
  linear_combination (c 0 1) * h01 + (c 0 2) * h02 + (c 1 2) * h12

end KWPrincipal034B

#print axioms KWPrincipal034B.ibp_antisym_pair
#print axioms KWPrincipal034B.ibp_pair_commuted
#print axioms KWPrincipal034B.ibp_antisym_pair_symm
#print axioms KWPrincipal034B.weighted_sum_antisym
