import HeightDeriv

/-! # Packet 035, helper lane A — the weighted (inverse-height) scalar tangential IBP -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWSingular035A2

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035A
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-- The affine angular coefficient `c n = c0 + cX n₀ + cY n₁`. -/
noncomputable def cc (c0 cX cY : ℝ) (u : sphere (0 : E3) 1) : ℝ :=
  c0 + cX * (u : E3) 0 + cY * (u : E3) 1

/-- Its tangential derivative `D_j c`. -/
noncomputable def Dcc (c0 cX cY : ℝ) (j : Fin 3) (u : sphere (0 : E3) 1) : ℝ :=
  cX * ((if (0 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 0)
    + cY * ((if (1 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 1)

/-- The tangential derivative of the weight `c n / h`. -/
noncomputable def Pw (c0 cX cY : ℝ) (j : Fin 3) (u : sphere (0 : E3) 1) : ℝ :=
  Dcc c0 cX cY j u / (u : E3) 2
    - cc c0 cX cY u * ((if (2 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 2)
        / (u : E3) 2 ^ 2

theorem angularDeriv_heightMul' {v : SliceCorrection} (hv : SliceCore v) (c0 cX cY : ℝ) (a : Slot)
    (j : Fin 3) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) (hh : (u : E3) 2 ≠ 0) :
    angularDeriv (slotFun (heightMul c0 cX cY v) a) u r j
      = Pw c0 cX cY j u * slotFun v a (polarR r u)
        + cc c0 cX cY u / (u : E3) 2 * angularDeriv (slotFun v a) u r j := by
  rw [angularDeriv_heightMul hv c0 cX cY a j hr u hh]
  simp only [Pw, cc, Dcc]

theorem slotFun_heightMul_polarR' (c0 cX cY : ℝ) (v : SliceCorrection) (a : Slot)
    {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    slotFun (heightMul c0 cX cY v) a (polarR r u)
      = cc c0 cX cY u / (u : E3) 2 * slotFun v a (polarR r u) := by
  rw [slotFun_heightMul_polarR c0 cX cY v a hr u]; simp only [cc]

/-- **Weighted scalar tangential integration by parts.**
`∫ (c/h)(D_j F · G + F · D_j G) = ∫ (c δ_{j2}/h² + (n_j c - D_j c)/h) F G`.

**Provisional — hypotheses retained**: `hae` (the hemisphere measure gives no mass to the
equator `h = 0`) and the four integrability side conditions `hI1`–`hI4`, which are not available
from the accepted continuity-based review-032 integrability lemmas because `1/h` is unbounded at
the equator. -/
theorem weighted_scalar_tangential_ibp {v w : SliceCorrection} (hv : SliceCore v)
    (hw : SliceCore w) (c0 cX cY : ℝ) (a b : Slot) (j : Fin 3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hae : ∀ᵐ (u : sphere (0 : E3) 1) ∂σplus, (u : E3) 2 ≠ 0)
    (hI1 : Integrable (fun u : sphere (0 : E3) 1 => Pw c0 cX cY j u
      * (slotFun v a (polarR r u) * slotFun w b (polarR s u))) σplus)
    (hI2 : Integrable (fun u : sphere (0 : E3) 1 => cc c0 cX cY u / (u : E3) 2
      * (angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u))) σplus)
    (hI3 : Integrable (fun u : sphere (0 : E3) 1 => cc c0 cX cY u / (u : E3) 2
      * (slotFun v a (polarR r u) * angularDeriv (slotFun w b) u s j)) σplus)
    (hI4 : Integrable (fun u : sphere (0 : E3) 1 => (u : E3) j * (cc c0 cX cY u / (u : E3) 2
      * (slotFun v a (polarR r u) * slotFun w b (polarR s u)))) σplus) :
    (∫ u, cc c0 cX cY u / (u : E3) 2
        * (angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u)
          + slotFun v a (polarR r u) * angularDeriv (slotFun w b) u s j) ∂σplus)
      = ∫ u, (cc c0 cX cY u * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
          + ((u : E3) j * cc c0 cX cY u - Dcc c0 cX cY j u) / (u : E3) 2)
          * (slotFun v a (polarR r u) * slotFun w b (polarR s u)) ∂σplus := by
  have hcore := heightMul_core hv c0 cX cY
  have hIBP := scalar_tangential_ibp hcore hw a b j hr hs
  -- (1) the left-hand integrand of the accepted identity
  have hA : (∫ u, angularDeriv (slotFun (heightMul c0 cX cY v) a) u r j
        * slotFun w b (polarR s u) ∂σplus)
      = (∫ u, Pw c0 cX cY j u
            * (slotFun v a (polarR r u) * slotFun w b (polarR s u)) ∂σplus)
        + ∫ u, cc c0 cX cY u / (u : E3) 2
            * (angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u)) ∂σplus := by
    rw [← integral_add hI1 hI2]
    refine integral_congr_ae ?_
    filter_upwards [hae] with u hu
    simp only [angularDeriv_heightMul' hv c0 cX cY a j hr u hu]
    ring
  -- (2) the two right-hand integrands (no hypothesis on `h` needed)
  have hB : (∫ u, slotFun (heightMul c0 cX cY v) a (polarR r u)
        * angularDeriv (slotFun w b) u s j ∂σplus)
      = ∫ u, cc c0 cX cY u / (u : E3) 2
          * (slotFun v a (polarR r u) * angularDeriv (slotFun w b) u s j) ∂σplus := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [slotFun_heightMul_polarR' c0 cX cY v a hr u]; ring
  have hC : (∫ u, (u : E3) j * slotFun (heightMul c0 cX cY v) a (polarR r u)
        * slotFun w b (polarR s u) ∂σplus)
      = ∫ u, (u : E3) j * (cc c0 cX cY u / (u : E3) 2
          * (slotFun v a (polarR r u) * slotFun w b (polarR s u))) ∂σplus := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [slotFun_heightMul_polarR' c0 cX cY v a hr u]; ring
  -- (3) the goal's left side splits
  have hD : (∫ u, cc c0 cX cY u / (u : E3) 2
        * (angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u)
          + slotFun v a (polarR r u) * angularDeriv (slotFun w b) u s j) ∂σplus)
      = (∫ u, cc c0 cX cY u / (u : E3) 2
            * (angularDeriv (slotFun v a) u r j * slotFun w b (polarR s u)) ∂σplus)
        + ∫ u, cc c0 cX cY u / (u : E3) 2
            * (slotFun v a (polarR r u) * angularDeriv (slotFun w b) u s j) ∂σplus := by
    rw [← integral_add hI2 hI3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    beta_reduce
    ring
  -- (4) the goal's right side assembles
  have hE : (∫ u, (cc c0 cX cY u * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
          + ((u : E3) j * cc c0 cX cY u - Dcc c0 cX cY j u) / (u : E3) 2)
          * (slotFun v a (polarR r u) * slotFun w b (polarR s u)) ∂σplus)
      = 2 * (∫ u, (u : E3) j * (cc c0 cX cY u / (u : E3) 2
            * (slotFun v a (polarR r u) * slotFun w b (polarR s u))) ∂σplus)
        - ∫ u, Pw c0 cX cY j u
            * (slotFun v a (polarR r u) * slotFun w b (polarR s u)) ∂σplus := by
    rw [← integral_const_mul, ← integral_sub (hI4.const_mul 2) hI1]
    refine integral_congr_ae ?_
    filter_upwards [hae] with u hu
    simp only [Pw]
    by_cases hj : (2 : Fin 3) = j
    · simp only [if_pos hj]
      field_simp
      ring
    · simp only [if_neg hj]
      field_simp
      ring
  rw [hD, hE]
  rw [hA, hB, hC] at hIBP
  linarith [hIBP]

end KWSingular035A2

end

#print axioms KWSingular035A2.weighted_scalar_tangential_ibp
