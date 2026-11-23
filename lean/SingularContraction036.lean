/-
Packet 036, lane B: the singular cross-term contraction.

Target: the literal `hIBP` premise of `KWSingular035I.singular_energy_identity_of_analysis`.

Proved unconditionally here:
* `kappa_symm`       — `K j ∘ M n` is self-adjoint in the pairing form the slot expansion uses
                        (from the accepted `KWSingular035B.inner_K_M_symm`);
* `cross_symmetrize` — the resulting symmetrisation `2⟪y, K_j M n z⟫ = ⟪y,·z⟫ + ⟪z,·y⟫`.

Conditional, every premise explicitly named and retained:
* `singular_cross_ibp` — the target, from the scalar weighted pairing `hpair` (lane A supplies it),
  the pointwise slot expansion `hLHS` / reassembly `hassemble`, and four named integrability
  premises which are exactly what the finite-sum/integral exchanges consume.
-/
import WeightedPairing035
import SingularFiber
import SingularIdentity

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace KWSingular036B

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035
open KWSingular035A KWSingular035A2 KWSingular035W KWSingular035B KWSingular035I
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 1. Self-adjointness of `K j ∘ M n`, in pairing form (unconditional) -/

/-- The slot matrix `κ_j(s,t,n) = ⟪e_s, K_j (M n e_t)⟫` is symmetric in `(s,t)`: here in the
basis-free form that produces it. -/
theorem kappa_symm (j : Fin 3) (n : E3) (y z : ValueVec) :
    ⟪y, formAct (K j) (M n z)⟫_ℝ = ⟪z, formAct (K j) (M n y)⟫_ℝ := by
  rw [← KWSingular035B.inner_K_M_symm j n y z, real_inner_comm]

/-- The symmetrisation that turns the cross pairing into the `D F · F + F · D F` shape which the
weighted scalar pairing acts on. -/
theorem cross_symmetrize (j : Fin 3) (n : E3) (y z : ValueVec) :
    2 * ⟪y, formAct (K j) (M n z)⟫_ℝ
      = ⟪y, formAct (K j) (M n z)⟫_ℝ + ⟪z, formAct (K j) (M n y)⟫_ℝ := by
  rw [← kappa_symm j n y z]; ring

/-! ## 2. The contraction (conditional; every premise named and retained) -/

/-- **The literal `hIBP` premise of `KWSingular035I.singular_energy_identity_of_analysis`.**

Retained premises:
* `hpair`      — the weighted scalar tangential pairing, for every weight `(c0, cX, cY)`, every
  ordered slot pair and every tangential index (lane A's deliverable);
* `hLHS`       — the pointwise slot expansion of the cross integrand against the affine slot matrix
  `κ_j(s,t,n) = cc (κc j s t) (κ0 j s t) (κ1 j s t) n`, already symmetrised by `cross_symmetrize`;
* `hassemble`  — the pointwise reassembly of the weighted right-hand side into the two fiber
  operators `A` and `C`;
* `hIL`, `hIR` — the per-`(j,s,t)` integrability making the two finite-sum/integral exchanges legal;
* `hIC`, `hIA` — integrability of the two right-hand energies, splitting the final difference. -/
theorem singular_cross_ibp {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r)
    (κc κ0 κ1 : Fin 3 → Slot → Slot → ℝ)
    (hpair : ∀ (c0 cX cY : ℝ) (a b : Slot) (j : Fin 3),
      (∫ u : sphere (0 : E3) 1, KWSingular035A2.cc c0 cX cY u / (u : E3) 2
          * (angularDeriv (slotFun v a) u r j * slotFun v b (polarR r u)
            + slotFun v a (polarR r u) * angularDeriv (slotFun v b) u r j) ∂σplus)
        = ∫ u : sphere (0 : E3) 1,
            (KWSingular035A2.cc c0 cX cY u * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
              + ((u : E3) j * KWSingular035A2.cc c0 cX cY u
                  - KWSingular035A2.Dcc c0 cX cY j u) / (u : E3) 2)
            * (slotFun v a (polarR r u) * slotFun v b (polarR r u)) ∂σplus)
    (hLHS : ∀ u : sphere (0 : E3) 1,
      (-2) * ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ)
          / ((u : E3) 2))
        = ∑ j : Fin 3, ∑ s : Slot, ∑ t : Slot,
            -(KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u / (u : E3) 2
              * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)
                + slotFun v s (polarR r u) * angularDeriv (slotFun v t) u r j)))
    (hassemble : ∀ u : sphere (0 : E3) 1,
      (∑ j : Fin 3, ∑ s : Slot, ∑ t : Slot,
        -((KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u
              * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
            + ((u : E3) j * KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u
                - KWSingular035A2.Dcc (κc j s t) (κ0 j s t) (κ1 j s t) j u) / (u : E3) 2)
          * (slotFun v s (polarR r u) * slotFun v t (polarR r u))))
        = ⟪valueOutput v r u, C (u : E3) (valueOutput v r u)⟫_ℝ / ((u : E3) 2)
          - ⟪valueOutput v r u, A (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ / ((u : E3) 2) ^ 2)
    (hIL : ∀ (j : Fin 3) (s t : Slot), Integrable (fun u : sphere (0 : E3) 1 =>
      KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u / (u : E3) 2
        * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)
          + slotFun v s (polarR r u) * angularDeriv (slotFun v t) u r j)) σplus)
    (hIR : ∀ (j : Fin 3) (s t : Slot), Integrable (fun u : sphere (0 : E3) 1 =>
      (KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u
            * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
          + ((u : E3) j * KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u
              - KWSingular035A2.Dcc (κc j s t) (κ0 j s t) (κ1 j s t) j u) / (u : E3) 2)
        * (slotFun v s (polarR r u) * slotFun v t (polarR r u))) σplus)
    (hIC : Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪valueOutput v r u, C (u : E3) (valueOutput v r u)⟫_ℝ / ((u : E3) 2)) σplus)
    (hIA : Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪valueOutput v r u, A (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
        / ((u : E3) 2) ^ 2) σplus) :
    (∫ u : sphere (0 : E3) 1, (-2) *
        ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ)
          / ((u : E3) 2)) ∂σplus)
      = (∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, C (u : E3) (valueOutput v r u)⟫_ℝ / ((u : E3) 2) ∂σplus)
        - ∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, A (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus := by
  -- beta-reduced negated integrability (the shape the finite-sum exchanges rewrite against)
  have hILn : ∀ (j : Fin 3) (s t : Slot), Integrable (fun u : sphere (0 : E3) 1 =>
      -(KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u / (u : E3) 2
        * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)
          + slotFun v s (polarR r u) * angularDeriv (slotFun v t) u r j))) σplus :=
    fun j s t => (hIL j s t).neg
  have hIRn : ∀ (j : Fin 3) (s t : Slot), Integrable (fun u : sphere (0 : E3) 1 =>
      -((KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u
            * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
          + ((u : E3) j * KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u
              - KWSingular035A2.Dcc (κc j s t) (κ0 j s t) (κ1 j s t) j u) / (u : E3) 2)
        * (slotFun v s (polarR r u) * slotFun v t (polarR r u)))) σplus :=
    fun j s t => (hIR j s t).neg
  -- per-`(j,s,t)` application of the weighted scalar pairing, with the outer sign
  have key : ∀ (j : Fin 3) (s t : Slot),
      (∫ u : sphere (0 : E3) 1,
          -(KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u / (u : E3) 2
            * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)
              + slotFun v s (polarR r u) * angularDeriv (slotFun v t) u r j)) ∂σplus)
        = ∫ u : sphere (0 : E3) 1,
            -((KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u
                  * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
                + ((u : E3) j * KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u
                    - KWSingular035A2.Dcc (κc j s t) (κ0 j s t) (κ1 j s t) j u) / (u : E3) 2)
              * (slotFun v s (polarR r u) * slotFun v t (polarR r u))) ∂σplus := by
    intro j s t
    rw [integral_neg, integral_neg, hpair (κc j s t) (κ0 j s t) (κ1 j s t) s t j]
  rw [integral_congr_ae (Filter.Eventually.of_forall hLHS)]
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun s _ =>
        integrable_finset_sum _ fun t _ => hILn j s t)]
  have step : ∀ j : Fin 3,
      (∑ s : Slot, ∫ u : sphere (0 : E3) 1, ∑ t : Slot,
          -(KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u / (u : E3) 2
            * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)
              + slotFun v s (polarR r u) * angularDeriv (slotFun v t) u r j)) ∂σplus)
        = ∑ s : Slot, ∫ u : sphere (0 : E3) 1, ∑ t : Slot,
            -((KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u
                  * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
                + ((u : E3) j * KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u
                    - KWSingular035A2.Dcc (κc j s t) (κ0 j s t) (κ1 j s t) j u) / (u : E3) 2)
              * (slotFun v s (polarR r u) * slotFun v t (polarR r u))) ∂σplus := by
    intro j
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [integral_finset_sum _ (fun t _ => hILn j s t),
      integral_finset_sum _ (fun t _ => hIRn j s t)]
    exact Finset.sum_congr rfl fun t _ => key j s t
  have step2 : ∀ j : Fin 3,
      (∫ u : sphere (0 : E3) 1, ∑ s : Slot, ∑ t : Slot,
          -(KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u / (u : E3) 2
            * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)
              + slotFun v s (polarR r u) * angularDeriv (slotFun v t) u r j)) ∂σplus)
        = ∫ u : sphere (0 : E3) 1, ∑ s : Slot, ∑ t : Slot,
            -((KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u
                  * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
                + ((u : E3) j * KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u
                    - KWSingular035A2.Dcc (κc j s t) (κ0 j s t) (κ1 j s t) j u) / (u : E3) 2)
              * (slotFun v s (polarR r u) * slotFun v t (polarR r u))) ∂σplus := by
    intro j
    rw [integral_finset_sum _ (fun s _ => integrable_finset_sum _ fun t _ => hILn j s t),
      integral_finset_sum _ (fun s _ => integrable_finset_sum _ fun t _ => hIRn j s t)]
    exact step j
  rw [Finset.sum_congr rfl fun j (_ : j ∈ (Finset.univ : Finset (Fin 3))) => step2 j]
  rw [← integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun s _ =>
        integrable_finset_sum _ fun t _ => hIRn j s t)]
  rw [integral_congr_ae (Filter.Eventually.of_forall hassemble)]
  exact integral_sub hIC hIA

/-! ## 3. The affine slot matrix `κ` (unconditional) -/

/-- The standard slot basis vector of the fiber space `ValueVec = EuclideanSpace ℝ Slot`. -/
noncomputable def eSlot (s : Slot) : ValueVec := EuclideanSpace.single s (1 : ℝ)

/-- Constant part of the slot matrix `κ_j(s,t,n) = ⟪e_s, K_j (M n e_t)⟫`. -/
noncomputable def kapC (j : Fin 3) (s t : Slot) : ℝ := ⟪eSlot s, formAct (K j) (Mc (eSlot t))⟫_ℝ

/-- Coefficient of `n 0` in the slot matrix. -/
noncomputable def kap0 (j : Fin 3) (s t : Slot) : ℝ := ⟪eSlot s, formAct (K j) (M0 (eSlot t))⟫_ℝ

/-- Coefficient of `n 1` in the slot matrix. -/
noncomputable def kap1 (j : Fin 3) (s t : Slot) : ℝ := ⟪eSlot s, formAct (K j) (M1 (eSlot t))⟫_ℝ

/-- **Affineness of the slot matrix.**  `⟪e_s, K_j (M n e_t)⟫` is exactly the accepted weight
`cc c0 cX cY` of the scalar weighted pairing, with constant coefficients. -/
theorem kappa_affine (j : Fin 3) (s t : Slot) (u : sphere (0 : E3) 1) :
    ⟪eSlot s, formAct (K j) (M (u : E3) (eSlot t))⟫_ℝ
      = KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u := by
  rw [KWSingular035B.M_affine, KWPotentialSymmetry.formAct_add, KWPotentialSymmetry.formAct_add,
    KWPotentialSymmetry.formAct_smul, KWPotentialSymmetry.formAct_smul,
    inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  simp only [KWSingular035A2.cc, kapC, kap0, kap1]
  ring

/-- The affine slot weight is symmetric in the slot pair (self-adjointness of `K j ∘ M n`). -/
theorem kappa_cc_symm (j : Fin 3) (s t : Slot) (u : sphere (0 : E3) 1) :
    KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
      = KWSingular035A2.cc (kapC j t s) (kap0 j t s) (kap1 j t s) u := by
  rw [← kappa_affine, ← kappa_affine, kappa_symm]

/-- A symmetric slot weight lets the two halves of the tangential product be exchanged. -/
theorem sum_symmetrize (g : Slot → Slot → ℝ) (hg : ∀ s t : Slot, g s t = g t s)
    (a b : Slot → ℝ) :
    (∑ s : Slot, ∑ t : Slot, -(g s t * (a s * b t)))
      = ∑ s : Slot, ∑ t : Slot, -(g s t * (b s * a t)) := by
  have h1 : (∑ s : Slot, ∑ t : Slot, -(g s t * (a s * b t)))
      = ∑ t : Slot, ∑ s : Slot, -(g s t * (a s * b t)) := Finset.sum_comm
  rw [h1]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by rw [hg t s]; ring

/-! ## 4. The pointwise cross integrand, symmetrised (conditional on the raw slot expansion) -/

/-- **The `hLHS` premise of `singular_cross_ibp`, derived from the raw slot expansion.**
Only the unsymmetrised expansion `hexpand` of `⟪d_j, K_j (M n x)⟫` and the slot symmetry `hsym`
of the affine weight (supplied unconditionally by `kappa_cc_symm`) are needed. -/
theorem cross_pointwise {v : SliceCorrection} {r : ℝ} (u : sphere (0 : E3) 1)
    (κc κ0 κ1 : Fin 3 → Slot → Slot → ℝ)
    (hsym : ∀ (j : Fin 3) (s t : Slot),
      KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u
        = KWSingular035A2.cc (κc j t s) (κ0 j t s) (κ1 j t s) u)
    (hexpand : ∀ j : Fin 3,
      ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ
        = ∑ s : Slot, ∑ t : Slot, KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u
            * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u))) :
    (-2) * ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ)
        / ((u : E3) 2))
      = ∑ j : Fin 3, ∑ s : Slot, ∑ t : Slot,
          -(KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u / (u : E3) 2
            * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)
              + slotFun v s (polarR r u) * angularDeriv (slotFun v t) u r j)) := by
  have hj : ∀ j : Fin 3,
      (∑ s : Slot, ∑ t : Slot,
          -(KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u / (u : E3) 2
            * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)
              + slotFun v s (polarR r u) * angularDeriv (slotFun v t) u r j)))
        = (-2) * (⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ
            / ((u : E3) 2)) := by
    intro j
    have hsplitp : ∀ s t : Slot,
        -(KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u / (u : E3) 2
            * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)
              + slotFun v s (polarR r u) * angularDeriv (slotFun v t) u r j))
          = -(KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u / (u : E3) 2
                * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)))
            + -(KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u / (u : E3) 2
                * (slotFun v s (polarR r u) * angularDeriv (slotFun v t) u r j)) := by
      intro s t; ring
    simp only [hsplitp, Finset.sum_add_distrib]
    rw [← sum_symmetrize
        (fun s t => KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u / (u : E3) 2)
        (fun s t => by simp only [hsym j s t])
        (fun s => angularDeriv (slotFun v s) u r j)
        (fun t => slotFun v t (polarR r u))]
    have hX : (∑ s : Slot, ∑ t : Slot,
        -(KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u / (u : E3) 2
          * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u))))
        = -(⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ / ((u : E3) 2)) := by
      rw [hexpand j, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_div, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ => by ring
    rw [hX]; ring
  have hsum : (∑ j : Fin 3, ∑ s : Slot, ∑ t : Slot,
      -(KWSingular035A2.cc (κc j s t) (κ0 j s t) (κ1 j s t) u / (u : E3) 2
        * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)
          + slotFun v s (polarR r u) * angularDeriv (slotFun v t) u r j)))
      = ∑ j : Fin 3, (-2) * (⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ
          / ((u : E3) 2)) := Finset.sum_congr rfl fun j _ => hj j
  rw [hsum, Finset.sum_div, ← Finset.mul_sum]

/-! ## 5. The contraction with the affine slot matrix made concrete -/

/-- **`singular_cross_ibp` with the slot weight discharged.**  The symmetrised pointwise premise
`hLHS` is replaced by the raw slot expansion `hexpand` against the concrete affine matrix
`kapC / kap0 / kap1`; its symmetry is discharged internally by `kappa_cc_symm`. -/
theorem singular_cross_ibp_of_expansion {v : SliceCorrection} (hv : SliceCore v) {r : ℝ} (hr : 0 < r)
    (hpair : ∀ (c0 cX cY : ℝ) (a b : Slot) (j : Fin 3),
      (∫ u : sphere (0 : E3) 1, KWSingular035A2.cc c0 cX cY u / (u : E3) 2
          * (angularDeriv (slotFun v a) u r j * slotFun v b (polarR r u)
            + slotFun v a (polarR r u) * angularDeriv (slotFun v b) u r j) ∂σplus)
        = ∫ u : sphere (0 : E3) 1,
            (KWSingular035A2.cc c0 cX cY u * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
              + ((u : E3) j * KWSingular035A2.cc c0 cX cY u
                  - KWSingular035A2.Dcc c0 cX cY j u) / (u : E3) 2)
            * (slotFun v a (polarR r u) * slotFun v b (polarR r u)) ∂σplus)
    (hexpand : ∀ (u : sphere (0 : E3) 1) (j : Fin 3),
      ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ
        = ∑ s : Slot, ∑ t : Slot, KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
            * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)))
    (hassemble : ∀ u : sphere (0 : E3) 1,
      (∑ j : Fin 3, ∑ s : Slot, ∑ t : Slot,
        -((KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
              * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
            + ((u : E3) j * KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
                - KWSingular035A2.Dcc (kapC j s t) (kap0 j s t) (kap1 j s t) j u) / (u : E3) 2)
          * (slotFun v s (polarR r u) * slotFun v t (polarR r u))))
        = ⟪valueOutput v r u, C (u : E3) (valueOutput v r u)⟫_ℝ / ((u : E3) 2)
          - ⟪valueOutput v r u, A (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ / ((u : E3) 2) ^ 2)
    (hIL : ∀ (j : Fin 3) (s t : Slot), Integrable (fun u : sphere (0 : E3) 1 =>
      KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u / (u : E3) 2
        * (angularDeriv (slotFun v s) u r j * slotFun v t (polarR r u)
          + slotFun v s (polarR r u) * angularDeriv (slotFun v t) u r j)) σplus)
    (hIR : ∀ (j : Fin 3) (s t : Slot), Integrable (fun u : sphere (0 : E3) 1 =>
      (KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
            * (if (2 : Fin 3) = j then (1:ℝ) else 0) / (u : E3) 2 ^ 2
          + ((u : E3) j * KWSingular035A2.cc (kapC j s t) (kap0 j s t) (kap1 j s t) u
              - KWSingular035A2.Dcc (kapC j s t) (kap0 j s t) (kap1 j s t) j u) / (u : E3) 2)
        * (slotFun v s (polarR r u) * slotFun v t (polarR r u))) σplus)
    (hIC : Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪valueOutput v r u, C (u : E3) (valueOutput v r u)⟫_ℝ / ((u : E3) 2)) σplus)
    (hIA : Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪valueOutput v r u, A (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
        / ((u : E3) 2) ^ 2) σplus) :
    (∫ u : sphere (0 : E3) 1, (-2) *
        ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ)
          / ((u : E3) 2)) ∂σplus)
      = (∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, C (u : E3) (valueOutput v r u)⟫_ℝ / ((u : E3) 2) ∂σplus)
        - ∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, A (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus :=
  singular_cross_ibp hv hr kapC kap0 kap1 hpair
    (fun u => cross_pointwise u kapC kap0 kap1 (fun j s t => kappa_cc_symm j s t u) (hexpand u))
    hassemble hIL hIR hIC hIA

/-! ## 6. Seam check: the conclusion is literally the pinned `hIBP` premise -/

/-- `hsplit` and `hEM` are copied verbatim from the pinned
`KWSingular035I.singular_energy_identity_of_analysis`; `hIBP` is the conclusion of
`singular_cross_ibp`.  That this elaborates certifies the literal seam. -/
theorem seam_check (v : SliceCorrection) (r : ℝ)
    (hsplit : ES v r = ET v r
      + (∫ u : sphere (0 : E3) 1, (-2) *
          ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ)
            / ((u : E3) 2)) ∂σplus)
      + ∫ u : sphere (0 : E3) 1,
          ‖M (u : E3) (valueOutput v r u)‖ ^ 2 / ((u : E3) 2) ^ 2 ∂σplus)
    (hIBP : (∫ u : sphere (0 : E3) 1, (-2) *
          ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M (u : E3) (valueOutput v r u))⟫_ℝ)
            / ((u : E3) 2)) ∂σplus)
      = (∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, C (u : E3) (valueOutput v r u)⟫_ℝ / ((u : E3) 2) ∂σplus)
        - ∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, A (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus)
    (hEM : EM v r
      = (∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, M (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus)
        - ∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, A (u : E3) (M (u : E3) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus) :
    ES v r = ET v r + EM v r + EC v r :=
  KWSingular035I.singular_energy_identity_of_analysis v r hsplit hIBP hEM

end KWSingular036B

#print axioms KWSingular036B.kappa_symm
#print axioms KWSingular036B.cross_symmetrize
#print axioms KWSingular036B.singular_cross_ibp
#print axioms KWSingular036B.kappa_affine
#print axioms KWSingular036B.kappa_cc_symm
#print axioms KWSingular036B.sum_symmetrize
#print axioms KWSingular036B.cross_pointwise
#print axioms KWSingular036B.singular_cross_ibp_of_expansion
#print axioms KWSingular036B.seam_check
