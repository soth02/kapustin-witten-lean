/-
Packet 036, parent lane: the analytic splits of the singular energy.

Two obligations of `KWSingular035I.singular_energy_identity_of_analysis` are settled here:

* `hsplit` — the expansion of `ES` into the tangential energy, the cross integral and the squared
  potential integral, which needs the *separate* integrability of the three pieces; and
* `hEM`    — the additivity of the `EM` integral over its two pieces.

Both need integrability of integrands carrying the unbounded weights `1/h` and `1/h²`.  The accepted
review-032 integrability lemmas are continuity-based and do not apply directly.  Section 1 supplies
the missing analytic step from the accepted review-035 collar: a core field and all of its tangential
derivatives vanish on a neighbourhood of the equator, so the *whole integrand* vanishes there, and the
singular weight may be replaced by a continuous clipped weight `max h (δ/2)` in an everywhere equality.
This is the collar fallback the frozen plan authorises, used here for the energy pieces.

Nothing in this file assumes any part of lane A or lane B.
-/
import SingularIdentity
import CollarSupport035
import PrincipalSplit

namespace KWSingular036P

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032 KWScalarIBP032B
open KWAngularLift033 KWAngularLift033B KWPrincipal034 KWSingular035 KWSingular035B KWSingular035C
open KWSingular035I
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

variable {v : SliceCorrection} {r : ℝ}

/-! ## 1. The collar-clipped weight

`hclip δ u = max h(u) (δ/2)` is continuous and bounded below by `δ/2 > 0`, so dividing a continuous
numerator by any of its powers is continuous.  On the collar `h < δ/2` the sampled core field is
identically zero, so a numerator that vanishes with the field makes both quotients zero there. -/

/-- The clipped height. -/
noncomputable def hclip (δ : ℝ) (u : sphere (0 : E3) 1) : ℝ := max ((u : E3) 2) (δ / 2)

theorem continuous_hclip (δ : ℝ) : Continuous (hclip δ) :=
  Continuous.max ((continuous_apply (2 : Fin 3)).comp continuous_subtype_val) continuous_const

theorem hclip_pos {δ : ℝ} (hδ : 0 < δ) (u : sphere (0 : E3) 1) : 0 < hclip δ u :=
  lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- **Collar clipping.**  A continuous numerator that vanishes wherever the sampled core field
vanishes stays integrable after division by any power of the height. -/
theorem integrable_div_height_pow (hv : SliceCore v) (hr : 0 < r) (k : ℕ)
    (g : sphere (0 : E3) 1 → ℝ) (hg : Continuous g)
    (hz : ∀ u : sphere (0 : E3) 1, (∀ s : Slot, slotFun v s (polarR r u) = 0) →
      (∀ (s : Slot) (j : Fin 3), angularDeriv (slotFun v s) u r j = 0) → g u = 0) :
    Integrable (fun u : sphere (0 : E3) 1 => g u / ((u : E3) 2) ^ k) σplus := by
  obtain ⟨δ, hδ, hcol⟩ := exists_delta_slot_and_deriv_eq_zero hv
  have hcont : Continuous (fun u : sphere (0 : E3) 1 => g u / (hclip δ u) ^ k) :=
    hg.div ((continuous_hclip δ).pow k) fun u => (pow_pos (hclip_pos hδ u) k).ne'
  refine (integrable_sphere_of_continuous hcont).congr
    (Filter.Eventually.of_forall fun u => ?_)
  by_cases hu : δ / 2 ≤ (u : E3) 2
  · simp only [hclip, max_eq_left hu]
  · push_neg at hu
    have h1 : (u : E3) 2 < δ := by linarith
    have hzero : g u = 0 := hz u (fun s => (hcol hr u h1).1 s) (fun s j => (hcol hr u h1).2 s j)
    simp only [hzero, zero_div]

/-! ## 2. Continuity of the singular slot coordinates

`M n x` is affine in `n` with the three constant blocks `Mc, M0, M1`, each a `formAct` of a `lieAct`.
Both fiber actions are given slotwise by explicit polynomials, so every slot of the sampled singular
block is continuous in the direction. -/

/-- Every slot of a `formAct` of a slotwise-continuous family is continuous. -/
theorem continuous_formAct_slot {g : sphere (0 : E3) 1 → ValueVec}
    (hg : ∀ s : Slot, Continuous fun u => g u s) (Mat : Fin 8 → Fin 8 → ℝ) (s : Slot) :
    Continuous fun u : sphere (0 : E3) 1 => formAct Mat (g u) s := by
  simp only [formAct_apply]
  exact continuous_finset_sum _ fun f _ => continuous_const.mul (hg _)

/-- Every slot of a constant-`φ` `lieAct` of a slotwise-continuous family is continuous. -/
theorem continuous_lieAct_slot {g : sphere (0 : E3) 1 → ValueVec}
    (hg : ∀ s : Slot, Continuous fun u => g u s) (φ : Fin 3 → ℝ) (s : Slot) :
    Continuous fun u : sphere (0 : E3) 1 => lieAct φ (g u) s := by
  obtain ⟨s1, s2, s3⟩ := s
  simp only [lieAct_apply]
  fin_cases s3 <;>
    simp only [bracket, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] <;>
    exact ((continuous_const.mul (hg _)).sub (continuous_const.mul (hg _)))

theorem continuous_Mc_slot {g : sphere (0 : E3) 1 → ValueVec}
    (hg : ∀ s : Slot, Continuous fun u => g u s) (s : Slot) :
    Continuous fun u : sphere (0 : E3) 1 => Mc (g u) s :=
  continuous_formAct_slot (fun s' => continuous_lieAct_slot hg _ s') (N 0) s

theorem continuous_M0_slot {g : sphere (0 : E3) 1 → ValueVec}
    (hg : ∀ s : Slot, Continuous fun u => g u s) (s : Slot) :
    Continuous fun u : sphere (0 : E3) 1 => M0 (g u) s := by
  simp only [M0, PiLp.add_apply]
  exact (continuous_formAct_slot (fun s' => continuous_lieAct_slot hg _ s') (N 1) s).add
    (continuous_formAct_slot (fun s' => continuous_lieAct_slot hg _ s') (N 2) s)

theorem continuous_M1_slot {g : sphere (0 : E3) 1 → ValueVec}
    (hg : ∀ s : Slot, Continuous fun u => g u s) (s : Slot) :
    Continuous fun u : sphere (0 : E3) 1 => M1 (g u) s := by
  simp only [M1, PiLp.add_apply]
  exact (continuous_formAct_slot (fun s' => continuous_lieAct_slot hg _ s') (N 1) s).add
    (continuous_formAct_slot (fun s' => continuous_lieAct_slot hg _ s') (N 2) s)

/-- Every slot of the sampled singular block `M n x` is continuous in the direction. -/
theorem continuous_M_slot {g : sphere (0 : E3) 1 → ValueVec}
    (hg : ∀ s : Slot, Continuous fun u => g u s) (s : Slot) :
    Continuous fun u : sphere (0 : E3) 1 => M ((u : E3)) (g u) s := by
  have hcoord : ∀ i : Fin 3, Continuous fun u : sphere (0 : E3) 1 => (u : E3) i :=
    fun i => (continuous_apply i).comp continuous_subtype_val
  simp only [M_affine, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ((continuous_Mc_slot hg s).add ((hcoord 0).mul (continuous_M0_slot hg s))).add
    ((hcoord 1).mul (continuous_M1_slot hg s))

theorem continuous_value_slot (hv : SliceCore v) (r : ℝ) :
    ∀ s : Slot, Continuous fun u : sphere (0 : E3) 1 => valueOutput v r u s :=
  fun s => continuous_valueOutput_slot hv r s

theorem continuous_coord (i : Fin 3) : Continuous fun u : sphere (0 : E3) 1 => (u : E3) i :=
  (continuous_apply i).comp continuous_subtype_val

/-- Every slot of `A n` applied to a slotwise-continuous family is continuous. -/
theorem continuous_A_slot {g : sphere (0 : E3) 1 → ValueVec}
    (hg : ∀ s : Slot, Continuous fun u => g u s) (s : Slot) :
    Continuous fun u : sphere (0 : E3) 1 => A ((u : E3)) (g u) s := by
  simp only [A_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, gammaFiber_apply]
  exact (continuous_formAct_slot hg (K 2) s).sub ((continuous_coord 2).mul
    ((((continuous_coord 0).mul (continuous_formAct_slot hg (K 0) s)).add
      ((continuous_coord 1).mul (continuous_formAct_slot hg (K 1) s))).add
      ((continuous_coord 2).mul (continuous_formAct_slot hg (K 2) s))))

/-! ## 3. Separate integrability of the three energy integrands -/

/-- The tangential square: continuity only, no singular weight. -/
theorem integrable_norm_sq_tangential (hv : SliceCore v) (r : ℝ) :
    Integrable (fun u : sphere (0 : E3) 1 => ‖tangentialTerm (angularOutput v r u)‖ ^ 2) σplus := by
  refine integrable_sphere_of_continuous ?_
  have hexp : ∀ u : sphere (0 : E3) 1, ‖tangentialTerm (angularOutput v r u)‖ ^ 2
      = ∑ j : Fin 3, ∑ k : Fin 3,
          ⟪formAct (K j) (d v r u j), formAct (K k) (d v r u k)⟫_ℝ := by
    intro u
    rw [← real_inner_self_eq_norm_sq, tangentialTerm_eq, sum_inner]
    exact Finset.sum_congr rfl fun j _ => by rw [inner_sum]
  simp only [hexp]
  refine continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ => ?_
  simp only [inner_slot_sum]
  exact continuous_finset_sum _ fun s _ =>
    (continuous_formAct_d_slot hv r j (K j) s).mul (continuous_formAct_d_slot hv r k (K k) s)

/-- **The cross integrand is integrable.**  Its numerator is a finite sum of products carrying a
tangential-derivative factor, which the collar kills together with the field. -/
theorem integrable_cross (hv : SliceCore v) (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 => (-2) *
      ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ)
        / ((u : E3) 2))) σplus := by
  have hM : ∀ s : Slot, Continuous fun u : sphere (0 : E3) 1 =>
      M ((u : E3)) (valueOutput v r u) s := fun s => continuous_M_slot (continuous_value_slot hv r) s
  have hnum : Continuous fun u : sphere (0 : E3) 1 => (-2 : ℝ) *
      ∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ := by
    refine continuous_const.mul (continuous_finset_sum _ fun j _ => ?_)
    simp only [inner_slot_sum]
    exact continuous_finset_sum _ fun s _ =>
      (continuous_d_slot hv r j s).mul (continuous_formAct_slot hM (K j) s)
  have hzero : ∀ u : sphere (0 : E3) 1, (∀ s : Slot, slotFun v s (polarR r u) = 0) →
      (∀ (s : Slot) (j : Fin 3), angularDeriv (slotFun v s) u r j = 0) →
      (-2 : ℝ) * ∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ = 0 := by
    intro u _ hd
    have : ∀ j : Fin 3, ⟪d v r u j, formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ = 0 := by
      intro j
      rw [inner_slot_sum]
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [show d v r u j s = angularDeriv (slotFun v s) u r j from rfl, hd s j, zero_mul]
    simp only [this, Finset.sum_const_zero, mul_zero]
  have := integrable_div_height_pow hv hr 1 _ hnum hzero
  refine this.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [pow_one, mul_div_assoc]

/-- **The squared-potential integrand is integrable**, in the pairing form; the norm form follows by
`M`-self-adjointness. -/
theorem integrable_inner_M_M (hv : SliceCore v) (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪valueOutput v r u, M ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
        / ((u : E3) 2) ^ 2) σplus := by
  have hM : ∀ s : Slot, Continuous fun u : sphere (0 : E3) 1 =>
      M ((u : E3)) (valueOutput v r u) s := fun s => continuous_M_slot (continuous_value_slot hv r) s
  refine integrable_div_height_pow hv hr 2 _ ?_ ?_
  · simp only [inner_slot_sum]
    exact continuous_finset_sum _ fun s _ =>
      (continuous_value_slot hv r s).mul (continuous_M_slot hM s)
  · intro u hval _
    rw [inner_slot_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [show valueOutput v r u s = slotFun v s (polarR r u) from rfl, hval s, zero_mul]

theorem integrable_norm_sq_M (hv : SliceCore v) (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ‖M ((u : E3)) (valueOutput v r u)‖ ^ 2 / ((u : E3) 2) ^ 2) σplus := by
  refine (integrable_inner_M_M hv hr).congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [norm_M_sq_of_symm ((u : E3)) (valueOutput v r u) (M_selfAdjoint ((u : E3)))]

theorem integrable_inner_A_M (hv : SliceCore v) (hr : 0 < r) :
    Integrable (fun u : sphere (0 : E3) 1 =>
      ⟪valueOutput v r u, A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
        / ((u : E3) 2) ^ 2) σplus := by
  have hM : ∀ s : Slot, Continuous fun u : sphere (0 : E3) 1 =>
      M ((u : E3)) (valueOutput v r u) s := fun s => continuous_M_slot (continuous_value_slot hv r) s
  refine integrable_div_height_pow hv hr 2 _ ?_ ?_
  · simp only [inner_slot_sum]
    exact continuous_finset_sum _ fun s _ =>
      (continuous_value_slot hv r s).mul (continuous_A_slot hM s)
  · intro u hval _
    rw [inner_slot_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [show valueOutput v r u s = slotFun v s (polarR r u) from rfl, hval s, zero_mul]

/-! ## 4. The two analytic obligations of the accepted assembly -/

/-- **`hsplit` discharged.**  The pointwise square of review 035 integrates piecewise. -/
theorem singular_split (hv : SliceCore v) (hr : 0 < r) :
    ES v r = ET v r
      + (∫ u : sphere (0 : E3) 1, (-2) *
          ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ)
            / ((u : E3) 2)) ∂σplus)
      + ∫ u : sphere (0 : E3) 1,
          ‖M ((u : E3)) (valueOutput v r u)‖ ^ 2 / ((u : E3) 2) ^ 2 ∂σplus := by
  have hT := integrable_norm_sq_tangential hv r
  have hX := integrable_cross hv hr
  have hMsq := integrable_norm_sq_M hv hr
  have hpt : ES v r = ∫ u : sphere (0 : E3) 1,
      (‖tangentialTerm (angularOutput v r u)‖ ^ 2
        + (-2) * ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ)
            / ((u : E3) 2))
        + ‖M ((u : E3)) (valueOutput v r u)‖ ^ 2 / ((u : E3) 2) ^ 2) ∂σplus := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    exact norm_S_sq v r u
  have hTX : Integrable (fun u : sphere (0 : E3) 1 =>
      ‖tangentialTerm (angularOutput v r u)‖ ^ 2
        + (-2) * ((∑ j : Fin 3, ⟪d v r u j, formAct (K j) (M ((u : E3)) (valueOutput v r u))⟫_ℝ)
            / ((u : E3) 2))) σplus := hT.add hX
  rw [hpt, integral_add hTX hMsq, integral_add hT hX, ET_def]

/-- **`hEM` discharged.**  The `EM` integral splits over its two separately integrable pieces. -/
theorem singular_EM_split (hv : SliceCore v) (hr : 0 < r) :
    EM v r
      = (∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, M ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus)
        - ∫ u : sphere (0 : E3) 1,
            ⟪valueOutput v r u, A ((u : E3)) (M ((u : E3)) (valueOutput v r u))⟫_ℝ
              / ((u : E3) 2) ^ 2 ∂σplus := by
  rw [← integral_sub (integrable_inner_M_M hv hr) (integrable_inner_A_M hv hr)]
  simp only [EM]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [inner_sub_right, sub_div]

end KWSingular036P
