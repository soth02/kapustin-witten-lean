import CAngularOperator
import GammaRealization

/-! # Packet 014: the actual angular operator `B` on the accepted physical graph, and the `Hcone` identity

Consumer: `B : KWAngularClosedGraph.G →L[ℝ] KWValueCarrier.ValueL2` for the **corrected** fiber map `bFiber`
(connection index `spatialConnectionIndex j = j.succ`), with no assumed bounded-map parameter, new completion or
surrogate domain.

1. `bLift : ValueL2 × AngularL2 →L[ℝ] ValueL2` is the `L²` class of `u ↦ bFiber u (f u) (g u)` (membership is the
   corrected `bFiber_memLp`).  Representative independence is built in (`bLift` acts on classes; `bL2_congr_ae` spells it
   out), additivity/scalar compatibility are `bL2_add/bL2_smul` (from `bFiber_add/bFiber_smul` a.e.), the representative
   equation is `bLift_represents`, and `bLift_norm_le : ‖bLift (f,g)‖ ≤ bBound * (‖f‖ + ‖g‖)`, proved by the a.e.
   domination `‖bFiber u (f u) (g u)‖ ≤ bBound * (‖f u‖ + ‖g u‖)` against the `L²` class of `‖f‖ + ‖g‖`
   (`Lp.norm_le_mul_norm_of_ae_le_mul`).  The product carries the maximum norm; `2 * bBound` is the operator bound.
   No identification of `Lp × Lp` with `Lp` of a product is used.
2. `B := bLift.comp (J.prod A)` on the accepted closed graph `G`, with the a.e. formula `B_represents` for every
   `g : G` and the actual-core formula `B_jointCurve_represents` on the accepted `jointCurve hv r` (every real `r`),
   via the accepted `valueRep_represents`/`angularRep_represents`; `σplus` unchanged.
3. `Hcone_jointCurve_ae`: on the **same accepted `jointCurve`**, for `r > 0`, the literal
   `KWCConeTransport.Hcone Gamma J B (jointCurve hv) r = Gamma (J (deriv w r) + r⁻¹ • (J (w r) + B (w r)))` is
   `σplus`-a.e. the actual normalized physical operator `u ↦ physOperator v (polarR r u)`, through
   `J_deriv_jointCurve_eq_radialRep`, the accepted representatives, `Gamma_represents`, the pointwise
   `physOperator_polarR` and the literal Clifford square `Γ(u)² = -1`.  `norm_Hcone_jointCurve_sq` is the resulting
   one-radius `L²` norm identity.

Not here: symmetry, form nonnegativity, the reverse graph estimate, an inverse, weighted radial energy transport of the
operator output over all radii, or the original orthogonal output normalization. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularOperator

open MeasureTheory Set Finset Metric Filter
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets KWStaticKWAlgebra
open KWAngularCarrier KWValueCarrier KWValueSmooth KWAngularSmooth
open KWAngularClosedGraph KWAngularJointAdmission KWRegularityImports KWCConeTransport

variable {v : SliceCorrection}

/-! ## 1. The pointwise image of an `L²` pair and its class -/

/-- The pointwise image `u ↦ B₁(u)(f u, g u)` of an `L²` pair `(f, g)`. -/
def bFun (p : ValueL2 × AngularL2) : sphere (0 : E3) 1 → ValueVec :=
  fun u => bFiber (u : E3) (p.1 u) (p.2 u)

theorem bFun_memLp (p : ValueL2 × AngularL2) : MemLp (bFun p) 2 σplus := bFiber_memLp p.1 p.2

/-- The `L²` class of the pointwise image. -/
def bL2 (p : ValueL2 × AngularL2) : ValueL2 := (bFun_memLp p).toLp (bFun p)

/-- **Representative equation**: a.e. on `σplus` the class is the actual fiber formula. -/
theorem bL2_represents (p : ValueL2 × AngularL2) :
    (fun u => bL2 p u) =ᵐ[σplus] fun u => bFiber (u : E3) (p.1 u) (p.2 u) :=
  (bFun_memLp p).coeFn_toLp

/-- **Representative independence**, spelled out: a.e.-equal representatives give the same class. -/
theorem bL2_congr_ae {p q : ValueL2 × AngularL2}
    (h1 : (fun u => p.1 u) =ᵐ[σplus] fun u => q.1 u) (h2 : (fun u => p.2 u) =ᵐ[σplus] fun u => q.2 u) :
    bL2 p = bL2 q := by
  have : p = q := Prod.ext (Lp.ext h1) (Lp.ext h2)
  rw [this]

theorem bL2_add (p q : ValueL2 × AngularL2) : bL2 (p + q) = bL2 p + bL2 q := by
  apply Lp.ext
  have h1 : (fun u => bFiber (u : E3) ((p + q).1 u) ((p + q).2 u)) =ᵐ[σplus]
      fun u => bFiber (u : E3) (p.1 u) (p.2 u) + bFiber (u : E3) (q.1 u) (q.2 u) := by
    filter_upwards [Lp.coeFn_add p.1 q.1, Lp.coeFn_add p.2 q.2] with u hu1 hu2
    simp only [Prod.fst_add, Prod.snd_add, hu1, hu2, Pi.add_apply, bFiber_add]
  have h2 : (fun u => (bL2 p + bL2 q) u) =ᵐ[σplus]
      fun u => bFiber (u : E3) (p.1 u) (p.2 u) + bFiber (u : E3) (q.1 u) (q.2 u) :=
    (Lp.coeFn_add _ _).trans ((bL2_represents p).add (bL2_represents q))
  exact (bL2_represents (p + q)).trans (h1.trans h2.symm)

theorem bL2_smul (c : ℝ) (p : ValueL2 × AngularL2) : bL2 (c • p) = c • bL2 p := by
  apply Lp.ext
  have h1 : (fun u => bFiber (u : E3) ((c • p).1 u) ((c • p).2 u)) =ᵐ[σplus]
      fun u => c • bFiber (u : E3) (p.1 u) (p.2 u) := by
    filter_upwards [Lp.coeFn_smul c p.1, Lp.coeFn_smul c p.2] with u hu1 hu2
    simp only [Prod.smul_fst, Prod.smul_snd, hu1, hu2, Pi.smul_apply, bFiber_smul]
  have h2 : (fun u => (c • bL2 p) u) =ᵐ[σplus] fun u => c • bFiber (u : E3) (p.1 u) (p.2 u) :=
    (Lp.coeFn_smul c _).trans ((bL2_represents p).const_smul c)
  exact (bL2_represents (c • p)).trans (h1.trans h2.symm)

/-! ## 2. The norm bound through the `L²` class of `‖f‖ + ‖g‖` -/

/-- The real `L²` class of `u ↦ ‖f u‖` (auxiliary). -/
def normL2 {E : Type*} [NormedAddCommGroup E] (f : Lp E 2 σplus) : Lp ℝ 2 σplus :=
  (Lp.memLp f).norm.toLp (fun u => ‖f u‖)

theorem normL2_represents {E : Type*} [NormedAddCommGroup E] (f : Lp E 2 σplus) :
    (fun u => normL2 f u) =ᵐ[σplus] fun u => ‖f u‖ :=
  (Lp.memLp f).norm.coeFn_toLp

theorem norm_normL2 {E : Type*} [NormedAddCommGroup E] (f : Lp E 2 σplus) : ‖normL2 f‖ = ‖f‖ := by
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (normL2_represents f), eLpNorm_norm]

/-- **The explicit `L²` bound** `‖bL2 (f, g)‖ ≤ bBound * (‖f‖ + ‖g‖)` (direction: `B` bounded by the slots). -/
theorem bL2_norm_le (p : ValueL2 × AngularL2) : ‖bL2 p‖ ≤ bBound * (‖p.1‖ + ‖p.2‖) := by
  have hdom : ∀ᵐ u ∂σplus, ‖bL2 p u‖ ≤ bBound * ‖(normL2 p.1 + normL2 p.2) u‖ := by
    filter_upwards [bL2_represents p, Lp.coeFn_add (normL2 p.1) (normL2 p.2),
      normL2_represents p.1, normL2_represents p.2] with u h0 h1 h2 h3
    simp only [h0, h1, Pi.add_apply, h2, h3]
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact bFiber_bound_explicit u (p.1 u) (p.2 u)
  calc ‖bL2 p‖ ≤ bBound * ‖normL2 p.1 + normL2 p.2‖ := Lp.norm_le_mul_norm_of_ae_le_mul hdom
    _ ≤ bBound * (‖normL2 p.1‖ + ‖normL2 p.2‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) bBound_nonneg
    _ = bBound * (‖p.1‖ + ‖p.2‖) := by rw [norm_normL2, norm_normL2]

theorem norm_fst_le_prod (p : ValueL2 × AngularL2) : ‖p.1‖ ≤ ‖p‖ := le_max_left _ _
theorem norm_snd_le_prod (p : ValueL2 × AngularL2) : ‖p.2‖ ≤ ‖p‖ := le_max_right _ _

/-- The product (maximum-norm) operator bound `2 * bBound`. -/
theorem bL2_norm_le_prod (p : ValueL2 × AngularL2) : ‖bL2 p‖ ≤ (2 * bBound) * ‖p‖ :=
  calc ‖bL2 p‖ ≤ bBound * (‖p.1‖ + ‖p.2‖) := bL2_norm_le p
    _ ≤ bBound * (‖p‖ + ‖p‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (norm_fst_le_prod p) (norm_snd_le_prod p)) bBound_nonneg
    _ = (2 * bBound) * ‖p‖ := by ring

/-! ## 3. The continuous linear lift -/

/-- The lift as a linear map. -/
def bLiftLin : ValueL2 × AngularL2 →ₗ[ℝ] ValueL2 where
  toFun := bL2
  map_add' := bL2_add
  map_smul' := bL2_smul

/-- **The actual continuous linear lift** `bLift : ValueL2 × AngularL2 →L[ℝ] ValueL2`. -/
def bLift : ValueL2 × AngularL2 →L[ℝ] ValueL2 :=
  LinearMap.mkContinuous bLiftLin (2 * bBound) bL2_norm_le_prod

theorem bLift_apply (p : ValueL2 × AngularL2) : bLift p = bL2 p := rfl

/-- **Representative equation of `bLift`.** -/
theorem bLift_represents (p : ValueL2 × AngularL2) :
    (fun u => bLift p u) =ᵐ[σplus] fun u => bFiber (u : E3) (p.1 u) (p.2 u) :=
  bL2_represents p

theorem bLift_norm_le (f : ValueL2) (g : AngularL2) : ‖bLift (f, g)‖ ≤ bBound * (‖f‖ + ‖g‖) :=
  bL2_norm_le (f, g)

theorem bLift_opNorm_le : ‖bLift‖ ≤ 2 * bBound :=
  LinearMap.mkContinuous_norm_le _ (mul_nonneg (by norm_num) bBound_nonneg) _

/-! ## 4. `B` on the accepted physical graph -/

/-- **The actual angular operator on the accepted closed graph**: `B = bLift ∘ (J, A)`. -/
def B : G →L[ℝ] ValueL2 := bLift.comp (J.prod A)

theorem B_apply (g : G) : B g = bLift (J g, A g) := rfl

/-- **a.e. formula of `B` on every graph element.** -/
theorem B_represents (g : G) :
    (fun u => B g u) =ᵐ[σplus] fun u => bFiber (u : E3) (J g u) (A g u) :=
  bLift_represents (J g, A g)

/-- Forward bound of `B` by the graph components (the direction opposite to `AngularGraphBound`). -/
theorem B_norm_le (g : G) : ‖B g‖ ≤ bBound * (‖J g‖ + ‖A g‖) := bLift_norm_le (J g) (A g)

/-- **Actual-core formula on the accepted joint curve**, every real radius: a.e. the corrected fiber map applied to
the accepted value and angular outputs. -/
theorem B_jointCurve_represents (hv : SliceCore v) (r : ℝ) :
    (fun u => B (jointCurve hv r) u) =ᵐ[σplus]
      fun u => bFiber (u : E3) (valueOutput v r u) (angularOutput v r u) := by
  filter_upwards [B_represents (jointCurve hv r), valueRep_represents hv r, angularRep_represents hv r]
    with u h0 h1 h2
  simp only [h0, J_jointCurve, A_jointCurve, h1, h2]

/-! ## 5. The `Hcone` identity on the same accepted joint curve -/

theorem gammaFiber_neg (n : E3) (x : ValueVec) : gammaFiber n (-x) = -gammaFiber n x := by
  have h := (gammaFiberL n).map_neg x
  exact h

theorem σplus_ae_mem_Splus : ∀ᵐ u ∂σplus, u ∈ Splus := by
  rw [σplus]; exact ae_restrict_mem measurableSet_Splus

/-- **The literal cone operator on the joint curve is a.e. the actual physical operator at positive radius.**
`Hcone Gamma J B (jointCurve hv) r = Gamma (J (deriv w r) + r⁻¹ • (J (w r) + B (w r)))` (with `J(w)/r` kept). -/
theorem Hcone_jointCurve_ae (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    (fun u => Hcone Gamma J B (jointCurve hv) r u) =ᵐ[σplus] fun u => physOperator v (polarR r u) := by
  show (fun u => Gamma (J (deriv (jointCurve hv) r) + r⁻¹ • (J (jointCurve hv r) + B (jointCurve hv r))) u)
    =ᵐ[σplus] fun u => physOperator v (polarR r u)
  have hinner : (fun u => (J (deriv (jointCurve hv) r) + r⁻¹ • (J (jointCurve hv r) + B (jointCurve hv r))) u)
      =ᵐ[σplus] fun u => radialOutput v r u
        + r⁻¹ • (valueOutput v r u + bFiber (u : E3) (valueOutput v r u) (angularOutput v r u)) := by
    rw [J_deriv_jointCurve_eq_radialRep, J_jointCurve]
    filter_upwards [Lp.coeFn_add (radialRep hv r) (r⁻¹ • (valueRep hv r + B (jointCurve hv r))),
      Lp.coeFn_smul r⁻¹ (valueRep hv r + B (jointCurve hv r)),
      Lp.coeFn_add (valueRep hv r) (B (jointCurve hv r)),
      radialRep_represents hv r, valueRep_represents hv r, B_jointCurve_represents hv r] with u e1 e2 e3 e4 e5 e6
    simp only [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, e5, e6]
  set X := J (deriv (jointCurve hv) r) + r⁻¹ • (J (jointCurve hv r) + B (jointCurve hv r)) with hX
  filter_upwards [Gamma_represents X, hinner, σplus_ae_mem_Splus] with u e1 e2 e3
  have e1' : Gamma X u = gammaFiber (u : E3) (X u) := e1
  have e2' : X u = radialOutput v r u
      + r⁻¹ • (valueOutput v r u + bFiber (u : E3) (valueOutput v r u) (angularOutput v r u)) := e2
  show Gamma X u = physOperator v (polarR r u)
  rw [e1', e2', gammaFiber_add, gammaFiber_smul, valueOutput_add_bFiber, gammaFiber_neg,
    gammaFiber_gammaFiber_sphere, neg_neg, physOperator_polarR hv hr u e3]

/-- One-radius `L²` norm identity of the cone operator output against the actual physical operator (`r > 0`).
This is not the weighted radial energy transport over all radii. -/
theorem norm_Hcone_jointCurve_sq (hv : SliceCore v) {r : ℝ} (hr : 0 < r) :
    ‖Hcone Gamma J B (jointCurve hv) r‖ ^ 2 = ∫ u, ‖physOperator v (polarR r u)‖ ^ 2 ∂σplus := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ((Hcone_jointCurve_ae hv hr).mono (fun u hu => ?_))
  simp only [hu, real_inner_self_eq_norm_sq]

end KWAngularOperator

#print axioms KWAngularOperator.bLift
#print axioms KWAngularOperator.bLift_represents
#print axioms KWAngularOperator.bLift_norm_le
#print axioms KWAngularOperator.B
#print axioms KWAngularOperator.B_represents
#print axioms KWAngularOperator.B_jointCurve_represents
#print axioms KWAngularOperator.Hcone_jointCurve_ae
#print axioms KWAngularOperator.norm_Hcone_jointCurve_sq
