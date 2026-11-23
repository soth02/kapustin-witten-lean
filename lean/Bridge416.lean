import Ptd402

/-!
# Job energy-stepc3-pt392-bridge-lean-416 (ENERGY-STEPC3-PT392-BRIDGE-Lean)

* (a) `P7GradE d`: the 083 P9 / 392 T4 y-scaled gradient step with the **Euclidean** gradient norm, written with
  the classical slice partials `hx`, `hw`, `hy` of `hKnot d j` (402 D-2 repair).  Named, not proved.
* (b) `dA_eq`, `dPhi0_eq`: the 352 (a') identification (392 PROOF T1) of `dA` and the `t`-slot of `dPhi` with the
  classical partials of `h = u - m_p` on `{y > 0}`, via the carrier change `qOf : SpatialPoint -> Point`.
* (c) `PT392_of_P7GradE`: `PT392 d` from `P7GradE d` and the named Higgs-slot row `T5Higgs d` (392 PROOF T3+T5),
  through the entrywise sup-norm bound (T6/T7 at constant 1).  `knotSmall083_of_P7GradE` composes it with 402.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3PT392Bridge416

open KWEnergyStepC3S10Lean298 KWEnergyStepC3AK083N361 KWEnergyStepC3SeamSmall379 KWEnergyStepC3PtDiff402
open KWStaticKWAlgebra

abbrev Pt := KWCoordinateLaplacian.Point

/-- Carrier change `SpatialPoint -> Point`. -/
noncomputable def qOf (z : KWA3StaticSlices.SpatialPoint) : Pt := (z 0, z 1, z 2)

/-- Classical partials of `hKnot d j` (slice derivatives on `Point`). -/
def hx (d : KWTargetApproximation.Data) (j : Fin 2) (q : Pt) : ℝ :=
  deriv (KWCoordinateLaplacian.xSlice (hKnot d j) q) q.1
def hw (d : KWTargetApproximation.Data) (j : Fin 2) (q : Pt) : ℝ :=
  deriv (KWCoordinateLaplacian.wSlice (hKnot d j) q) q.2.1
def hy (d : KWTargetApproximation.Data) (j : Fin 2) (q : Pt) : ℝ :=
  deriv (KWCoordinateLaplacian.ySlice (hKnot d j) q) q.2.2

/-- Euclidean gradient norm `|∇h|` from the classical partials. -/
def gradE (d : KWTargetApproximation.Data) (j : Fin 2) (q : Pt) : ℝ :=
  Real.sqrt (hx d j q ^ 2 + hw d j q ^ 2 + hy d j q ^ 2)

/-- **Named Prop P7GradE** (083 P9 = P7 at rho = 1 scaled by `y_Q/4`; 392 PROOF T4), Euclidean norm:
`y_Q |∇h(Q)| ≤ 19 (η + 2dp/a) + 10 R(Q)/|c|` on `{y > 0, R < dp}` under `FBound d j (2dp) η`. -/
def P7GradE (d : KWTargetApproximation.Data) : Prop :=
  0 < d.a → KWMinimumTarget.ScalarData d → ∀ j : Fin 2, ∀ dp η : ℝ, 0 < dp → dp ≤ d.a / 4 → 0 ≤ η →
    η + 2 * dp / d.a ≤ 1 / 2 → FBound d j (2 * dp) η →
      ∀ q : Pt, 0 < q.2.2 → KWEnergyStepC3AK083N361.Rp (KWTargetApproximation.center d j) q < dp →
        q.2.2 * gradE d j q ≤
          19 * (η + 2 * dp / d.a) + 10 * KWEnergyStepC3AK083N361.Rp (KWTargetApproximation.center d j) q / (2 * d.a)

/-- **Named Prop T5Higgs** (392 PROOF T3 + T5 = 083 P4 + P10): on the knot ball, the Higgs slots 1-2 of the
background difference satisfy `y |f - f_c| ≤ 2|h| + 2R/|c| ≤ 2(η + 2dp/a) + dp/a`, entrywise. -/
def T5Higgs (d : KWTargetApproximation.Data) : Prop :=
  0 < d.a → KWMinimumTarget.ScalarData d → ∀ j : Fin 2, ∀ dp η : ℝ, 0 < dp → dp ≤ d.a / 4 → 0 ≤ η →
    η + 2 * dp / d.a ≤ 1 / 2 → FBound d j (2 * dp) η →
      ∀ z ∈ knotBall d j dp, 0 < z 2 → ∀ i : Fin 4, (i = 1 ∨ i = 2) → ∀ k : Fin 3,
        |dPhi d (KWTargetApproximation.center d j) z i k| * z 2 ≤ 2 * (η + 2 * dp / d.a) + dp / d.a

/-! ## (b) the 352 (a') identification -/

theorem hasDerivAt_log_mul_sqrt {A Q : ℝ → ℝ} {A' Q' t : ℝ} (hA : HasDerivAt A A' t)
    (hQ : HasDerivAt Q Q' t) (hA0 : 0 < A t) (hQ0 : 0 < Q t) :
    HasDerivAt (fun s => Real.log (A s * Real.sqrt (Q s))) (A' / A t + Q' / (2 * Q t)) t := by
  have hr : 0 < Real.sqrt (Q t) := Real.sqrt_pos.mpr hQ0
  have hl := (hA.mul (hQ.sqrt hQ0.ne')).log (mul_pos hA0 hr).ne'
  convert hl using 1
  have hsq : Real.sqrt (Q t) ^ 2 = Q t := Real.sq_sqrt hQ0.le
  field_simp
  linear_combination (2 * Q' * A t ^ 2) * hsq

/-- `S_p(q) = (x-p)^2 + w^2 + y^2`. -/
noncomputable def Sq (p : ℝ) (q : Pt) : ℝ := (q.1 - p) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2

theorem Rp_eq (p : ℝ) (q : Pt) : KWEnergyStepC3AK083N361.Rp p q = Real.sqrt (Sq p q) := by
  simp only [KWEnergyStepC3AK083N361.Rp, KWEnergyStepC3AK083N361.zeta, Complex.normSq_mk, Sq]
  congr 1
  ring

theorem Sq_pos (p : ℝ) (q : Pt) (hq0 : 0 < q.2.2) : 0 < Sq p q := by
  unfold Sq; positivity

/-- `m_p = log(2a y R_p)`. -/
def mK (p a : ℝ) (q : Pt) : ℝ := Real.log (2 * a * q.2.2 * Real.sqrt (Sq p q))

theorem hKnot_eq (d : KWTargetApproximation.Data) (j : Fin 2) :
    hKnot d j = fun q => d.scalar q - mK (KWTargetApproximation.center d j) d.a q := by
  funext q
  simp only [hKnot, mK, Rp_eq]

theorem mK_x (p a : ℝ) (q : Pt) (ha : 0 < a) (hq0 : 0 < q.2.2) :
    HasDerivAt (KWCoordinateLaplacian.xSlice (mK p a) q) ((q.1 - p) / Sq p q) q.1 := by
  have hQ : HasDerivAt (fun s : ℝ => (s - p) ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2) (2 * (q.1 - p)) q.1 := by
    have h := (((hasDerivAt_id' q.1).sub_const p).pow 2).add_const (q.2.1 ^ 2) |>.add_const (q.2.2 ^ 2)
    convert h using 1
    norm_num
  have h := hasDerivAt_log_mul_sqrt (hasDerivAt_const q.1 (2 * a * q.2.2)) hQ (by positivity)
    (Sq_pos p (q.1, q.2.1, q.2.2) hq0)
  convert h using 1
  have hS := Sq_pos p q hq0
  simp only [Sq] at hS ⊢
  field_simp
  ring

theorem mK_w (p a : ℝ) (q : Pt) (ha : 0 < a) (hq0 : 0 < q.2.2) :
    HasDerivAt (KWCoordinateLaplacian.wSlice (mK p a) q) (q.2.1 / Sq p q) q.2.1 := by
  have hQ : HasDerivAt (fun s : ℝ => (q.1 - p) ^ 2 + s ^ 2 + q.2.2 ^ 2) (2 * q.2.1) q.2.1 := by
    have h := (((hasDerivAt_id' q.2.1).pow 2).const_add ((q.1 - p) ^ 2)).add_const (q.2.2 ^ 2)
    convert h using 1
    norm_num
  have h := hasDerivAt_log_mul_sqrt (hasDerivAt_const q.2.1 (2 * a * q.2.2)) hQ (by positivity)
    (Sq_pos p (q.1, q.2.1, q.2.2) hq0)
  convert h using 1
  have hS := Sq_pos p q hq0
  simp only [Sq] at hS ⊢
  field_simp
  ring

theorem mK_y (p a : ℝ) (q : Pt) (ha : 0 < a) (hq0 : 0 < q.2.2) :
    HasDerivAt (KWCoordinateLaplacian.ySlice (mK p a) q) (1 / q.2.2 + q.2.2 / Sq p q) q.2.2 := by
  have hQ : HasDerivAt (fun s : ℝ => (q.1 - p) ^ 2 + q.2.1 ^ 2 + s ^ 2) (2 * q.2.2) q.2.2 := by
    have h := ((hasDerivAt_id' q.2.2).pow 2).const_add ((q.1 - p) ^ 2 + q.2.1 ^ 2)
    convert h using 1
    norm_num
  have hA : HasDerivAt (fun s : ℝ => 2 * a * s) (2 * a) q.2.2 := by
    simpa using (hasDerivAt_id' q.2.2).const_mul (2 * a)
  have h := hasDerivAt_log_mul_sqrt hA hQ (by positivity) (Sq_pos p (q.1, q.2.1, q.2.2) hq0)
  convert h using 1
  have hS := Sq_pos p q hq0
  simp only [Sq] at hS ⊢
  field_simp
  ring

theorem scalar_diffAt (d : KWTargetApproximation.Data) (hS : KWMinimumTarget.ScalarSmooth d) (q : Pt)
    (hq0 : 0 < q.2.2) : DifferentiableAt ℝ d.scalar q := by
  have ho : IsOpen KWMinimumTarget.scalarHalfSpace := isOpen_lt continuous_const continuous_snd.snd
  exact (hS.differentiableOn (by simp)).differentiableAt (ho.mem_nhds hq0)

theorem hx_eq (d : KWTargetApproximation.Data) (j : Fin 2) (hS : KWMinimumTarget.ScalarSmooth d)
    (ha : 0 < d.a) (q : Pt) (hq0 : 0 < q.2.2) :
    hx d j q = deriv (KWCoordinateLaplacian.xSlice d.scalar q) q.1 -
      (q.1 - KWTargetApproximation.center d j) / Sq (KWTargetApproximation.center d j) q := by
  have hu : DifferentiableAt ℝ (KWCoordinateLaplacian.xSlice d.scalar q) q.1 :=
    (scalar_diffAt d hS (q.1, q.2.1, q.2.2) hq0).comp q.1
      ((differentiableAt_id).prodMk (differentiableAt_const _))
  have h := hu.hasDerivAt.sub (mK_x (KWTargetApproximation.center d j) d.a q ha hq0)
  unfold hx
  rw [hKnot_eq]
  exact h.deriv

theorem hw_eq (d : KWTargetApproximation.Data) (j : Fin 2) (hS : KWMinimumTarget.ScalarSmooth d)
    (ha : 0 < d.a) (q : Pt) (hq0 : 0 < q.2.2) :
    hw d j q = deriv (KWCoordinateLaplacian.wSlice d.scalar q) q.2.1 -
      q.2.1 / Sq (KWTargetApproximation.center d j) q := by
  have hu : DifferentiableAt ℝ (KWCoordinateLaplacian.wSlice d.scalar q) q.2.1 :=
    (scalar_diffAt d hS (q.1, q.2.1, q.2.2) hq0).comp q.2.1
      ((differentiableAt_const _).prodMk ((differentiableAt_id).prodMk (differentiableAt_const _)))
  have h := hu.hasDerivAt.sub (mK_w (KWTargetApproximation.center d j) d.a q ha hq0)
  unfold hw
  rw [hKnot_eq]
  exact h.deriv

theorem hy_eq (d : KWTargetApproximation.Data) (j : Fin 2) (hS : KWMinimumTarget.ScalarSmooth d)
    (ha : 0 < d.a) (q : Pt) (hq0 : 0 < q.2.2) :
    hy d j q = deriv (KWCoordinateLaplacian.ySlice d.scalar q) q.2.2 -
      (1 / q.2.2 + q.2.2 / Sq (KWTargetApproximation.center d j) q) := by
  have hu : DifferentiableAt ℝ (KWCoordinateLaplacian.ySlice d.scalar q) q.2.2 :=
    (scalar_diffAt d hS (q.1, q.2.1, q.2.2) hq0).comp q.2.2
      ((differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id))
  have h := hu.hasDerivAt.sub (mK_y (KWTargetApproximation.center d j) d.a q ha hq0)
  unfold hy
  rw [hKnot_eq]
  exact h.deriv

theorem knotR_sq (p : ℝ) (z : KWA3StaticSlices.SpatialPoint) :
    KWKnotModel110.knotR p z ^ 2 = Sq p (qOf z) := by
  unfold KWKnotModel110.knotR Sq qOf
  rw [Real.sq_sqrt (by positivity)]

/-- Background gradient in the Lean (4-point, `coordDeriv`) form at `insertTime 0 z`. -/
theorem gradU (d : KWTargetApproximation.Data) (z : KWA3StaticSlices.SpatialPoint) :
    (fun i : Fin 3 => KWStaticKWReconstruction.gradient (KWTargetApproximation.U d) i
        (KWA3StaticSlices.insertTime 0 z)) =
      ![deriv (KWCoordinateLaplacian.xSlice d.scalar (qOf z)) (z 0),
        deriv (KWCoordinateLaplacian.wSlice d.scalar (qOf z)) (z 1),
        deriv (KWCoordinateLaplacian.ySlice d.scalar (qOf z)) (z 2)] := by
  funext i
  fin_cases i
  · exact KWScalarCoordinateBridge.coordDeriv_x d.scalar _
  · exact KWScalarCoordinateBridge.coordDeriv_w d.scalar _
  · exact KWScalarCoordinateBridge.coordDeriv_y d.scalar _

/-- **(b), connection part** (392 PROOF T1 / 352 (a')): on `{y > 0}`, `dA = staticA (∂_x h, ∂_w h, ∂_y h)`. -/
theorem dA_eq (d : KWTargetApproximation.Data) (j : Fin 2) (hS : KWMinimumTarget.ScalarSmooth d)
    (ha : 0 < d.a) (z : KWA3StaticSlices.SpatialPoint) (hz : 0 < z 2) :
    dA d (KWTargetApproximation.center d j) z =
      staticA ![hx d j (qOf z), hw d j (qOf z), hy d j (qOf z)] := by
  have hq : 0 < (qOf z).2.2 := hz
  have hS2 := Sq_pos (KWTargetApproximation.center d j) (qOf z) hq
  have hR := knotR_sq (KWTargetApproximation.center d j) z
  have hg := gradU d z
  rw [hx_eq d j hS ha _ hq, hw_eq d j hS ha _ hq, hy_eq d j hS ha _ hq]
  unfold dA KWA3StaticSlices.staticSliceBackground KWA3StaticSlices.restrictCorrection
    KWTargetApproximation.staticBackground KWStaticKWReconstruction.connection
    KWStaticKWDerivatives.reconstructedA
  simp only [hg]
  funext i k
  fin_cases i <;> fin_cases k <;>
    simp [staticA, KWKnotModel110.knotA, hR, qOf, sub_div] <;> ring

/-- **(b), Higgs `t`-slot** (392 PROOF T1): on `{y > 0}`, `dPhi 0 = (∂_y h, 0, 0)`. -/
theorem dPhi0_eq (d : KWTargetApproximation.Data) (j : Fin 2) (hS : KWMinimumTarget.ScalarSmooth d)
    (ha : 0 < d.a) (z : KWA3StaticSlices.SpatialPoint) (hz : 0 < z 2) :
    dPhi d (KWTargetApproximation.center d j) z 0 = ![hy d j (qOf z), 0, 0] := by
  have hq : 0 < (qOf z).2.2 := hz
  have hR := knotR_sq (KWTargetApproximation.center d j) z
  have hg := gradU d z
  rw [hy_eq d j hS ha _ hq]
  unfold dPhi KWA3StaticSlices.staticSliceBackground KWA3StaticSlices.restrictCorrection
    KWTargetApproximation.staticBackground KWStaticKWReconstruction.higgs
    KWStaticKWDerivatives.reconstructedPhi
  simp only [hg]
  funext k
  fin_cases k <;> simp [staticPhi, KWKnotModel110.knotPhi, hR, qOf, sub_div]

/-- `dPhi` slot 3 vanishes. -/
theorem dPhi3_eq (d : KWTargetApproximation.Data) (p : ℝ) (z : KWA3StaticSlices.SpatialPoint) :
    dPhi d p z 3 = 0 := by
  unfold dPhi KWA3StaticSlices.staticSliceBackground KWA3StaticSlices.restrictCorrection
    KWTargetApproximation.staticBackground KWStaticKWReconstruction.higgs
    KWStaticKWDerivatives.reconstructedPhi
  funext k
  fin_cases k <;> simp [staticPhi, KWKnotModel110.knotPhi]

/-! ## (c) PT392 from P7GradE and T5Higgs -/

theorem Rp_bridge (d : KWTargetApproximation.Data) (j : Fin 2) (z : KWA3StaticSlices.SpatialPoint) :
    KWEnergyStepC3AK083N361.Rp (KWTargetApproximation.center d j) (qOf z) = KWEnergyStepC3S10Lean298.Rp d j z := by
  rw [Rp_eq]
  rfl

theorem abs_le_gradE_x (d : KWTargetApproximation.Data) (j : Fin 2) (q : Pt) : |hx d j q| ≤ gradE d j q :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (hw d j q), sq_nonneg (hy d j q)])
theorem abs_le_gradE_w (d : KWTargetApproximation.Data) (j : Fin 2) (q : Pt) : |hw d j q| ≤ gradE d j q :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (hx d j q), sq_nonneg (hy d j q)])
theorem abs_le_gradE_y (d : KWTargetApproximation.Data) (j : Fin 2) (q : Pt) : |hy d j q| ≤ gradE d j q :=
  Real.abs_le_sqrt (by nlinarith [sq_nonneg (hx d j q), sq_nonneg (hw d j q)])

/-- T6/T7 arithmetic at constant 1 (sup norm): the gradient and Higgs bounds are both below `41η + 187dp/(2a)`. -/
theorem arith_grad (a dp η R : ℝ) (ha : 0 < a) (hdp : 0 < dp) (hη : 0 ≤ η) (hR : R < dp) :
    19 * (η + 2 * dp / a) + 10 * R / (2 * a) ≤ 41 * η + 187 * dp / (2 * a) := by
  have h1 : 10 * R / (2 * a) ≤ 10 * dp / (2 * a) := by
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  have h2 : 19 * (2 * dp / a) + 10 * dp / (2 * a) ≤ 187 * dp / (2 * a) := by
    rw [show 19 * (2 * dp / a) = 76 * dp / (2 * a) by field_simp; ring, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  linarith

theorem arith_higgs (a dp η : ℝ) (ha : 0 < a) (hdp : 0 < dp) (hη : 0 ≤ η) :
    2 * (η + 2 * dp / a) + dp / a ≤ 41 * η + 187 * dp / (2 * a) := by
  have h : 2 * (2 * dp / a) + dp / a ≤ 187 * dp / (2 * a) := by
    rw [show 2 * (2 * dp / a) + dp / a = 10 * dp / (2 * a) by field_simp; ring]
    apply div_le_div_of_nonneg_right _ (by positivity); linarith
  linarith

/-- Sup norm on `Fields × Fields` is bounded by any entrywise bound (T7 at constant 1). -/
theorem norm_pair_le (A P : Fields) (B : ℝ) (hB : 0 ≤ B) (hA : ∀ i k, |A i k| ≤ B) (hP : ∀ i k, |P i k| ≤ B) :
    ‖((A, P) : Fields × Fields)‖ ≤ B := by
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg hB).mpr fun i => (pi_norm_le_iff_of_nonneg hB).mpr fun k => ?_
    rw [Real.norm_eq_abs]; exact hA i k
  · refine (pi_norm_le_iff_of_nonneg hB).mpr fun i => (pi_norm_le_iff_of_nonneg hB).mpr fun k => ?_
    rw [Real.norm_eq_abs]; exact hP i k

/-- **(c)** `PT392 d` from the named `P7GradE d` (Euclidean) and the named Higgs row `T5Higgs d`. -/
theorem PT392_of_P7GradE (d : KWTargetApproximation.Data) (h7 : P7GradE d) (h5 : T5Higgs d) : PT392 d := by
  intro ha hSD j dp η hdp hdp4 hη hsum hFB z hzB hz
  have hq : 0 < (qOf z).2.2 := hz
  have hR : KWEnergyStepC3AK083N361.Rp (KWTargetApproximation.center d j) (qOf z) < dp := by
    rw [Rp_bridge]; exact hzB
  have hG := h7 ha hSD j dp η hdp hdp4 hη hsum hFB (qOf z) hq hR
  have hGb : z 2 * gradE d j (qOf z) ≤ 41 * η + 187 * dp / (2 * d.a) :=
    le_trans hG (arith_grad d.a dp η _ ha hdp hη hR)
  set om := 41 * η + 187 * dp / (2 * d.a) with hom
  have hom0 : 0 ≤ om := by positivity
  have hgrad : ∀ x : ℝ, |x| ≤ gradE d j (qOf z) → |x| ≤ om / z 2 := by
    intro x hx
    rw [le_div_iff₀ hz]
    nlinarith
  rw [← le_div_iff₀ hz]
  apply norm_pair_le _ _ _ (div_nonneg hom0 hz.le)
  · intro i k
    rw [dA_eq d j hSD.1 ha z hz]
    fin_cases i <;> fin_cases k <;>
      simp [staticA, div_nonneg hom0 hz.le, hgrad _ (abs_le_gradE_x d j (qOf z)),
        hgrad _ (abs_le_gradE_w d j (qOf z))]
  · intro i k
    fin_cases i
    · show |dPhi d (KWTargetApproximation.center d j) z 0 k| ≤ om / z 2
      rw [dPhi0_eq d j hSD.1 ha z hz]
      fin_cases k <;> simp [div_nonneg hom0 hz.le, hgrad _ (abs_le_gradE_y d j (qOf z))]
    · have h := h5 ha hSD j dp η hdp hdp4 hη hsum hFB z hzB hz 1 (Or.inl rfl) k
      rw [le_div_iff₀ hz]; exact le_trans h (arith_higgs d.a dp η ha hdp hη)
    · have h := h5 ha hSD j dp η hdp hdp4 hη hsum hFB z hzB hz 2 (Or.inr rfl) k
      rw [le_div_iff₀ hz]; exact le_trans h (arith_higgs d.a dp η ha hdp hη)
    · show |dPhi d (KWTargetApproximation.center d j) z 3 k| ≤ om / z 2
      rw [dPhi3_eq]; simp [div_nonneg hom0 hz.le]

/-- **Consumer composition**: `KnotSmall083 d` from `P7GradE d`, `T5Higgs d` and `KnotOutMeas` at both centers. -/
theorem knotSmall083_of_P7GradE (d : KWTargetApproximation.Data) (h7 : P7GradE d) (h5 : T5Higgs d)
    (hM : ∀ j : Fin 2, KnotOutMeas (KWTargetApproximation.center d j)) : KnotSmall083 d :=
  knotSmall083_of_PT392 d (PT392_of_P7GradE d h7 h5) hM

end KWEnergyStepC3PT392Bridge416
