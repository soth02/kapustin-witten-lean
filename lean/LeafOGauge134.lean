/-
compact-leaf-o2-gauge-lean-134: proof of the frozen `KWLeafO112.LeafO2Statement` (gauge transfer, 112
LeafOStatement.lean:78-87) and `leafO : LeafO1Statement ∧ LeafO2Statement` with the accepted 128 `leafO1`.
Complex C^24 fields are pairs of real `SliceCorrection` fields (112 header); `rotT` is real.
Mechanism: pointwise, for every `t > 0`,
  `|D(R w)|² + |R w / y|² ≤ (1+t)(|Dw|² + |w/y|²) + (1+1/t) |∇θ|² |w|²`
(rotation identity + AM-GM on the cross term), integrate, optimise `t` (no L² Minkowski needed);
the reverse inequality is the same bound for `-θ` applied to `gaugeInv θ w`.
-/
import LeafODiv128

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
namespace KWLeafO134

open MeasureTheory Set Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceEnergy KWA3SliceMeasure KWLeafO112
open scoped ContDiff

/-! ## Scalar algebra -/

theorem amgm (t x y : ℝ) (ht : 0 < t) : 2 * x * y ≤ t * x ^ 2 + 1 / t * y ^ 2 := by
  have h := div_nonneg (sq_nonneg (t * x - y)) ht.le
  have e : (t * x - y) ^ 2 / t = t * x ^ 2 - 2 * x * y + 1 / t * y ^ 2 := by
    field_simp; ring
  linarith

theorem blk (c s θ p0 p1 p2 u1 u2 t : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) (ht : 0 < t) :
    p0 ^ 2 + (c * p1 + s * p2 + θ * (-s * u1 + c * u2)) ^ 2
        + (-s * p1 + c * p2 + θ * (-c * u1 - s * u2)) ^ 2
      ≤ (1 + t) * (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) + (1 + 1 / t) * (θ ^ 2 * (u1 ^ 2 + u2 ^ 2)) := by
  have e : p0 ^ 2 + (c * p1 + s * p2 + θ * (-s * u1 + c * u2)) ^ 2
        + (-s * p1 + c * p2 + θ * (-c * u1 - s * u2)) ^ 2
      = p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + (2 * p1 * (θ * u2) + 2 * p2 * (-(θ * u1))) + θ ^ 2 * (u1 ^ 2 + u2 ^ 2) := by
    linear_combination (p1 ^ 2 + p2 ^ 2 + 2 * θ * (p1 * u2 - p2 * u1) + θ ^ 2 * (u1 ^ 2 + u2 ^ 2)) * hcs
  have h1 := amgm t p1 (θ * u2) ht
  have h2 := amgm t p2 (-(θ * u1)) ht
  have h3 : 0 ≤ t * p0 ^ 2 := mul_nonneg ht.le (sq_nonneg p0)
  rw [e]
  have e2 : (1 + t) * (p0 ^ 2 + p1 ^ 2 + p2 ^ 2) + (1 + 1 / t) * (θ ^ 2 * (u1 ^ 2 + u2 ^ 2))
      = p0 ^ 2 + p1 ^ 2 + p2 ^ 2 + t * p0 ^ 2 + (t * p1 ^ 2 + 1 / t * (θ * u2) ^ 2)
        + (t * p2 ^ 2 + 1 / t * (-(θ * u1)) ^ 2) + θ ^ 2 * (u1 ^ 2 + u2 ^ 2) := by ring
  rw [e2]; linarith

theorem hardy (c s u0 u1 u2 y : ℝ) (hcs : c ^ 2 + s ^ 2 = 1) :
    (u0 / y) ^ 2 + ((c * u1 + s * u2) / y) ^ 2 + ((-s * u1 + c * u2) / y) ^ 2
      = (u0 / y) ^ 2 + (u1 / y) ^ 2 + (u2 / y) ^ 2 := by
  have e : (c * u1 + s * u2) ^ 2 + (-s * u1 + c * u2) ^ 2 = u1 ^ 2 + u2 ^ 2 := by
    linear_combination (u1 ^ 2 + u2 ^ 2) * hcs
  calc (u0 / y) ^ 2 + ((c * u1 + s * u2) / y) ^ 2 + ((-s * u1 + c * u2) / y) ^ 2
      = (u0 ^ 2 + ((c * u1 + s * u2) ^ 2 + (-s * u1 + c * u2) ^ 2)) / y ^ 2 := by ring
    _ = (u0 ^ 2 + (u1 ^ 2 + u2 ^ 2)) / y ^ 2 := by rw [e]
    _ = _ := by ring

/-- Optimising the free AM-GM weight `t`. -/
theorem opt_t (F' a b K : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (h : ∀ t : ℝ, 0 < t → F' ≤ (1 + t) * a ^ 2 + (1 + 1 / t) * K ^ 2 * b ^ 2) :
    F' ≤ (a + K * b) ^ 2 := by
  have hm : 0 ≤ K * b := mul_nonneg hK hb
  have key : ∀ ε : ℝ, 0 < ε → F' ≤ (a + K * b) ^ 2 + ε * (a + K * b) := by
    intro ε hε
    have ht : 0 < (K * b + ε) / (a + ε) := by positivity
    have h1 := h _ ht
    have e1 : (K * b + ε) / (a + ε) * a ^ 2 ≤ (K * b + ε) * a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg (add_nonneg hm hε.le) ha) hε.le]
    have e2 : 1 / ((K * b + ε) / (a + ε)) * (K * b) ^ 2 ≤ K * b * (a + ε) := by
      rw [one_div_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (mul_nonneg hm (add_nonneg ha hε.le)) hε.le]
    have e3 : (1 + (K * b + ε) / (a + ε)) * a ^ 2 + (1 + 1 / ((K * b + ε) / (a + ε))) * K ^ 2 * b ^ 2
        = a ^ 2 + (K * b) ^ 2 + (K * b + ε) / (a + ε) * a ^ 2
          + 1 / ((K * b + ε) / (a + ε)) * (K * b) ^ 2 := by ring
    nlinarith [e1, e2, e3, h1]
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hε : 0 < δ / (a + K * b + 1) := by positivity
  have h1 := key _ hε
  have h2 : δ / (a + K * b + 1) * (a + K * b) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  linarith

/-! ## The rotation -/

theorem rotT0 (t : ℝ) (u : Fin 3 → ℝ) : rotT t u 0 = u 0 := rfl
theorem rotT1 (t : ℝ) (u : Fin 3 → ℝ) : rotT t u 1 = Real.cos t * u 1 + Real.sin t * u 2 := rfl
theorem rotT2 (t : ℝ) (u : Fin 3 → ℝ) : rotT t u 2 = -Real.sin t * u 1 + Real.cos t * u 2 := rfl

theorem cs (t : ℝ) : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t

theorem rotT_zero (t : ℝ) : rotT t 0 = 0 := by
  funext k; fin_cases k <;> simp [rotT]

theorem rotT_neg (t : ℝ) (u : Fin 3 → ℝ) : rotT (-t) (rotT t u) = u := by
  funext k
  fin_cases k
  · rfl
  · show Real.cos (-t) * (Real.cos t * u 1 + Real.sin t * u 2)
        + Real.sin (-t) * (-Real.sin t * u 1 + Real.cos t * u 2) = u 1
    rw [Real.cos_neg, Real.sin_neg]; linear_combination u 1 * cs t
  · show -Real.sin (-t) * (Real.cos t * u 1 + Real.sin t * u 2)
        + Real.cos (-t) * (-Real.sin t * u 1 + Real.cos t * u 2) = u 2
    rw [Real.cos_neg, Real.sin_neg]; linear_combination u 2 * cs t

theorem rotT_sq (t : ℝ) (u : Fin 3 → ℝ) : ∑ k : Fin 3, (rotT t u k) ^ 2 = ∑ k : Fin 3, (u k) ^ 2 := by
  simp only [Fin.sum_univ_three, rotT0, rotT1, rotT2]
  linear_combination (u 1 ^ 2 + u 2 ^ 2) * cs t

/-! ## Coordinate derivatives of the rotated components -/

theorem dRot1 (θ F1 F2 : SpatialPoint → ℝ) (hθ : Differentiable ℝ θ) (h1 : Differentiable ℝ F1)
    (h2 : Differentiable ℝ F2) (z : SpatialPoint) (a : Fin 3) :
    spatialCoordDeriv (fun q => Real.cos (θ q) * F1 q + Real.sin (θ q) * F2 q) z a
      = Real.cos (θ z) * spatialCoordDeriv F1 z a + Real.sin (θ z) * spatialCoordDeriv F2 z a
        + spatialCoordDeriv θ z a * (-Real.sin (θ z) * F1 z + Real.cos (θ z) * F2 z) := by
  have hu : Function.update z a (z a) = z := Function.update_eq_self a z
  have H := ((KWLeafO128.line_hd θ hθ z a).cos.mul (KWLeafO128.line_hd F1 h1 z a)).add
    ((KWLeafO128.line_hd θ hθ z a).sin.mul (KWLeafO128.line_hd F2 h2 z a))
  rw [hu] at H
  calc spatialCoordDeriv (fun q => Real.cos (θ q) * F1 q + Real.sin (θ q) * F2 q) z a = _ := H.deriv
    _ = _ := by ring

theorem dRot2 (θ F1 F2 : SpatialPoint → ℝ) (hθ : Differentiable ℝ θ) (h1 : Differentiable ℝ F1)
    (h2 : Differentiable ℝ F2) (z : SpatialPoint) (a : Fin 3) :
    spatialCoordDeriv (fun q => -Real.sin (θ q) * F1 q + Real.cos (θ q) * F2 q) z a
      = -Real.sin (θ z) * spatialCoordDeriv F1 z a + Real.cos (θ z) * spatialCoordDeriv F2 z a
        + spatialCoordDeriv θ z a * (-Real.cos (θ z) * F1 z - Real.sin (θ z) * F2 z) := by
  have hu : Function.update z a (z a) = z := Function.update_eq_self a z
  have H := ((KWLeafO128.line_hd θ hθ z a).sin.neg.mul (KWLeafO128.line_hd F1 h1 z a)).add
    ((KWLeafO128.line_hd θ hθ z a).cos.mul (KWLeafO128.line_hd F2 h2 z a))
  rw [hu] at H
  calc spatialCoordDeriv (fun q => -Real.sin (θ q) * F1 q + Real.cos (θ q) * F2 q) z a = _ := H.deriv
    _ = _ := by ring

/-! ## Pointwise field bound -/

theorem field_bound (θ : SpatialPoint → ℝ) (A : SliceField) (hθ : Differentiable ℝ θ)
    (hA : ∀ i k, Differentiable ℝ (fun q => A q i k)) (z : SpatialPoint) (t : ℝ) (ht : 0 < t) :
    fieldSpatialDensity (fun q i => rotT (θ q) (A q i)) z
      ≤ (1 + t) * fieldSpatialDensity A z
        + (1 + 1 / t) * ((∑ a : Fin 3, (spatialCoordDeriv θ z a) ^ 2) * ∑ i : Fin 4, ∑ k : Fin 3, (A z i k) ^ 2) := by
  have per : ∀ i : Fin 4,
      (∑ k : Fin 3, ((∑ a : Fin 3, (spatialCoordDeriv (fun q => rotT (θ q) (A q i) k) z a) ^ 2)
          + (rotT (θ z) (A z i) k / z 2) ^ 2))
        ≤ (1 + t) * (∑ k : Fin 3, ((∑ a : Fin 3, (spatialCoordDeriv (fun q => A q i k) z a) ^ 2)
          + (A z i k / z 2) ^ 2))
          + (1 + 1 / t) * ((∑ a : Fin 3, (spatialCoordDeriv θ z a) ^ 2) * ∑ k : Fin 3, (A z i k) ^ 2) := by
    intro i
    simp only [Fin.sum_univ_three, rotT0, rotT1, rotT2]
    rw [dRot1 θ (fun q => A q i 1) (fun q => A q i 2) hθ (hA i 1) (hA i 2) z 0,
      dRot1 θ (fun q => A q i 1) (fun q => A q i 2) hθ (hA i 1) (hA i 2) z 1,
      dRot1 θ (fun q => A q i 1) (fun q => A q i 2) hθ (hA i 1) (hA i 2) z 2,
      dRot2 θ (fun q => A q i 1) (fun q => A q i 2) hθ (hA i 1) (hA i 2) z 0,
      dRot2 θ (fun q => A q i 1) (fun q => A q i 2) hθ (hA i 1) (hA i 2) z 1,
      dRot2 θ (fun q => A q i 1) (fun q => A q i 2) hθ (hA i 1) (hA i 2) z 2]
    have hcs := cs (θ z)
    have b0 := blk (Real.cos (θ z)) (Real.sin (θ z)) (spatialCoordDeriv θ z 0)
      (spatialCoordDeriv (fun q => A q i 0) z 0) (spatialCoordDeriv (fun q => A q i 1) z 0)
      (spatialCoordDeriv (fun q => A q i 2) z 0) (A z i 1) (A z i 2) t hcs ht
    have b1 := blk (Real.cos (θ z)) (Real.sin (θ z)) (spatialCoordDeriv θ z 1)
      (spatialCoordDeriv (fun q => A q i 0) z 1) (spatialCoordDeriv (fun q => A q i 1) z 1)
      (spatialCoordDeriv (fun q => A q i 2) z 1) (A z i 1) (A z i 2) t hcs ht
    have b2 := blk (Real.cos (θ z)) (Real.sin (θ z)) (spatialCoordDeriv θ z 2)
      (spatialCoordDeriv (fun q => A q i 0) z 2) (spatialCoordDeriv (fun q => A q i 1) z 2)
      (spatialCoordDeriv (fun q => A q i 2) z 2) (A z i 1) (A z i 2) t hcs ht
    have hh := hardy (Real.cos (θ z)) (Real.sin (θ z)) (A z i 0) (A z i 1) (A z i 2) (z 2) hcs
    have n0 := mul_nonneg ht.le (sq_nonneg (A z i 0 / z 2))
    have n1 := mul_nonneg ht.le (sq_nonneg (A z i 1 / z 2))
    have n2 := mul_nonneg ht.le (sq_nonneg (A z i 2 / z 2))
    have n3 : 0 ≤ (1 + 1 / t) * ((spatialCoordDeriv θ z 0 ^ 2 + spatialCoordDeriv θ z 1 ^ 2
        + spatialCoordDeriv θ z 2 ^ 2) * A z i 0 ^ 2) := by positivity
    linarith
  unfold fieldSpatialDensity
  calc _ ≤ ∑ i : Fin 4, ((1 + t) * (∑ k : Fin 3, ((∑ a : Fin 3, (spatialCoordDeriv (fun q => A q i k) z a) ^ 2)
          + (A z i k / z 2) ^ 2))
          + (1 + 1 / t) * ((∑ a : Fin 3, (spatialCoordDeriv θ z a) ^ 2) * ∑ k : Fin 3, (A z i k) ^ 2)) :=
        Finset.sum_le_sum fun i _ => per i
    _ = _ := by simp only [Finset.sum_add_distrib, Finset.mul_sum, mul_add]

/-! ## Slope bound from the operator norm -/

theorem grad_sq_le (θ : SpatialPoint → ℝ) (hθ : Differentiable ℝ θ) (z : SpatialPoint) :
    ∑ a : Fin 3, (spatialCoordDeriv θ z a) ^ 2 ≤ ‖fderiv ℝ θ z‖ ^ 2 := by
  simp only [KWLeafO117.sD_eq_fderiv θ hθ]
  set φ := fderiv ℝ θ z
  let v : Fin 3 → ℝ := fun a => if 0 ≤ φ (Pi.single a 1) then 1 else -1
  have hv : ‖v‖ ≤ 1 := by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun a => ?_
    simp only [v]; split_ifs <;> simp
  have hdec : v = ∑ a : Fin 3, v a • (Pi.single a (1 : ℝ) : Fin 3 → ℝ) := by
    funext j; simp [Finset.sum_apply, Pi.single_apply]
  have hsum : φ v = ∑ a : Fin 3, |φ (Pi.single a 1)| := by
    rw [hdec, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul, smul_eq_mul]
    simp only [v]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (not_le.mp h)]; ring
  have hle : φ v ≤ ‖φ‖ :=
    calc φ v ≤ ‖φ v‖ := Real.le_norm_self _
      _ ≤ ‖φ‖ * ‖v‖ := φ.le_opNorm v
      _ ≤ ‖φ‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
      _ = ‖φ‖ := mul_one _
  rw [hsum] at hle
  simp only [Fin.sum_univ_three] at hle ⊢
  have a0 := abs_nonneg (φ (Pi.single 0 1))
  have a1 := abs_nonneg (φ (Pi.single 1 1))
  have a2 := abs_nonneg (φ (Pi.single 2 1))
  have hsq : (|φ (Pi.single 0 1)| + |φ (Pi.single 1 1)| + |φ (Pi.single 2 1)|) ^ 2 ≤ ‖φ‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hle 2
  nlinarith [sq_abs (φ (Pi.single 0 1)), sq_abs (φ (Pi.single 1 1)), sq_abs (φ (Pi.single 2 1)),
    mul_nonneg a0 a1, mul_nonneg a0 a2, mul_nonneg a1 a2]

/-! ## Components, integrability, support -/

theorem comp1 (w : SliceCorrection) (hw : SliceCore w) (i : Fin 4) (k : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => w.1 q i k) :=
  (contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ (Fin 3 → ℝ) i).comp (contDiff_fst.comp hw.1))
theorem comp2 (w : SliceCorrection) (hw : SliceCore w) (i : Fin 4) (k : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => w.2 q i k) :=
  (contDiff_apply ℝ ℝ k).comp ((contDiff_apply ℝ (Fin 3 → ℝ) i).comp (contDiff_snd.comp hw.1))

theorem vD_nonneg (w : SliceCorrection) (z : SpatialPoint) : 0 ≤ valueDensity w z := by
  unfold valueDensity; positivity

theorem vD_zero (w : SliceCorrection) (z : SpatialPoint) (h0 : sliceValue w z = 0) : valueDensity w z = 0 := by
  have e1 : w.1 z = 0 := congrArg Prod.fst h0
  have e2 : w.2 z = 0 := congrArg Prod.snd h0
  simp [valueDensity, e1, e2]

theorem vD_int (w : SliceCorrection) (hw : SliceCore w) : Integrable (valueDensity w) spatialMeasure := by
  have hc : Continuous (valueDensity w) := by
    show Continuous (fun z => ∑ i : Fin 4, ∑ k : Fin 3, ((w.1 z i k) ^ 2 + (w.2 z i k) ^ 2))
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun k _ =>
      ((comp1 w hw i k).continuous.pow 2).add ((comp2 w hw i k).continuous.pow 2)
  have hs : HasCompactSupport (valueDensity w) := by
    refine hw.2.1.mono ?_
    refine Function.support_subset_iff'.2 fun z hz => vD_zero w z (Function.nmem_support.mp hz)
  unfold spatialMeasure
  exact (hc.integrable_of_hasCompactSupport hs).restrict

theorem gauge_supp (θ : SpatialPoint → ℝ) (w : SliceCorrection) :
    Function.support (sliceValue (gaugeInv θ w)) ⊆ Function.support (sliceValue w) := by
  refine Function.support_subset_iff'.2 fun z hz => ?_
  have h0 : sliceValue w z = 0 := Function.nmem_support.mp hz
  have e1 : w.1 z = 0 := congrArg Prod.fst h0
  have e2 : w.2 z = 0 := congrArg Prod.snd h0
  show ((fun i => rotT (θ z) (w.1 z i)), (fun i => rotT (θ z) (w.2 z i))) = 0
  rw [e1, e2]
  refine Prod.ext ?_ ?_ <;> funext i <;> simp [rotT_zero]

theorem gauge_core (θ : SpatialPoint → ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (w : SliceCorrection)
    (hw : SliceCore w) : SliceCore (gaugeInv θ w) := by
  have hθ' : ContDiff ℝ (∞ : WithTop ℕ∞) θ := hθ
  have hc : ∀ (F : SpatialPoint → Fin 4 → Fin 3 → ℝ), (∀ i k, ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => F q i k)) →
      ContDiff ℝ (∞ : WithTop ℕ∞) (fun q => fun i => rotT (θ q) (F q i)) := by
    intro F hF
    refine contDiff_pi.2 fun i => contDiff_pi.2 fun k => ?_
    fin_cases k
    · exact hF i 0
    · exact ((Real.contDiff_cos.comp hθ').mul (hF i 1)).add ((Real.contDiff_sin.comp hθ').mul (hF i 2))
    · exact ((Real.contDiff_sin.comp hθ').neg.mul (hF i 1)).add ((Real.contDiff_cos.comp hθ').mul (hF i 2))
  refine ⟨(hc w.1 (comp1 w hw)).prodMk (hc w.2 (comp2 w hw)), hw.2.1.mono (gauge_supp θ w),
    (closure_mono (gauge_supp θ w)).trans hw.2.2⟩

theorem gauge_neg (θ : SpatialPoint → ℝ) (w : SliceCorrection) :
    gaugeInv (fun z => -θ z) (gaugeInv θ w) = w :=
  Prod.ext (funext fun z => funext fun i => rotT_neg (θ z) (w.1 z i))
    (funext fun z => funext fun i => rotT_neg (θ z) (w.2 z i))

theorem gauge_vD (θ : SpatialPoint → ℝ) (w : SliceCorrection) :
    valueDensity (gaugeInv θ w) = valueDensity w := by
  funext z
  simp only [valueDensity, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => rotT_sq (θ z) (w.1 z i))
    (Finset.sum_congr rfl fun i _ => rotT_sq (θ z) (w.2 z i))

/-! ## Pointwise and integrated one-sided transfer -/

theorem pt_L (θ : SpatialPoint → ℝ) (L : ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (w : SliceCorrection)
    (hw : SliceCore w) (hL : ∀ z ∈ tsupport (sliceValue w), ‖fderiv ℝ θ z‖ ≤ L) (t : ℝ) (ht : 0 < t)
    (z : SpatialPoint) :
    spatialDensity (gaugeInv θ w) z ≤ (1 + t) * spatialDensity w z + (1 + 1 / t) * (L ^ 2 * valueDensity w z) := by
  have hθd : Differentiable ℝ θ := hθ.differentiable (by simp)
  have h1 := field_bound θ w.1 hθd (fun i k => (comp1 w hw i k).differentiable (by simp)) z t ht
  have h2 := field_bound θ w.2 hθd (fun i k => (comp2 w hw i k).differentiable (by simp)) z t ht
  have hv : valueDensity w z = ∑ i : Fin 4, ∑ k : Fin 3, (w.1 z i k) ^ 2 + ∑ i : Fin 4, ∑ k : Fin 3, (w.2 z i k) ^ 2 := by
    simp only [valueDensity, Finset.sum_add_distrib]
  have key : (∑ a : Fin 3, (spatialCoordDeriv θ z a) ^ 2) * valueDensity w z ≤ L ^ 2 * valueDensity w z := by
    by_cases hz : z ∈ tsupport (sliceValue w)
    · exact mul_le_mul_of_nonneg_right ((grad_sq_le θ hθd z).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hL z hz) 2)) (vD_nonneg w z)
    · rw [vD_zero w z (image_eq_zero_of_nmem_tsupport hz)]; simp
  have hp : 0 < 1 + 1 / t := by positivity
  have k2 := mul_le_mul_of_nonneg_left key hp.le
  show fieldSpatialDensity (fun q i => rotT (θ q) (w.1 q i)) z
      + fieldSpatialDensity (fun q i => rotT (θ q) (w.2 q i)) z ≤ _
  unfold spatialDensity
  rw [hv] at k2 ⊢
  nlinarith [h1, h2, k2]

theorem one_sided (θ : SpatialPoint → ℝ) (L : ℝ) (hθ : ContDiff ℝ (⊤ : ℕ∞) θ) (w : SliceCorrection)
    (hw : SliceCore w) (hL : ∀ z ∈ tsupport (sliceValue w), ‖fderiv ℝ θ z‖ ≤ L) :
    Real.sqrt (∫ z, spatialDensity (gaugeInv θ w) z ∂spatialMeasure)
      ≤ Real.sqrt (∫ z, spatialDensity w z ∂spatialMeasure)
        + L * Real.sqrt (∫ z, valueDensity w z ∂spatialMeasure) := by
  have hF : 0 ≤ ∫ z, spatialDensity w z ∂spatialMeasure := integral_nonneg (spatialDensity_nonneg w)
  have hG : 0 ≤ ∫ z, valueDensity w z ∂spatialMeasure := integral_nonneg (vD_nonneg w)
  have hSi := KWPhysConeEnergy.spatialDensity_integrable hw
  have hVi := vD_int w hw
  have hbound : ∀ t : ℝ, 0 < t → (∫ z, spatialDensity (gaugeInv θ w) z ∂spatialMeasure)
      ≤ (1 + t) * (Real.sqrt (∫ z, spatialDensity w z ∂spatialMeasure)) ^ 2
        + (1 + 1 / t) * |L| ^ 2 * (Real.sqrt (∫ z, valueDensity w z ∂spatialMeasure)) ^ 2 := by
    intro t ht
    rw [Real.sq_sqrt hF, Real.sq_sqrt hG, sq_abs]
    have hi : Integrable (fun z => (1 + t) * spatialDensity w z + (1 + 1 / t) * (L ^ 2 * valueDensity w z))
        spatialMeasure := (hSi.const_mul _).add ((hVi.const_mul _).const_mul _)
    calc (∫ z, spatialDensity (gaugeInv θ w) z ∂spatialMeasure)
        ≤ ∫ z, ((1 + t) * spatialDensity w z + (1 + 1 / t) * (L ^ 2 * valueDensity w z)) ∂spatialMeasure :=
          integral_mono_of_nonneg (Eventually.of_forall fun z => spatialDensity_nonneg _ z) hi
            (Eventually.of_forall fun z => pt_L θ L hθ w hw hL t ht z)
      _ = _ := by
          rw [integral_add (hSi.const_mul _) ((hVi.const_mul _).const_mul _), integral_const_mul,
            integral_const_mul, integral_const_mul]
          ring
  have hmain := opt_t _ _ _ |L| (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (abs_nonneg L) hbound
  have hsq := Real.sqrt_le_sqrt hmain
  rw [Real.sqrt_sq (by positivity)] at hsq
  rcases le_or_lt 0 L with hL0 | hL0
  · rwa [abs_of_nonneg hL0] at hsq
  · have hz : ∀ z, valueDensity w z = 0 := fun z =>
      vD_zero w z (image_eq_zero_of_nmem_tsupport fun hz => absurd ((norm_nonneg _).trans (hL z hz)) (not_le.mpr hL0))
    have hG0 : (∫ z, valueDensity w z ∂spatialMeasure) = 0 := by simp [hz]
    simp only [hG0, Real.sqrt_zero, mul_zero, add_zero] at hsq ⊢
    exact hsq

/-! ## Leaf O -/

/-- (O2) the frozen 112 statement, proved. -/
theorem leafO2 : LeafO2Statement := by
  intro θ L hθ w hw hL
  refine ⟨?_, one_sided θ L hθ w hw hL⟩
  have hθn : ContDiff ℝ (⊤ : ℕ∞) (fun z => -θ z) := hθ.neg
  have hLn : ∀ z ∈ tsupport (sliceValue (gaugeInv θ w)), ‖fderiv ℝ (fun z => -θ z) z‖ ≤ L := by
    intro z hz
    rw [fderiv_neg, norm_neg]
    exact hL z (closure_mono (gauge_supp θ w) hz)
  have h := one_sided (fun z => -θ z) L hθn (gaugeInv θ w) (gauge_core θ hθ w hw) hLn
  rwa [gauge_neg, gauge_vD] at h

/-- Leaf O, both halves: (O1) from the accepted 128 lib, (O2) above. -/
theorem leafO : LeafO1Statement ∧ LeafO2Statement := ⟨KWLeafO128.leafO1, leafO2⟩

end KWLeafO134

set_option pp.all true in
#check @KWLeafO134.leafO2
set_option pp.all true in
#check @KWLeafO134.leafO
set_option pp.all true in
#print KWLeafO112.LeafO2Statement
