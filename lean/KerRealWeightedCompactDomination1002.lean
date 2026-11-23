import KerRealKernelHeight999
import KerRealStep5RowA6S2Weight776
import Mathlib.Analysis.SpecialFunctions.Pow.Real
set_option autoImplicit false
noncomputable section
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation MeasureTheory Set
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace KerRealWeightedCompactDomination1002
abbrev Four908 := KerRealKernelHeight999.Four908
noncomputable abbrev coeff908 := KerRealKernelHeight999.coeff908
noncomputable abbrev hardy908 := KerRealKernelHeight999.hardy908
noncomputable abbrev loIntegrand908 := KerRealKernelHeight999.loIntegrand908

/-- Both strand radii are bounded on the compact cylinder `K × (0,Y]`. -/
theorem radius_compact_bound1002 (a : ℝ) (K : Set (Fin 2 → ℝ)) (hK : IsCompact K) (Y : ℝ) :
    ∃ Q : ℝ, 0 < Q ∧ ∀ q ∈ K, ∀ s : ℝ, 0 < s → s ≤ Y →
      strandRadius a ![q 0,q 1,s] * strandRadius (-a) ![q 0,q 1,s] ≤ Q := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (f := fun q : Fin 2 → ℝ => q) continuousOn_id
  refine ⟨3 * B ^ 2 + 2 * a ^ 2 + Y ^ 2 + 1, by positivity, ?_⟩
  intro q hq s hs hsY
  have h0 : |q 0| ≤ B := by
    have := (norm_le_pi_norm q 0).trans (hB q hq)
    rwa [Real.norm_eq_abs] at this
  have h1 : |q 1| ≤ B := by
    have := (norm_le_pi_norm q 1).trans (hB q hq)
    rwa [Real.norm_eq_abs] at this
  have hq0 : q 0 ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg (q 0), sq_abs (q 0)]
  have hq1 : q 1 ^ 2 ≤ B ^ 2 := by nlinarith [abs_nonneg (q 1), sq_abs (q 1)]
  have hs2 : s ^ 2 ≤ Y ^ 2 := by nlinarith
  have hQ0 : (0 : ℝ) ≤ 3 * B ^ 2 + 2 * a ^ 2 + Y ^ 2 + 1 := by positivity
  have hA : (q 0 - a) ^ 2 + q 1 ^ 2 + s ^ 2 ≤ 3 * B ^ 2 + 2 * a ^ 2 + Y ^ 2 + 1 := by
    nlinarith [sq_nonneg (q 0 + a)]
  have hA' : (q 0 - -a) ^ 2 + q 1 ^ 2 + s ^ 2 ≤ 3 * B ^ 2 + 2 * a ^ 2 + Y ^ 2 + 1 := by
    nlinarith [sq_nonneg (q 0 - a)]
  have e : ∀ b : ℝ, strandRadius b ![q 0,q 1,s] =
      Real.sqrt ((q 0 - b) ^ 2 + q 1 ^ 2 + s ^ 2) := fun b => rfl
  rw [e, e]
  calc Real.sqrt ((q 0 - a) ^ 2 + q 1 ^ 2 + s ^ 2) * Real.sqrt ((q 0 - -a) ^ 2 + q 1 ^ 2 + s ^ 2)
      ≤ Real.sqrt (3 * B ^ 2 + 2 * a ^ 2 + Y ^ 2 + 1) *
          Real.sqrt (3 * B ^ 2 + 2 * a ^ 2 + Y ^ 2 + 1) :=
        mul_le_mul (Real.sqrt_le_sqrt hA) (Real.sqrt_le_sqrt hA') (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = 3 * B ^ 2 + 2 * a ^ 2 + Y ^ 2 + 1 := Real.mul_self_sqrt hQ0

/-- Each Euclidean coordinate of the odd-four coefficient is bounded by its norm. -/
theorem coord_le1002 (f : Field) (z : SpatialPoint) (k : Fin 4) :
    |co 3 k.val f z| ≤ ‖coeff908 f z‖ := by
  have h := PiLp.norm_apply_le (coeff908 f z) k
  rw [Real.norm_eq_abs] at h
  exact h

/-- The lower pair `(co 3 2, -co 3 3)` is bounded by the coefficient norm. -/
theorem pair_le1002 (f : Field) (z : SpatialPoint) :
    ‖pair (co 3 2 f z) (-co 3 3 f z)‖ ≤ ‖coeff908 f z‖ := by
  have h1 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 => ℝ) (pair (co 3 2 f z) (-co 3 3 f z))
  have h2 := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 4 => ℝ) (coeff908 f z)
  rw [Fin.sum_univ_two] at h1
  rw [Fin.sum_univ_four] at h2
  have e0 : (pair (co 3 2 f z) (-co 3 3 f z)) 0 = co 3 2 f z := rfl
  have e1 : (pair (co 3 2 f z) (-co 3 3 f z)) 1 = -co 3 3 f z := rfl
  have c0 : (coeff908 f z) 0 = co 3 0 f z := rfl
  have c1 : (coeff908 f z) 1 = co 3 1 f z := rfl
  have c2 : (coeff908 f z) 2 = co 3 2 f z := rfl
  have c3 : (coeff908 f z) 3 = co 3 3 f z := rfl
  rw [e0, e1] at h1
  rw [c0, c1, c2, c3] at h2
  simp only [Real.norm_eq_abs, sq_abs, neg_sq] at h1 h2
  nlinarith [norm_nonneg (pair (co 3 2 f z) (-co 3 3 f z)), norm_nonneg (coeff908 f z),
    sq_nonneg (co 3 0 f z), sq_nonneg (co 3 1 f z)]

/-- The exact height-power identity `s * s^(-1/2) = sqrt s` for `s > 0`. -/
theorem height_power1002 (s : ℝ) (hs : 0 < s) : s * s ^ (-(1/2 : ℝ)) = Real.sqrt s := by
  have h := Real.rpow_add hs 1 (-(1/2 : ℝ))
  rw [Real.rpow_one] at h
  rw [← h, Real.sqrt_eq_rpow]
  norm_num

theorem weighted_compact_domination908 (d : Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set (Fin 2 → ℝ)) (hK : IsCompact K) (Y : ℝ) (hY : 0 < Y) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : Field),
      ContDiffOn ℝ (∞ : WithTop ℕ∞) f spatialH →
      Integrable (fun z => KWA3SliceEnergy.spatialDensity (decode (proj 3 f)) z) spatialMeasure →
      (∀ z ∈ spatialH, Hpt d (decode (proj 3 f)) z = 0) →
      ∀ q ∈ K, ∀ s : ℝ, 0 < s → s ≤ Y →
        ‖loIntegrand908 d f ![q 0,q 1,s]‖ ≤ C * hardy908 f * Real.sqrt s ∧
        |weight d ![q 0,q 1,s] * co 3 0 f ![q 0,q 1,s]| ≤ C * hardy908 f * Real.sqrt s ∧
        |weight d ![q 0,q 1,s] * co 3 1 f ![q 0,q 1,s]| ≤ C * hardy908 f * Real.sqrt s := by
  obtain ⟨C1, hC1, hheight⟩ := KerRealKernelHeight999.kernel_height_bound908 d hs
  obtain ⟨M, -, -, hW⟩ := KerRealStep5RowA6S2Weight776.s2Weight d hs.1 hs.2.2.1
  obtain ⟨Q, hQ, hRad⟩ := radius_compact_bound1002 d.a K hK Y
  refine ⟨Real.exp M * Q * C1, by positivity, ?_⟩
  intro f hf hE hker q hq s hs0 hsY
  have hz : ![q 0,q 1,s] ∈ spatialH := by
    show 0 < ![q 0,q 1,s] 2
    exact hs0
  have hz2 : ![q 0,q 1,s] 2 = s := rfl
  have hco := hheight f hf hE hker _ hz
  rw [hz2] at hco
  have hw := (hW _ hz).2
  rw [hz2] at hw
  have hwpos : 0 < weight d ![q 0,q 1,s] := Real.exp_pos _
  have hR := hRad q hq s hs0 hsY
  have hwQ : weight d ![q 0,q 1,s] ≤ Real.exp M * s * Q := by
    calc weight d ![q 0,q 1,s]
        ≤ Real.exp M * s * strandRadius d.a ![q 0,q 1,s] * strandRadius (-d.a) ![q 0,q 1,s] := hw
      _ = Real.exp M * s * (strandRadius d.a ![q 0,q 1,s] * strandRadius (-d.a) ![q 0,q 1,s]) := by
          ring
      _ ≤ Real.exp M * s * Q :=
          mul_le_mul_of_nonneg_left hR (mul_nonneg (Real.exp_pos M).le hs0.le)
  have main : weight d ![q 0,q 1,s] * ‖coeff908 f ![q 0,q 1,s]‖ ≤
      Real.exp M * Q * C1 * hardy908 f * Real.sqrt s := by
    calc weight d ![q 0,q 1,s] * ‖coeff908 f ![q 0,q 1,s]‖
        ≤ (Real.exp M * s * Q) * (C1 * s ^ (-(1/2 : ℝ)) * hardy908 f) :=
          mul_le_mul hwQ hco (norm_nonneg _)
            (mul_nonneg (mul_nonneg (Real.exp_pos M).le hs0.le) hQ.le)
      _ = Real.exp M * Q * C1 * hardy908 f * (s * s ^ (-(1/2 : ℝ))) := by ring
      _ = Real.exp M * Q * C1 * hardy908 f * Real.sqrt s := by rw [height_power1002 s hs0]
  refine ⟨?_, ?_, ?_⟩
  · have e : ‖loIntegrand908 d f ![q 0,q 1,s]‖ =
        weight d ![q 0,q 1,s] * ‖pair (co 3 2 f ![q 0,q 1,s]) (-co 3 3 f ![q 0,q 1,s])‖ := by
      show ‖weight d ![q 0,q 1,s] • pair (co 3 2 f ![q 0,q 1,s]) (-co 3 3 f ![q 0,q 1,s])‖ = _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hwpos]
    rw [e]
    exact (mul_le_mul_of_nonneg_left (pair_le1002 f _) hwpos.le).trans main
  · rw [abs_mul, abs_of_pos hwpos]
    exact (mul_le_mul_of_nonneg_left (coord_le1002 f _ 0) hwpos.le).trans main
  · rw [abs_mul, abs_of_pos hwpos]
    exact (mul_le_mul_of_nonneg_left (coord_le1002 f _ 1) hwpos.le).trans main
end KerRealWeightedCompactDomination1002
