import KerRealSeamBUniformBound1201
import KerRealSeamBBoundaryTerms1201
import KerRealSeamBSliceSmooth1186
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace KerRealSeamBWeakFormLimit1204

open MeasureTheory Set Filter
open scoped Topology
open KWJoinObjects796 KWA3StaticSlices KWA3SliceCore
open KerRealSeamBSectionPair1189 (primR primI Fibre1172ii)
open KerRealSeamBTruncatedPrimitives1192 (truncR truncI)
open KerRealSeamAFibreFromBound1191 (Bound1172i)
open KerRealSeamAHardyFromEnergy1191 (Hardy1172)

noncomputable def dX (φ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ φ q (Pi.single 0 1)
noncomputable def dW (φ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℝ :=
  fderiv ℝ φ q (Pi.single 1 1)
def WeakAt (P Q a b φ : (Fin 2 → ℝ) → ℝ) : Prop :=
  (∫ q, (P q * dW φ q + Q q * dX φ q)) = -∫ q, a q * φ q ∧
  (∫ q, (Q q * dW φ q - P q * dX φ q)) = -∫ q, b q * φ q

def U1eStmt1204 : Prop :=
  ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → Bound1172i f → Fibre1172ii f → Hardy1172 f →
    (∀ ε y : ℝ, 0 < ε → ε ≤ y → ∀ φ : (Fin 2 → ℝ) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      WeakAt (truncR f ε y) (truncI f ε y)
        (fun q => co 2 0 f (![q 0, q 1, y] : SpatialPoint) - co 2 0 f (![q 0, q 1, ε] : SpatialPoint))
        (fun q => co 2 1 f (![q 0, q 1, y] : SpatialPoint) - co 2 1 f (![q 0, q 1, ε] : SpatialPoint)) φ) →
    ∀ y : ℝ, 0 < y → ∀ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      WeakAt (primR f y) (primI f y)
        (fun q => co 2 0 f (![q 0, q 1, y] : SpatialPoint))
        (fun q => co 2 1 f (![q 0, q 1, y] : SpatialPoint)) φ

/-- Dominated convergence for two uniformly bounded approximants. No regularity of the
limits is assumed. The hypotheses are general analytic data, not the weak-form conclusion. -/
theorem integral_pair_limit1204
    (P Q : ℕ → (Fin 2 → ℝ) → ℝ) (R I u v : (Fin 2 → ℝ) → ℝ) (C : ℝ)
    (hc : ∀ᶠ n in atTop, Continuous (P n) ∧ Continuous (Q n))
    (hb : ∀ᶠ n in atTop, ∀ q, |P n q| ≤ C ∧ |Q n q| ≤ C)
    (hP : ∀ q, Tendsto (fun n => P n q) atTop (𝓝 (R q)))
    (hQ : ∀ q, Tendsto (fun n => Q n q) atTop (𝓝 (I q)))
    (hu : Continuous u) (hv : Continuous v) (hsu : HasCompactSupport u) (hsv : HasCompactSupport v) :
    Tendsto (fun n => ∫ q, P n q * u q + Q n q * v q) atTop
      (𝓝 (∫ q, R q * u q + I q * v q)) := by
  have hbi : Integrable (fun q => C * (|u q| + |v q|)) :=
    ((hu.abs.add hv.abs).integrable_of_hasCompactSupport (hsu.abs.add hsv.abs)).const_mul C
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hbi ?_
  · filter_upwards [hc] with n hn
    exact ((hn.1.mul hu).add (hn.2.mul hv)).aestronglyMeasurable
  · filter_upwards [hb] with n hn
    exact Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs]
      calc |P n q * u q + Q n q * v q|
          ≤ |P n q * u q| + |Q n q * v q| := abs_add_le _ _
        _ = |P n q| * |u q| + |Q n q| * |v q| := by rw [abs_mul, abs_mul]
        _ ≤ C * |u q| + C * |v q| := add_le_add
          (mul_le_mul_of_nonneg_right (hn q).1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right (hn q).2 (abs_nonneg _))
        _ = C * (|u q| + |v q|) := by ring
  · exact Eventually.of_forall fun q =>
      ((hP q).mul tendsto_const_nhds).add ((hQ q).mul tendsto_const_nhds)

/-- The actual 8a consequence needed for domination and pointwise convergence.
The endpoint ε=y is included, since both truncated integrals there are zero. -/
theorem truncated_limits1204 (f : Field) (hB : Bound1172i f) (hF : Fibre1172ii f)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (y : ℝ) (hy : 0 < y) :
    (∃ C : ℝ, ∀ᶠ n in atTop, ∀ q, |truncR f (ε n) y q| ≤ C ∧ |truncI f (ε n) y q| ≤ C) ∧
    (∀ q, Tendsto (fun n => truncR f (ε n) y q) atTop (𝓝 (primR f y q))) ∧
    (∀ q, Tendsto (fun n => truncI f (ε n) y q) atTop (𝓝 (primI f y q))) := by
  obtain ⟨K, hK, hb⟩ := KerRealSeamBUniformBound1201.seamB_uniformBound1201 f hB hF
  have hey : ∀ᶠ n in atTop, ε n ≤ y := (hεlim.eventually_lt_const hy).mono fun _ h => h.le
  have hlim : Tendsto (fun n => K * Real.sqrt (ε n)) atTop (𝓝 0) := by
    simpa using (Real.continuous_sqrt.tendsto 0 |>.comp hεlim).const_mul K
  have hbaseR : ∀ q, |primR f y q| ≤ K * Real.sqrt y := fun q => by
    simpa only [truncR, intervalIntegral.integral_same, sub_zero] using (hb y y hy le_rfl q).1
  have hbaseI : ∀ q, |primI f y q| ≤ K * Real.sqrt y := fun q => by
    simpa only [truncI, intervalIntegral.integral_same, sub_zero] using (hb y y hy le_rfl q).2
  refine ⟨⟨2 * K * Real.sqrt y, ?_⟩, ?_, ?_⟩
  · filter_upwards [hey] with n hn q
    have hs : K * Real.sqrt (ε n) ≤ K * Real.sqrt y :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hn) hK
    have hR := abs_le.mp (hb (ε n) y (hε n) hn q).1
    have hI := abs_le.mp (hb (ε n) y (hε n) hn q).2
    have hR0 := abs_le.mp (hbaseR q)
    have hI0 := abs_le.mp (hbaseI q)
    constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith
  · intro q
    apply tendsto_iff_norm_sub_tendsto_zero.2
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hey] with n hn
    simpa only [Real.norm_eq_abs, abs_abs, abs_sub_comm] using (hb (ε n) y (hε n) hn q).1
  · intro q
    apply tendsto_iff_norm_sub_tendsto_zero.2
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hey] with n hn
    simpa only [Real.norm_eq_abs, abs_abs, abs_sub_comm] using (hb (ε n) y (hε n) hn q).2


/-- The actual left-side dominated-convergence step, independently reusable by U1e.
It establishes no continuity of the literal primitives. -/
theorem leftSide_limits1204 (f : Field) (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH)
    (hB : Bound1172i f) (hF : Fibre1172ii f) (ε : ℕ → ℝ)
    (hε : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop (𝓝 0))
    (y : ℝ) (hy : 0 < y) (φ : (Fin 2 → ℝ) → ℝ)
    (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hφs : HasCompactSupport φ) :
    Tendsto (fun n => ∫ q, truncR f (ε n) y q * dW φ q + truncI f (ε n) y q * dX φ q)
      atTop (𝓝 (∫ q, primR f y q * dW φ q + primI f y q * dX φ q)) ∧
    Tendsto (fun n => ∫ q, truncI f (ε n) y q * dW φ q - truncR f (ε n) y q * dX φ q)
      atTop (𝓝 (∫ q, primI f y q * dW φ q - primR f y q * dX φ q)) := by
  obtain ⟨⟨C, hb⟩, hR, hI⟩ := truncated_limits1204 f hB hF ε hε hεlim y hy
  have hey : ∀ᶠ n in atTop, ε n ≤ y := (hεlim.eventually_lt_const hy).mono fun _ h => h.le
  have hc : ∀ᶠ n in atTop, Continuous (truncR f (ε n) y) ∧ Continuous (truncI f (ε n) y) := by
    filter_upwards [hey] with n hn
    have h := KerRealSeamBTruncatedPrimitives1192.seamB_truncatedPrimitives1192 f hf (ε n) y (hε n) hn
    exact ⟨h.1.continuous, h.2.1.continuous⟩
  have hdc := hφ.continuous_fderiv (by norm_num)
  have hW : Continuous (dW φ) := hdc.clm_apply continuous_const
  have hX : Continuous (dX φ) := hdc.clm_apply continuous_const
  have hsW : HasCompactSupport (dW φ) := hφs.fderiv_apply ℝ (Pi.single 1 1)
  have hsX : HasCompactSupport (dX φ) := hφs.fderiv_apply ℝ (Pi.single 0 1)
  constructor
  · exact integral_pair_limit1204 _ _ _ _ _ _ C hc hb hR hI hW hX hsW hsX
  · have h := integral_pair_limit1204
      (fun n => truncI f (ε n) y) (fun n => truncR f (ε n) y) (primI f y) (primR f y)
      (dW φ) (fun q => -dX φ q) C
      (hc.mono fun _ h => ⟨h.2, h.1⟩) (hb.mono fun _ h q => ⟨(h q).2, (h q).1⟩)
      hI hR hW hX.neg hsW (hsX.comp_left (g := fun a : ℝ => -a) (by simp))
    simpa only [mul_neg, sub_eq_add_neg] using h

theorem seamB_weakFormLimit1204 : U1eStmt1204 := by
  intro f hf hB hF hH heps y hy φ hφ hφs
  obtain ⟨ε, hε, hεlim, hA, hBnd⟩ :=
    KerRealSeamBBoundaryTerms1201.seamB_boundaryTermsVanish1201 f hf hH φ hφ hφs
  have hleft := leftSide_limits1204 f hf hB hF ε hε hεlim y hy φ hφ hφs
  have hey : ∀ᶠ n in atTop, ε n ≤ y := (hεlim.eventually_lt_const hy).mono fun _ h => h.le
  have hi : ∀ h : ℝ, 0 < h → ∀ k : ℕ,
      Integrable (fun q => co 2 k f (![q 0, q 1, h] : SpatialPoint) * φ q) := by
    intro h hh k
    exact (((KerRealSeamBSliceSmooth1186.seamB_sliceSmooth1186 f hf h hh).1 k).continuous.mul
      hφ.continuous).integrable_of_hasCompactSupport hφs.mul_left
  have rhs : ∀ k : ℕ,
      Tendsto (fun n => ∫ q, co 2 k f (![q 0, q 1, ε n] : SpatialPoint) * φ q) atTop (𝓝 0) →
      Tendsto (fun n => -∫ q,
        (co 2 k f (![q 0, q 1, y] : SpatialPoint) - co 2 k f (![q 0, q 1, ε n] : SpatialPoint)) * φ q)
        atTop (𝓝 (-∫ q, co 2 k f (![q 0, q 1, y] : SpatialPoint) * φ q)) := by
    intro k hk
    have hcst : Tendsto (fun _n : ℕ => ∫ q, co 2 k f (![q 0, q 1, y] : SpatialPoint) * φ q)
        atTop (𝓝 (∫ q, co 2 k f (![q 0, q 1, y] : SpatialPoint) * φ q)) := tendsto_const_nhds
    have hl := (hcst.sub hk).neg
    simp only [sub_zero] at hl
    have heq : (fun n => -∫ q,
        (co 2 k f (![q 0, q 1, y] : SpatialPoint) - co 2 k f (![q 0, q 1, ε n] : SpatialPoint)) * φ q) =
        (fun n => -((∫ q, co 2 k f (![q 0, q 1, y] : SpatialPoint) * φ q) -
          ∫ q, co 2 k f (![q 0, q 1, ε n] : SpatialPoint) * φ q)) := by
      funext n
      simp_rw [sub_mul]
      rw [integral_sub (hi y hy k) (hi (ε n) (hε n) k)]
    rw [heq]
    exact hl
  have hArhs := rhs 0 hA
  have hBrhs := rhs 1 hBnd
  have he1 : (fun n => ∫ q, truncR f (ε n) y q * dW φ q + truncI f (ε n) y q * dX φ q) =ᶠ[atTop]
      (fun n => -∫ q,
        (co 2 0 f (![q 0, q 1, y] : SpatialPoint) - co 2 0 f (![q 0, q 1, ε n] : SpatialPoint)) * φ q) := by
    filter_upwards [hey] with n hn
    exact (heps (ε n) y (hε n) hn φ hφ hφs).1
  have he2 : (fun n => ∫ q, truncI f (ε n) y q * dW φ q - truncR f (ε n) y q * dX φ q) =ᶠ[atTop]
      (fun n => -∫ q,
        (co 2 1 f (![q 0, q 1, y] : SpatialPoint) - co 2 1 f (![q 0, q 1, ε n] : SpatialPoint)) * φ q) := by
    filter_upwards [hey] with n hn
    exact (heps (ε n) y (hε n) hn φ hφ hφs).2
  exact ⟨tendsto_nhds_unique hleft.1 (hArhs.congr' he1.symm),
    tendsto_nhds_unique hleft.2 (hBrhs.congr' he2.symm)⟩

end KerRealSeamBWeakFormLimit1204
