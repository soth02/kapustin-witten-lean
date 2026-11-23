import KerRealStep5RowA7Removable780
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! Local algebra and regularity away from the divisor. No analytic premise is added to A7. -/
set_option autoImplicit false
noncomputable section
namespace KerRealRemovableLocal780
open KWSequential713 KWA3StaticSlices KWA3SliceCore KWTargetApproximation
open KerRealStep5RowA7Removable780
open scoped ContDiff
open scoped Topology
open Filter

theorem polyP_smooth (d : Data) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (polyP d) := by
  exact (((contDiff_apply ℝ ℝ (0 : Fin 3)).pow 2).sub
    ((contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2)).sub contDiff_const

theorem polyQ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) polyQ := by
  exact (contDiff_const.mul (contDiff_apply ℝ ℝ (0 : Fin 3))).mul
    (contDiff_apply ℝ ℝ (1 : Fin 3))

/-- The totalized quotient is smooth on the locus where its denominator is nonzero. -/
theorem quotient_smooth_off (d : Data) (b : SpatialPoint → PairValue)
    (hb : PairSmooth b) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (muQuotient d b)
      {z | z ∈ spatialH ∧ (polyP d z)^2+(polyQ z)^2 ≠ 0} := by
  let S : Set SpatialPoint := {z | z ∈ spatialH ∧ (polyP d z)^2+(polyQ z)^2 ≠ 0}
  have hb' : ContDiffOn ℝ (∞ : WithTop ℕ∞) b S := hb.mono (fun _ hz => hz.1)
  have h0 := (contDiffOn_piLp 2).mp hb' (0 : Fin 2)
  have h1 := (contDiffOn_piLp 2).mp hb' (1 : Fin 2)
  have hp := (polyP_smooth d).contDiffOn (s := S)
  have hq := polyQ_smooth.contDiffOn (s := S)
  have hD : ContDiffOn ℝ (∞ : WithTop ℕ∞)
      (fun z => Real.sqrt 2*((polyP d z)^2+(polyQ z)^2)) S :=
    contDiffOn_const.mul ((hp.pow 2).add (hq.pow 2))
  have hDn : ∀ z ∈ S, Real.sqrt 2*((polyP d z)^2+(polyQ z)^2) ≠ 0 := by
    intro z hz
    exact mul_ne_zero (by positivity) hz.2
  apply (contDiffOn_piLp 2).mpr
  intro i
  fin_cases i
  · exact ((hp.mul h0).sub (hq.mul h1)).div hD hDn
  · exact ((hp.mul h1).add (hq.mul h0)).div hD hDn

/-- Exact scalar squared-length identity, avoiding any choice of a norm convention. -/
theorem quotient_energy (d : Data) (b : SpatialPoint → PairValue) (z : SpatialPoint)
    (h : (polyP d z)^2+(polyQ z)^2 ≠ 0) :
    (muQuotient d b z 0)^2+(muQuotient d b z 1)^2 =
      ((b z 0)^2+(b z 1)^2)/(2*((polyP d z)^2+(polyQ z)^2)) := by
  change ((polyP d z*b z 0-polyQ z*b z 1)/
      (Real.sqrt 2*((polyP d z)^2+(polyQ z)^2)))^2 +
    ((polyP d z*b z 1+polyQ z*b z 0)/
      (Real.sqrt 2*((polyP d z)^2+(polyQ z)^2)))^2 = _
  rw [div_pow, div_pow, ← add_div, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), numerator_energy]
  field_simp
  <;> ring

/-- A pointwise estimate: a linear numerator bound and separation from the other root
    bound the quotient. This does not assert either hypothesis follows from smoothness. -/
theorem quotient_energy_bound (d : Data) (b : SpatialPoint → PairValue) (z : SpatialPoint)
    (h : (polyP d z)^2+(polyQ z)^2 ≠ 0) (C A : ℝ) (hA : 0 < A)
    (hb : (b z 0)^2+(b z 1)^2 ≤ C*((z 0-d.a)^2+(z 1)^2))
    (hfar : A ≤ (z 0+d.a)^2+(z 1)^2) (hC : 0 ≤ C) :
    (muQuotient d b z 0)^2+(muQuotient d b z 1)^2 ≤ C/(2*A) := by
  have hD : 0 < (polyP d z)^2+(polyQ z)^2 :=
    lt_of_le_of_ne (by positivity) (Ne.symm h)
  rw [quotient_energy d b z h]
  apply (div_le_div_iff₀ (by positivity : 0 < 2*((polyP d z)^2+(polyQ z)^2))
    (by positivity : 0 < 2*A)).mpr
  have hnear : 0 ≤ (z 0-d.a)^2+(z 1)^2 := by positivity
  have hf := mul_le_mul_of_nonneg_left hfar hnear
  rw [← divisor_factorization] at hf
  have hbA := mul_le_mul_of_nonneg_right hb hA.le
  have hfC := mul_le_mul_of_nonneg_left hf hC
  nlinarith

/-- Convention check only: the imaginary part has minus c_0, with no factor 1/2.
    This is packaging of the two inherited horizontal equations, not an analytic reduction. -/
theorem horizontal_complex (weight : SpatialPoint → ℝ)
    (c K m : SpatialPoint → PairValue) (z : SpatialPoint)
    (h : MuRelations weight c K m z) :
    ((pairDerivative m 0 z 0+pairDerivative m 1 z 1 : ℝ) : ℂ) +
      ((pairDerivative m 0 z 1-pairDerivative m 1 z 0 : ℝ) : ℂ)*Complex.I =
      ((weight z)⁻¹ : ℂ)*((c z 1 : ℂ)-(c z 0 : ℂ)*Complex.I) := by
  have hi : pairDerivative m 0 z 1-pairDerivative m 1 z 0 = -(weight z)⁻¹*c z 0 := by
    linarith [h.2.1]
  rw [h.2.2, hi]
  push_cast
  ring

/-- Smooth line-vanishing gives a locally uniform first-order numerator bound.
    The neighborhood is three-dimensional, so the bound is uniform in height locally. -/
theorem local_line_energy_bound (b : SpatialPoint → PairValue) (hb : PairSmooth b)
    (r y : ℝ) (hy : 0 < y)
    (hline : ∀ s : ℝ, 0 < s → b ![r,0,s] = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z : SpatialPoint in 𝓝 (![r,0,y] : SpatialPoint),
      (b z 0)^2+(b z 1)^2 ≤ C*((z 0-r)^2+(z 1)^2) := by
  let p : SpatialPoint := ![r,0,y]
  let proj : SpatialPoint → SpatialPoint := fun z => ![r,0,z 2]
  have hH : spatialH ∈ 𝓝 p := by
    apply (isOpen_lt continuous_const (continuous_apply (2 : Fin 3))).mem_nhds
    simpa [p] using hy
  have hbAt : ContDiffAt ℝ 1 b p := (hb.contDiffAt hH).of_le (by simp)
  obtain ⟨L, t, ht, hL⟩ := hbAt.exists_lipschitzOnWith
  have hproj : Continuous proj := by
    apply continuous_pi
    intro i
    fin_cases i
    · change Continuous (fun _ : SpatialPoint => r)
      exact continuous_const
    · change Continuous (fun _ : SpatialPoint => (0 : ℝ))
      exact continuous_const
    · change Continuous (fun z : SpatialPoint => z 2)
      exact continuous_apply (2 : Fin 3)
  have hpt : ∀ᶠ z in 𝓝 p, proj z ∈ t :=
    hproj.continuousAt.preimage_mem_nhds (by simpa [proj, p] using ht)
  refine ⟨2*(L : ℝ)^2, by positivity, ?_⟩
  filter_upwards [ht, hpt, hH] with z hz hpz hzH
  have hbproj : b (proj z) = 0 := hline (z 2) hzH
  have hn : ‖b z‖ ≤ (L : ℝ)*‖z-proj z‖ := by
    simpa only [hbproj, dist_zero_right, dist_eq_norm, sub_zero] using hL.dist_le_mul z hz (proj z) hpz
  have hzN : ‖z-proj z‖ ≤ |z 0-r|+|z 1| := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    fin_cases i
    · change |z 0-r| ≤ |z 0-r|+|z 1|
      exact le_add_of_nonneg_right (abs_nonneg _)
    · change |z 1-0| ≤ |z 0-r|+|z 1|
      rw [sub_zero]
      exact le_add_of_nonneg_left (abs_nonneg _)
    · change |z 2-z 2| ≤ |z 0-r|+|z 1|
      rw [sub_self, abs_zero]
      positivity
  have hn' := hn.trans (mul_le_mul_of_nonneg_left hzN L.coe_nonneg)
  have hs : ‖b z‖^2 ≤ ((L : ℝ)*(|z 0-r|+|z 1|))^2 := by
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hn'
  have hpair : ‖b z‖^2 = (b z 0)^2+(b z 1)^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp [Fin.sum_univ_two, Real.norm_eq_abs]
  have hab : (|z 0-r|+|z 1|)^2 ≤ 2*((z 0-r)^2+(z 1)^2) := by
    nlinarith [sq_nonneg (|z 0-r|-|z 1|), sq_abs (z 0-r), sq_abs (z 1)]
  have hmul := mul_le_mul_of_nonneg_left hab (sq_nonneg (L : ℝ))
  rw [hpair] at hs
  nlinarith

end KerRealRemovableLocal780
