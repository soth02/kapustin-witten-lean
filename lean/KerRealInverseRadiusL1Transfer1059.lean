import KerRealEuclideanInverseRadius1056
set_option autoImplicit false
noncomputable section
open KWA3StaticSlices MeasureTheory
namespace KerRealInverseRadiusL1Transfer1059

/-- For `0 < R` and `0 ≤ C`, the scaled weight `C * euclideanInverseRadius1056 R z` is
nonnegative at every point `z : SpatialPoint`. -/
theorem mul_euclideanInverseRadius_nonneg
    (R C : ℝ) (hR : 0 < R) (hC : 0 ≤ C) (z : SpatialPoint) :
    0 ≤ C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 R z :=
  mul_nonneg hC (KerRealEuclideanInverseRadius1056.euclideanInverseRadius_le_cube R hR z).1

/-- For `0 < R`, the scaled weight `fun z => C * euclideanInverseRadius1056 R z` is
Lebesgue integrable on `SpatialPoint`. -/
theorem integrable_const_mul_euclideanInverseRadius1056
    (R C : ℝ) (hR : 0 < R) :
    Integrable (fun z : SpatialPoint =>
      C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 R z) volume :=
  (KerRealEuclideanInverseRadius1056.integrable_euclideanInverseRadius1056 R hR).const_mul C

/-- For `0 < R` and `0 ≤ C`, the integral of `C * euclideanInverseRadius1056 R` is bounded
above by `12 * C * R ^ 2`. -/
theorem const_mul_euclideanInverseRadius_integral_le
    (R C : ℝ) (hR : 0 < R) (hC : 0 ≤ C) :
    (∫ z : SpatialPoint,
      C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 R z ∂volume) ≤
      12 * C * R ^ 2 := by
  rw [MeasureTheory.integral_const_mul]
  have hmass := (KerRealEuclideanInverseRadius1056.euclideanInverseRadius_mass_bound R hR).2.2
  have hmul := mul_le_mul_of_nonneg_left hmass hC
  linarith

/-- Whenever `radialQ z ≤ 0` (in particular when `radialQ z = 0`), the weight
`euclideanInverseRadius1056 R z` vanishes because its strict lower guard `0 < radialQ z` fails. -/
theorem euclideanInverseRadius1056_eq_zero_of_radialQ_nonpos
    (R : ℝ) {z : SpatialPoint} (hQ : KerRealRadialLaplacian1025.radialQ z ≤ 0) :
    KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 R z = 0 := by
  unfold KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056
  rw [if_neg]
  rintro ⟨hpos, _⟩
  exact not_lt_of_ge hQ hpos

/-- At any point `z` with `radialQ z = 0` where the pointwise ordering
`0 ≤ F z ≤ G z ≤ C * euclideanInverseRadius1056 R z` holds, `w_R(z) = 0` forces
`F z = 0`, `G z = 0`, and `|F z - G z| = 0`. -/
theorem forced_zero_of_radialQ_eq_zero
    (R C : ℝ) (F G : SpatialPoint → ℝ) {z : SpatialPoint}
    (hQ0 : KerRealRadialLaplacian1025.radialQ z = 0)
    (hord : 0 ≤ F z ∧ F z ≤ G z ∧
      G z ≤ C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 R z) :
    F z = 0 ∧ G z = 0 ∧ |F z - G z| = 0 := by
  have hw0 : KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 R z = 0 :=
    euclideanInverseRadius1056_eq_zero_of_radialQ_nonpos R (le_of_eq hQ0)
  have hG0 : G z ≤ 0 := by
    calc
      G z ≤ C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 R z := hord.2.2
      _ = 0 := by rw [hw0, mul_zero]
  have hFz : F z = 0 := le_antisymm (hord.2.1.trans hG0) hord.1
  have hGz : G z = 0 := le_antisymm hG0 (hord.1.trans hord.2.1)
  refine ⟨hFz, hGz, ?_⟩
  rw [hFz, hGz, sub_self, abs_zero]

/-- For `0 < delta`, `delta ≤ R`, and `radialQ z < delta ^ 2`, the outer cutoff `R` and the
inner cutoff `delta` agree: `euclideanInverseRadius1056 R z = euclideanInverseRadius1056 delta z`. -/
theorem euclideanInverseRadius1056_eq_of_radialQ_lt_sq
    {R delta : ℝ} (hdelta : 0 < delta) (hdeltaR : delta ≤ R) {z : SpatialPoint}
    (hQlt : KerRealRadialLaplacian1025.radialQ z < delta ^ 2) :
    KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 R z =
      KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 delta z := by
  have hsq : delta ^ 2 ≤ R ^ 2 := by nlinarith
  have hQR : KerRealRadialLaplacian1025.radialQ z < R ^ 2 := lt_of_lt_of_le hQlt hsq
  by_cases hQpos : 0 < KerRealRadialLaplacian1025.radialQ z
  · unfold KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056
    rw [if_pos ⟨hQpos, hQR⟩, if_pos ⟨hQpos, hQlt⟩]
  · unfold KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056
    rw [if_neg (fun h => hQpos h.1), if_neg (fun h => hQpos h.1)]

/-- Pointwise domination of `|F z - G z|` by `C * euclideanInverseRadius1056 delta z` at any point
`z` satisfying both the ordering/domination clause and the exterior agreement clause, via a case
split at `delta ^ 2 ≤ radialQ z` (retaining the equality boundary `radialQ z = delta ^ 2`). -/
theorem abs_sub_le_const_mul_euclideanInverseRadius_of_order_of_agrees
    (R C delta : ℝ) (hC : 0 ≤ C) (hdelta : 0 < delta) (hdeltaR : delta ≤ R)
    (F G : SpatialPoint → ℝ) {z : SpatialPoint}
    (hord : 0 ≤ F z ∧ F z ≤ G z ∧
      G z ≤ C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 R z)
    (hagr : delta ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → F z = G z) :
    |F z - G z| ≤ C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 delta z := by
  by_cases hQ : delta ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z
  · rw [hagr hQ, sub_self, abs_zero]
    exact mul_euclideanInverseRadius_nonneg delta C hdelta hC z
  · have hQlt : KerRealRadialLaplacian1025.radialQ z < delta ^ 2 := lt_of_not_ge hQ
    have hw_eq :
        KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 R z =
          KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 delta z :=
      euclideanInverseRadius1056_eq_of_radialQ_lt_sq hdelta hdeltaR hQlt
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hord.2.1)]
    calc
      G z - F z ≤ G z := sub_le_self (G z) hord.1
      _ ≤ C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 R z := hord.2.2
      _ = C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 delta z := by rw [hw_eq]

/-- First discriminating test: intersecting the two `volume`-a.e. hypotheses yields the
`volume`-a.e. domination `|F z - G z| ≤ C * euclideanInverseRadius1056 delta z`. -/
theorem ae_abs_sub_le_const_mul_euclideanInverseRadius
    (R C delta : ℝ) (hC : 0 ≤ C) (hdelta : 0 < delta) (hdeltaR : delta ≤ R)
    (F G : SpatialPoint → ℝ)
    (horder : ∀ᵐ z : SpatialPoint ∂volume, 0 ≤ F z ∧ F z ≤ G z ∧
      G z ≤ C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 R z)
    (hagrees : ∀ᵐ z : SpatialPoint ∂volume,
      delta ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → F z = G z) :
    ∀ᵐ z : SpatialPoint ∂volume,
      |F z - G z| ≤ C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 delta z := by
  filter_upwards [horder, hagrees] with z hord hagr
  exact abs_sub_le_const_mul_euclideanInverseRadius_of_order_of_agrees
    R C delta hC hdelta hdeltaR F G hord hagr

theorem ordered_kernel_l1_transfer
    (R C delta : ℝ) (hR : 0 < R) (hC : 0 ≤ C)
    (hdelta : 0 < delta) (hdeltaR : delta ≤ R)
    (F G : SpatialPoint → ℝ)
    (hF : AEStronglyMeasurable F volume) (hG : AEStronglyMeasurable G volume)
    (horder : ∀ᵐ z : SpatialPoint ∂volume, 0 ≤ F z ∧ F z ≤ G z ∧
      G z ≤ C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 R z)
    (hagrees : ∀ᵐ z : SpatialPoint ∂volume,
      delta ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → F z = G z) :
    Integrable F volume ∧ Integrable G volume ∧
      (∫ z : SpatialPoint, |F z - G z| ∂volume) ≤ 12 * C * delta ^ 2 := by
  have hintR : Integrable (fun z : SpatialPoint =>
      C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 R z) volume :=
    integrable_const_mul_euclideanInverseRadius1056 R C hR
  have hintF : Integrable F volume := by
    refine hintR.mono' hF ?_
    filter_upwards [horder] with z hz
    rw [Real.norm_of_nonneg hz.1]
    exact hz.2.1.trans hz.2.2
  have hintG : Integrable G volume := by
    refine hintR.mono' hG ?_
    filter_upwards [horder] with z hz
    rw [Real.norm_of_nonneg (hz.1.trans hz.2.1)]
    exact hz.2.2
  have hint_diff : Integrable (fun z : SpatialPoint => |F z - G z|) volume :=
    (hintF.sub' hintG).abs
  have hint_delta : Integrable (fun z : SpatialPoint =>
      C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 delta z) volume :=
    integrable_const_mul_euclideanInverseRadius1056 delta C hdelta
  have hae_diff : ∀ᵐ z : SpatialPoint ∂volume,
      |F z - G z| ≤ C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 delta z :=
    ae_abs_sub_le_const_mul_euclideanInverseRadius R C delta hC hdelta hdeltaR F G horder hagrees
  have hint_le :
      (∫ z : SpatialPoint, |F z - G z| ∂volume) ≤
        12 * C * delta ^ 2 := by
    calc
      (∫ z : SpatialPoint, |F z - G z| ∂volume) ≤
          ∫ z : SpatialPoint,
            C * KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 delta z ∂volume :=
        MeasureTheory.integral_mono_ae hint_diff hint_delta hae_diff
      _ ≤ 12 * C * delta ^ 2 :=
        const_mul_euclideanInverseRadius_integral_le delta C hdelta hC
  exact ⟨hintF, hintG, hint_le⟩
end KerRealInverseRadiusL1Transfer1059
