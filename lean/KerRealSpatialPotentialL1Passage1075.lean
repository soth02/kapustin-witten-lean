import KerRealScalarPotentialEnvelope1073
import KerRealInverseRadiusL1Transfer1059

set_option autoImplicit false

noncomputable section

open MeasureTheory KWA3StaticSlices
open scoped ENNReal ContDiff

namespace KerRealSpatialPotentialL1Passage1075

/-- For any globally smooth radial source `f`, the primitive `radialP f R` is continuous on `ℝ`. -/
theorem continuous_radialP
    (f : ℝ → ℝ) (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (R : ℝ) :
    Continuous (KerRealRadialSolve1027.radialP f R) := by
  have hAc : Continuous (KerRealRadialSolve1027.radialA f) :=
    (KerRealRadialSolve1027.contDiff_radialA f hf).continuous
  exact continuous_iff_continuousAt.mpr fun s =>
    (hAc.integral_hasStrictDerivAt R s).hasDerivAt.continuousAt

/-- Continuity of the spatial difference potential
`z ↦ radialP (h epsilon - h delta) (epsilon ^ 2) (radialQ z)` on `SpatialPoint`. -/
theorem continuous_spatial_potential_F
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (c epsilon delta : ℝ) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    Continuous (fun z : SpatialPoint =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
        (KerRealRadialLaplacian1025.radialQ z)) := by
  dsimp only
  exact (continuous_radialP _
    ((KerRealScalarPotentialEnvelope1073.contDiff_scaled_profile b hb c epsilon).sub
      (KerRealScalarPotentialEnvelope1073.contDiff_scaled_profile b hb c delta))
    (epsilon ^ 2)).comp KerRealEuclideanInverseRadius1056.continuous_radialQ

/-- `AEStronglyMeasurable` for the spatial difference potential `F` with respect to `volume`. -/
theorem aestronglyMeasurable_spatial_potential_F
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (c epsilon delta : ℝ) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    AEStronglyMeasurable (fun z : SpatialPoint =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
        (KerRealRadialLaplacian1025.radialQ z)) volume := by
  dsimp only
  exact (continuous_spatial_potential_F b hb c epsilon delta).aestronglyMeasurable

/-- Closed-form rewrite of the limiting potential integral on `s..(epsilon ^ 2)` for `0 < s`:
`∫ t in s..(epsilon ^ 2), (J / (4 * c * t * √t) - radialA (h epsilon) t)` equals
`(J / (2 * c * √s) - J / (2 * c * √(epsilon ^ 2))) + radialP (h epsilon) (epsilon ^ 2) s`. -/
theorem limit_integral_eq_closed_form
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (c epsilon s : ℝ) (hc : 0 < c) (he : 0 < epsilon) (hs : 0 < s) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    (∫ t in s..(epsilon ^ 2),
      J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t) =
      (J / (2 * c * Real.sqrt s) - J / (2 * c * Real.sqrt (epsilon ^ 2))) +
        KerRealRadialSolve1027.radialP (h epsilon) (epsilon ^ 2) s := by
  dsimp only
  let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
  let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
  have hint_q : IntervalIntegrable (fun t : ℝ => J / (4 * c * t * Real.sqrt t))
      volume s (epsilon ^ 2) :=
    KerRealScalarPotentialEnvelope1073.intervalIntegrable_limit_quotient J c epsilon s hc he hs
  have hint_A : IntervalIntegrable
      (fun t : ℝ => KerRealRadialSolve1027.radialA (h epsilon) t)
      volume s (epsilon ^ 2) :=
    KerRealScalarPotentialEnvelope1073.intervalIntegrable_radialA_scaled b hb c epsilon s (epsilon ^ 2)
  rw [intervalIntegral.integral_sub hint_q hint_A,
    KerRealScalarPotentialEnvelope1073.integral_limit_quotient_eq J c epsilon s hc he hs,
    KerRealRadialSolve1027.radialP,
    intervalIntegral.integral_symm s (epsilon ^ 2)]
  ring

/-- Pointwise identity rewriting the spatial limiting envelope `G` into a closed-form expression
built from `radialQ`, `Real.sqrt`, and the continuous primitive `radialP (h epsilon) (epsilon ^ 2)`. -/
theorem spatial_potential_G_eq_closed_form
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon) (z : SpatialPoint) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    (if 0 < KerRealRadialLaplacian1025.radialQ z ∧
        KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
      ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
        J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
    else 0) =
    (if 0 < KerRealRadialLaplacian1025.radialQ z ∧
        KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
      (J / (2 * c * Real.sqrt (KerRealRadialLaplacian1025.radialQ z)) -
        J / (2 * c * Real.sqrt (epsilon ^ 2))) +
        KerRealRadialSolve1027.radialP (h epsilon) (epsilon ^ 2)
          (KerRealRadialLaplacian1025.radialQ z)
    else 0) := by
  dsimp only
  by_cases hcond :
      0 < KerRealRadialLaplacian1025.radialQ z ∧
        KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2
  · rw [if_pos hcond, if_pos hcond]
    exact limit_integral_eq_closed_form b hb c epsilon
      (KerRealRadialLaplacian1025.radialQ z) hc he hcond.1
  · rw [if_neg hcond, if_neg hcond]

/-- Borel measurability of the spatial limiting envelope `G`. -/
theorem measurable_spatial_potential_G
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    Measurable (fun z : SpatialPoint =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0) := by
  dsimp only
  have hfun :
      (fun z : SpatialPoint =>
        if 0 < KerRealRadialLaplacian1025.radialQ z ∧
            KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
          ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
            (∫ v in (0 : ℝ)..1, Real.sqrt v * b v) / (4 * c * t * Real.sqrt t) -
              KerRealRadialSolve1027.radialA
                (fun t => (epsilon ^ 3)⁻¹ * b (t / epsilon ^ 2) / c) t
        else 0) =
      (fun z : SpatialPoint =>
        if 0 < KerRealRadialLaplacian1025.radialQ z ∧
            KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
          ((∫ v in (0 : ℝ)..1, Real.sqrt v * b v) /
              (2 * c * Real.sqrt (KerRealRadialLaplacian1025.radialQ z)) -
            (∫ v in (0 : ℝ)..1, Real.sqrt v * b v) /
              (2 * c * Real.sqrt (epsilon ^ 2))) +
            KerRealRadialSolve1027.radialP
              (fun t => (epsilon ^ 3)⁻¹ * b (t / epsilon ^ 2) / c) (epsilon ^ 2)
              (KerRealRadialLaplacian1025.radialQ z)
        else 0) := by
    funext z
    exact spatial_potential_G_eq_closed_form b hb c epsilon hc he z
  rw [hfun]
  have hQ : Measurable KerRealRadialLaplacian1025.radialQ :=
    KerRealEuclideanInverseRadius1056.measurable_radialQ
  have hP : Continuous (fun z : SpatialPoint =>
      KerRealRadialSolve1027.radialP
        (fun t => (epsilon ^ 3)⁻¹ * b (t / epsilon ^ 2) / c) (epsilon ^ 2)
        (KerRealRadialLaplacian1025.radialQ z)) :=
    (continuous_radialP _
      (KerRealScalarPotentialEnvelope1073.contDiff_scaled_profile b hb c epsilon)
      (epsilon ^ 2)).comp KerRealEuclideanInverseRadius1056.continuous_radialQ
  have hbranch : Measurable (fun z : SpatialPoint =>
      ((∫ v in (0 : ℝ)..1, Real.sqrt v * b v) /
          (2 * c * Real.sqrt (KerRealRadialLaplacian1025.radialQ z)) -
        (∫ v in (0 : ℝ)..1, Real.sqrt v * b v) /
          (2 * c * Real.sqrt (epsilon ^ 2))) +
        KerRealRadialSolve1027.radialP
          (fun t => (epsilon ^ 3)⁻¹ * b (t / epsilon ^ 2) / c) (epsilon ^ 2)
          (KerRealRadialLaplacian1025.radialQ z)) :=
    ((measurable_const.div (measurable_const.mul (Real.continuous_sqrt.measurable.comp hQ))).sub
      measurable_const).add hP.measurable
  exact Measurable.ite
    (KerRealEuclideanInverseRadius1056.measurableSet_radialQ_Ioo epsilon)
    hbranch measurable_const

/-- `AEStronglyMeasurable` for the spatial limiting envelope `G` with respect to `volume`. -/
theorem aestronglyMeasurable_spatial_potential_G
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (c epsilon : ℝ) (hc : 0 < c) (he : 0 < epsilon) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    AEStronglyMeasurable (fun z : SpatialPoint =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0) volume := by
  dsimp only
  exact (measurable_spatial_potential_G b hb c epsilon hc he).stronglyMeasurable.aestronglyMeasurable

/-- For any `z : SpatialPoint`, `0 < radialQ z` if and only if `z ≠ 0`. -/
theorem radialQ_pos_iff_ne_zero (z : SpatialPoint) :
    0 < KerRealRadialLaplacian1025.radialQ z ↔ z ≠ 0 := by
  constructor
  · intro hpos h0
    rw [h0, (KerRealEuclideanInverseRadius1056.radialQ_eq_zero_iff 0).mpr rfl] at hpos
    exact lt_irrefl 0 hpos
  · intro hne
    exact lt_of_le_of_ne (KerRealEuclideanInverseRadius1056.radialQ_nonneg z)
      (fun h => hne ((KerRealEuclideanInverseRadius1056.radialQ_eq_zero_iff z).mp h.symm))

/-- The singleton origin `{(0 : SpatialPoint)}` has Lebesgue volume zero. -/
theorem volume_singleton_zero :
    volume ({(0 : SpatialPoint)} : Set SpatialPoint) = 0 := by
  rw [← Metric.closedBall_zero, Real.volume_pi_closedBall (0 : SpatialPoint) le_rfl]
  simp

/-- `0 < radialQ z` holds for `volume`-almost every `z : SpatialPoint`. -/
theorem ae_radialQ_pos :
    ∀ᵐ z : SpatialPoint ∂volume, 0 < KerRealRadialLaplacian1025.radialQ z := by
  rw [ae_iff]
  have hset : {z : SpatialPoint | ¬ 0 < KerRealRadialLaplacian1025.radialQ z} =
      {(0 : SpatialPoint)} := by
    ext z
    simp [radialQ_pos_iff_ne_zero]
  rw [hset]
  exact volume_singleton_zero

/-- Pointwise envelope inequalities at every off-origin point `z` with `0 < radialQ z`. -/
theorem spatial_potential_envelope_of_radialQ_pos
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon)
    (z : SpatialPoint) (hs : 0 < KerRealRadialLaplacian1025.radialQ z) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
        (KerRealRadialLaplacian1025.radialQ z)
    let G : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    0 ≤ F z ∧
    F z ≤ G z ∧
    G z ≤ (J / (2 * c)) *
      KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 epsilon z := by
  dsimp only
  let s : ℝ := KerRealRadialLaplacian1025.radialQ z
  let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
  have henv := KerRealScalarPotentialEnvelope1073.scalar_potential_envelope
    b hb hn hb0 hsupp c epsilon delta s hc he hd hde hs
  dsimp only at henv
  rcases henv with ⟨_hint_diff, _hint_lim, hF0, hFG, hGbound, hext⟩
  refine ⟨hF0, hFG, ?_⟩
  rcases lt_or_le s (epsilon ^ 2) with hlt | hge
  · have hcond : 0 < KerRealRadialLaplacian1025.radialQ z ∧
        KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 := ⟨hs, hlt⟩
    have hrew : (J / (2 * c)) *
        KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 epsilon z =
        J / (2 * c * Real.sqrt s) := by
      rw [KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056, if_pos hcond,
        ← div_eq_mul_inv, div_div]
    rw [hrew]
    exact hGbound
  · have hcond : ¬ (0 < KerRealRadialLaplacian1025.radialQ z ∧
        KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2) :=
      fun h => (not_lt_of_ge hge) h.2
    have hG0 : (if 0 < s ∧ s < epsilon ^ 2 then
        ∫ t in s..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) -
            KerRealRadialSolve1027.radialA
              (fun t => (epsilon ^ 3)⁻¹ * b (t / epsilon ^ 2) / c) t
      else 0) = 0 := (hext hge).2
    have hE0 : KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 epsilon z = 0 := by
      rw [KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056, if_neg hcond]
    rw [hG0, hE0, mul_zero]

/-- Pointwise agreement `F z = G z` whenever `delta ^ 2 ≤ radialQ z`. -/
theorem spatial_potential_eq_of_sq_le
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon)
    (z : SpatialPoint) (hds : delta ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
        (KerRealRadialLaplacian1025.radialQ z)
    let G : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    F z = G z := by
  dsimp only
  let s : ℝ := KerRealRadialLaplacian1025.radialQ z
  have hd2 : 0 < delta ^ 2 := sq_pos_of_pos hd
  have hs : 0 < s := hd2.trans_le hds
  rcases lt_or_le s (epsilon ^ 2) with hlt | hge
  · have hcond : 0 < s ∧ s < epsilon ^ 2 := ⟨hs, hlt⟩
    rw [if_pos hcond]
    exact KerRealRadialPotentialAgreement1068.radial_potential_eq_limit_of_sq_le
      b hb hn hb0 hsupp c epsilon delta s hc he hd hde hs hds
  · have henv := KerRealScalarPotentialEnvelope1073.scalar_potential_envelope
      b hb hn hb0 hsupp c epsilon delta s hc he hd hde hs
    dsimp only at henv
    rcases henv with ⟨_, _, _, _, _, hext⟩
    rw [(hext hge).1, (hext hge).2]

/-- Main theorem (`KERNEL-ROOT-KERREAL-STEP5-J3-R1-P15F-ACTUAL-SPATIAL-L1-1075-Lean`):
On `SpatialPoint = Fin 3 → ℝ` with Lebesgue `volume`, for every globally smooth compactly
supported profile `b` and parameters `0 < c`, `0 < epsilon`, `0 < delta`, `delta ≤ epsilon`,
the original radial difference potential `F` and limiting envelope `G` are `AEStronglyMeasurable`,
satisfy `0 ≤ F ≤ G ≤ (J / (2 * c)) * euclideanInverseRadius1056 epsilon` `volume`-a.e.,
agree `volume`-a.e. on `{z | delta ^ 2 ≤ radialQ z}`, are genuinely `Integrable`, and satisfy
`(∫ z : SpatialPoint, |F z - G z| ∂volume) ≤ 12 * (J / (2 * c)) * delta ^ 2`. -/
theorem spatial_potential_l1_passage
    (b : ℝ → ℝ) (hb : ContDiff ℝ (∞ : WithTop ℕ∞) b)
    (hn : ∀ t : ℝ, 0 ≤ t → 0 ≤ b t) (hb0 : 0 < b 0)
    (hsupp : ∀ t : ℝ, 1 ≤ t → b t = 0)
    (c epsilon delta : ℝ) (hc : 0 < c) (he : 0 < epsilon)
    (hd : 0 < delta) (hde : delta ≤ epsilon) :
    let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
    let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
    let F : SpatialPoint → ℝ := fun z =>
      KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
        (KerRealRadialLaplacian1025.radialQ z)
    let G : SpatialPoint → ℝ := fun z =>
      if 0 < KerRealRadialLaplacian1025.radialQ z ∧
          KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
        ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
          J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
      else 0
    AEStronglyMeasurable F volume ∧
    AEStronglyMeasurable G volume ∧
    (∀ᵐ z : SpatialPoint ∂volume,
      0 ≤ F z ∧ F z ≤ G z ∧
        G z ≤ (J / (2 * c)) *
          KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 epsilon z) ∧
    (∀ᵐ z : SpatialPoint ∂volume,
      delta ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → F z = G z) ∧
    Integrable F volume ∧
    Integrable G volume ∧
    (∫ z : SpatialPoint, |F z - G z| ∂volume) ≤ 12 * (J / (2 * c)) * delta ^ 2 := by
  dsimp only
  let h : ℝ → ℝ → ℝ := fun a t => (a ^ 3)⁻¹ * b (t / a ^ 2) / c
  let J : ℝ := ∫ v in (0 : ℝ)..1, Real.sqrt v * b v
  let F : SpatialPoint → ℝ := fun z =>
    KerRealRadialSolve1027.radialP (fun t => h epsilon t - h delta t) (epsilon ^ 2)
      (KerRealRadialLaplacian1025.radialQ z)
  let G : SpatialPoint → ℝ := fun z =>
    if 0 < KerRealRadialLaplacian1025.radialQ z ∧
        KerRealRadialLaplacian1025.radialQ z < epsilon ^ 2 then
      ∫ t in (KerRealRadialLaplacian1025.radialQ z)..(epsilon ^ 2),
        J / (4 * c * t * Real.sqrt t) - KerRealRadialSolve1027.radialA (h epsilon) t
    else 0
  have hF : AEStronglyMeasurable F volume :=
    aestronglyMeasurable_spatial_potential_F b hb c epsilon delta
  have hG : AEStronglyMeasurable G volume :=
    aestronglyMeasurable_spatial_potential_G b hb c epsilon hc he
  have horder : ∀ᵐ z : SpatialPoint ∂volume,
      0 ≤ F z ∧ F z ≤ G z ∧
        G z ≤ (J / (2 * c)) *
          KerRealEuclideanInverseRadius1056.euclideanInverseRadius1056 epsilon z :=
    ae_radialQ_pos.mono fun z hs =>
      spatial_potential_envelope_of_radialQ_pos b hb hn hb0 hsupp c epsilon delta hc he hd hde z hs
  have hagrees : ∀ᵐ z : SpatialPoint ∂volume,
      delta ^ 2 ≤ KerRealRadialLaplacian1025.radialQ z → F z = G z :=
    Filter.Eventually.of_forall fun z hds =>
      spatial_potential_eq_of_sq_le b hb hn hb0 hsupp c epsilon delta hc he hd hde z hds
  have hJ : 0 ≤ J :=
    KerRealRadialAverageTail1065.cumulative_mass_nonneg b hn 1 zero_le_one
  have hC : 0 ≤ J / (2 * c) :=
    div_nonneg hJ (mul_pos two_pos hc).le
  have htrans := KerRealInverseRadiusL1Transfer1059.ordered_kernel_l1_transfer
    epsilon (J / (2 * c)) delta he hC hd hde F G hF hG horder hagrees
  exact ⟨hF, hG, horder, hagrees, htrans.1, htrans.2.1, htrans.2.2⟩

end KerRealSpatialPotentialL1Passage1075

end
