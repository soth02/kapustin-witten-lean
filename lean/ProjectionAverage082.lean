/-
Packet 082, lane C.  Properties of the FROZEN orbit-average projector `KWProjection082.P082`
for CONTINUOUS inputs `f : SpatialPoint → Fin 24 → ℂ`.

Nothing is assumed about `f` beyond continuity.  Every integrability side condition is
discharged from continuity on a compact interval; no unrestricted integral additivity is
claimed.  The phase carried through every step is the WHOLE frozen `KWPole066.Xi066 (-φ)`
with its sign.

Accepted suppliers used and NOT re-proved: `KWProjectionConsumer081.{xi_add081_restated,
xi_zero081_restated, xi_periodic081_restated, xi_inverse081, xi_complex_linear081_restated,
rot070_add081, rot070_periodic081}` and `ProbeC081.{XiCLM081, XiCLM081_apply}`.
-/
import ProjectionData082
import ProbeC081

set_option autoImplicit false

noncomputable section

namespace KWAverage082

open KWA3StaticSlices

/-! ## 0.  Continuity infrastructure. -/

/-- The literal rotation is continuous in the angle. -/
theorem continuous_rot082 (z : SpatialPoint) :
    Continuous fun φ : ℝ => KWActual070.rot070 φ z := by
  have h0 : Continuous fun φ : ℝ => Real.cos φ * z 0 - Real.sin φ * z 1 :=
    (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
  have h1 : Continuous fun φ : ℝ => Real.sin φ * z 0 + Real.cos φ * z 1 :=
    (Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const)
  have h2 : Continuous fun _ : ℝ => z 2 := continuous_const
  refine continuous_pi fun i => ?_
  fin_cases i
  exacts [h0, h1, h2]

/-- The frozen phase action is jointly continuous: it is the application of the
Banach-algebra exponential, which is continuous in the angle, to a continuous vector. -/
theorem continuous_xi082 {X : Type*} [TopologicalSpace X] {a : X → ℝ} {g : X → Fin 24 → ℂ}
    (ha : Continuous a) (hg : Continuous g) :
    Continuous fun x => KWPole066.Xi066 (a x) (g x) := by
  have hE : Continuous fun x : X => NormedSpace.exp ℝ (a x • KWPole066.Jc066) :=
    NormedSpace.exp_continuous.comp (ha.smul continuous_const)
  have hphase : Continuous fun x : X => KWPole066.Phase066 (a x) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ha).mul continuous_const)
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun x : X => (NormedSpace.exp ℝ (a x • KWPole066.Jc066)) (g x) i :=
    (continuous_apply i).comp (hE.clm_apply hg)
  exact h1.mul hphase

/-! ## 1.  The orbit integrand: continuity, integrability, periodicity. -/

/-- The literal integrand of the frozen average. -/
noncomputable def orbitIntegrand082 (f : SpatialPoint → Fin 24 → ℂ) (z : SpatialPoint)
    (φ : ℝ) : Fin 24 → ℂ :=
  KWPole066.Xi066 (-φ) (f (KWActual070.rot070 φ z))

theorem continuous_orbitIntegrand082 (f : SpatialPoint → Fin 24 → ℂ) (hf : Continuous f)
    (z : SpatialPoint) : Continuous (orbitIntegrand082 f z) := by
  have hg : Continuous fun φ : ℝ => f (KWActual070.rot070 φ z) := hf.comp (continuous_rot082 z)
  exact continuous_xi082 continuous_neg hg

/-- **Item 1: orbit integrability.**  For a continuous field the frozen integrand is interval
integrable on the frozen window. -/
theorem orbit_integrable082 (f : SpatialPoint → Fin 24 → ℂ) (hf : Continuous f)
    (z : SpatialPoint) :
    IntervalIntegrable (fun φ => KWPole066.Xi066 (-φ) (f (KWActual070.rot070 φ z)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
  (continuous_orbitIntegrand082 f hf z).intervalIntegrable 0 (2 * Real.pi)

/-- The same, on an arbitrary interval. -/
theorem orbit_integrable_interval082 (f : SpatialPoint → Fin 24 → ℂ) (hf : Continuous f)
    (z : SpatialPoint) (u v : ℝ) :
    IntervalIntegrable (orbitIntegrand082 f z) MeasureTheory.volume u v :=
  (continuous_orbitIntegrand082 f hf z).intervalIntegrable u v

/-- The integrand is `2π`-periodic: both the rotation and the phase are. -/
theorem orbitIntegrand_periodic082 (f : SpatialPoint → Fin 24 → ℂ) (z : SpatialPoint) (φ : ℝ) :
    orbitIntegrand082 f z (φ + 2 * Real.pi) = orbitIntegrand082 f z φ := by
  have hr : KWActual070.rot070 (φ + 2 * Real.pi) z = KWActual070.rot070 φ z :=
    KWProjectionConsumer081.rot070_periodic081 φ z
  have hsc : -(φ + 2 * Real.pi) + 2 * Real.pi = -φ := by ring
  have hx : KWPole066.Xi066 (-(φ + 2 * Real.pi)) (f (KWActual070.rot070 φ z))
      = KWPole066.Xi066 (-φ) (f (KWActual070.rot070 φ z)) := by
    have h := KWProjectionConsumer081.xi_periodic081_restated (-(φ + 2 * Real.pi))
      (f (KWActual070.rot070 φ z))
    rw [hsc] at h
    exact h.symm
  show KWPole066.Xi066 (-(φ + 2 * Real.pi)) (f (KWActual070.rot070 (φ + 2 * Real.pi) z))
      = KWPole066.Xi066 (-φ) (f (KWActual070.rot070 φ z))
  rw [hr]
  exact hx

/-! ## 2.  The window move for a continuous `2π`-periodic integrand. -/

/-- Moving the window `[θ, 2π+θ]` back to `[0, 2π]`.  Proved from adjacent-interval additivity
and the translation `φ ↦ φ + 2π`, since the pinned environment has no
`IntervalIntegral.Periodic` olean. -/
theorem window_shift082 (G : ℝ → Fin 24 → ℂ) (hG : Continuous G)
    (hper : ∀ φ : ℝ, G (φ + 2 * Real.pi) = G φ) (θ : ℝ) :
    (∫ φ in θ..(2 * Real.pi + θ), G φ) = ∫ φ in (0 : ℝ)..(2 * Real.pi), G φ := by
  have hint : ∀ u v : ℝ, IntervalIntegrable G MeasureTheory.volume u v :=
    fun u v => hG.intervalIntegrable u v
  have hfun : (fun x : ℝ => G (x + 2 * Real.pi)) = G := funext hper
  have h3 : (∫ φ in (0 : ℝ)..θ, G φ) = ∫ φ in (2 * Real.pi)..(2 * Real.pi + θ), G φ := by
    have h := intervalIntegral.integral_comp_add_right (a := (0 : ℝ)) (b := θ) G (2 * Real.pi)
    rw [hfun, zero_add, add_comm θ (2 * Real.pi)] at h
    exact h
  have h1 : ((∫ φ in θ..(2 * Real.pi), G φ) + ∫ φ in (2 * Real.pi)..(2 * Real.pi + θ), G φ)
      = ∫ φ in θ..(2 * Real.pi + θ), G φ :=
    intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  have h2 : ((∫ φ in (0 : ℝ)..θ, G φ) + ∫ φ in θ..(2 * Real.pi), G φ)
      = ∫ φ in (0 : ℝ)..(2 * Real.pi), G φ :=
    intervalIntegral.integral_add_adjacent_intervals (hint _ _) (hint _ _)
  calc (∫ φ in θ..(2 * Real.pi + θ), G φ)
      = (∫ φ in θ..(2 * Real.pi), G φ) + ∫ φ in (2 * Real.pi)..(2 * Real.pi + θ), G φ := h1.symm
    _ = (∫ φ in θ..(2 * Real.pi), G φ) + ∫ φ in (0 : ℝ)..θ, G φ := by rw [h3]
    _ = (∫ φ in (0 : ℝ)..θ, G φ) + ∫ φ in θ..(2 * Real.pi), G φ := add_comm _ _
    _ = ∫ φ in (0 : ℝ)..(2 * Real.pi), G φ := h2

/-! ## 3.  Item 2: covariance of the frozen average. -/

/-- **Item 2: covariance.**  For a continuous field the frozen average intertwines the literal
rotation with the WHOLE frozen phase `Xi066 θ`. -/
theorem covariance082 (f : SpatialPoint → Fin 24 → ℂ) (hf : Continuous f)
    (z : SpatialPoint) (θ : ℝ) :
    KWProjection082.P082 f (KWActual070.rot070 θ z)
      = KWPole066.Xi066 θ (KWProjection082.P082 f z) := by
  have hG : Continuous (orbitIntegrand082 f z) := continuous_orbitIntegrand082 f hf z
  have hGs : Continuous fun φ : ℝ => orbitIntegrand082 f z (φ + θ) :=
    hG.comp (continuous_id.add continuous_const)
  have hshift :
      (fun φ : ℝ => KWPole066.Xi066 (-φ)
          (f (KWActual070.rot070 φ (KWActual070.rot070 θ z))))
        = fun φ : ℝ => ProbeC081.XiCLM081 θ (orbitIntegrand082 f z (φ + θ)) := by
    funext φ
    have hr : KWActual070.rot070 (φ + θ) z = KWActual070.rot070 φ (KWActual070.rot070 θ z) :=
      KWProjectionConsumer081.rot070_add081 φ θ z
    have hsc : θ + -(φ + θ) = -φ := by ring
    have hxi : KWPole066.Xi066 θ
        (KWPole066.Xi066 (-(φ + θ)) (f (KWActual070.rot070 (φ + θ) z)))
        = KWPole066.Xi066 (-φ) (f (KWActual070.rot070 φ (KWActual070.rot070 θ z))) := by
      rw [← KWProjectionConsumer081.xi_add081_restated, hsc, hr]
    rw [ProbeC081.XiCLM081_apply]
    exact hxi.symm
  have hrhs : KWPole066.Xi066 θ (KWProjection082.P082 f z)
      = ((2 * Real.pi)⁻¹ : ℝ) • ProbeC081.XiCLM081 θ
          (∫ φ in (0 : ℝ)..(2 * Real.pi), orbitIntegrand082 f z φ) := by
    have hP : KWProjection082.P082 f z
        = ((2 * Real.pi)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * Real.pi), orbitIntegrand082 f z φ := rfl
    rw [hP, ← ProbeC081.XiCLM081_apply, map_smul]
  calc KWProjection082.P082 f (KWActual070.rot070 θ z)
      = ((2 * Real.pi)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ProbeC081.XiCLM081 θ (orbitIntegrand082 f z (φ + θ)) := by
        show ((2 * Real.pi)⁻¹ : ℝ) • (∫ φ in (0 : ℝ)..(2 * Real.pi),
            KWPole066.Xi066 (-φ) (f (KWActual070.rot070 φ (KWActual070.rot070 θ z)))) = _
        rw [hshift]
    _ = ((2 * Real.pi)⁻¹ : ℝ) • ProbeC081.XiCLM081 θ
          (∫ φ in (0 : ℝ)..(2 * Real.pi), orbitIntegrand082 f z (φ + θ)) := by
        rw [(ProbeC081.XiCLM081 θ).intervalIntegral_comp_comm
          (hGs.intervalIntegrable 0 (2 * Real.pi))]
    _ = ((2 * Real.pi)⁻¹ : ℝ) • ProbeC081.XiCLM081 θ
          (∫ φ in (0 + θ)..(2 * Real.pi + θ), orbitIntegrand082 f z φ) := by
        rw [intervalIntegral.integral_comp_add_right (orbitIntegrand082 f z) θ]
    _ = ((2 * Real.pi)⁻¹ : ℝ) • ProbeC081.XiCLM081 θ
          (∫ φ in (0 : ℝ)..(2 * Real.pi), orbitIntegrand082 f z φ) := by
        rw [zero_add,
          window_shift082 (orbitIntegrand082 f z) hG (orbitIntegrand_periodic082 f z) θ]
    _ = KWPole066.Xi066 θ (KWProjection082.P082 f z) := hrhs.symm

/-- The covariance in exactly the shape the packet parent consumes. -/
theorem covariance_all082 (f : SpatialPoint → Fin 24 → ℂ) (hf : Continuous f) :
    ∀ (z : SpatialPoint) (θ : ℝ),
      KWProjection082.P082 f (KWActual070.rot070 θ z)
        = KWPole066.Xi066 θ (KWProjection082.P082 f z) :=
  fun z θ => covariance082 f hf z θ

/-! ## 4.  Item 3: idempotence. -/

theorem two_pi_ne_zero082 : (2 * Real.pi) ≠ 0 :=
  ne_of_gt (by positivity)

/-- **Item 3: idempotence.**  For a continuous field the frozen average is a projector.  No
continuity of `P082 f` is needed: the inner integrand is rewritten pointwise to a constant
before the integral is evaluated. -/
theorem idempotent082 (f : SpatialPoint → Fin 24 → ℂ) (hf : Continuous f) :
    KWProjection082.P082 (KWProjection082.P082 f) = KWProjection082.P082 f := by
  funext z
  have hfun : (fun φ : ℝ => KWPole066.Xi066 (-φ)
      (KWProjection082.P082 f (KWActual070.rot070 φ z)))
        = fun _ : ℝ => KWProjection082.P082 f z := by
    funext φ
    rw [covariance082 f hf z φ, KWProjectionConsumer081.xi_inverse081]
  show ((2 * Real.pi)⁻¹ : ℝ) • (∫ φ in (0 : ℝ)..(2 * Real.pi),
      KWPole066.Xi066 (-φ) (KWProjection082.P082 f (KWActual070.rot070 φ z)))
      = KWProjection082.P082 f z
  rw [hfun, intervalIntegral.integral_const, smul_smul, sub_zero,
    inv_mul_cancel₀ two_pi_ne_zero082, one_smul]

/-! ## 5.  Item 4: complex linearity on continuous inputs. -/

/-- **Item 4: complex linearity.**  On continuous inputs the frozen average is ℂ-linear.
Both integrability side conditions come from continuity, so no unrestricted additivity is
claimed. -/
theorem complex_linear082 (c : ℂ) (f g : SpatialPoint → Fin 24 → ℂ)
    (hf : Continuous f) (hg : Continuous g) (z : SpatialPoint) :
    KWProjection082.P082 (fun w => c • f w + g w) z
      = c • KWProjection082.P082 f z + KWProjection082.P082 g z := by
  have hFc : Continuous (orbitIntegrand082 f z) := continuous_orbitIntegrand082 f hf z
  have hGc : Continuous (orbitIntegrand082 g z) := continuous_orbitIntegrand082 g hg z
  have hsplit : (fun φ : ℝ => KWPole066.Xi066 (-φ)
      (c • f (KWActual070.rot070 φ z) + g (KWActual070.rot070 φ z)))
        = fun φ : ℝ => c • orbitIntegrand082 f z φ + orbitIntegrand082 g z φ := by
    funext φ
    exact KWProjectionConsumer081.xi_complex_linear081_restated (-φ) c
      (f (KWActual070.rot070 φ z)) (g (KWActual070.rot070 φ z))
  show ((2 * Real.pi)⁻¹ : ℝ) • (∫ φ in (0 : ℝ)..(2 * Real.pi),
      KWPole066.Xi066 (-φ)
        (c • f (KWActual070.rot070 φ z) + g (KWActual070.rot070 φ z)))
      = c • (((2 * Real.pi)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * Real.pi), orbitIntegrand082 f z φ)
        + ((2 * Real.pi)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * Real.pi), orbitIntegrand082 g z φ
  rw [hsplit, intervalIntegral.integral_add
      ((hFc.const_smul c).intervalIntegrable 0 (2 * Real.pi))
      (hGc.intervalIntegrable 0 (2 * Real.pi)),
    intervalIntegral.integral_smul, smul_add, smul_comm]

end KWAverage082

end
