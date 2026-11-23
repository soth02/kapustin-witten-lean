/-
Packet 084, lane B.  Properties of the FROZEN integer-winding orbit average
`KWInteger084.P084 m` for CONTINUOUS inputs `F : SpatialPoint → Fin 24 → ℂ`.

This is the packet-082 lane-C argument with `KWPole066.Xi066 (-φ)` replaced by the frozen
`KWInteger084.Xi084 m (-φ)`, plus the NEW orthogonality clause B4.  Nothing is assumed about
`F` beyond continuity; every integrability side condition comes from continuity on a compact
interval.  The `2π` window move is the ACCEPTED `KWAverage082.window_shift082`, used as is.

Lane A's action/character facts appear as EXPLICIT fully typed hypotheses (`hA1`, `hA2`,
`hA4`, `hA5`, `hAchar`); this module does not import lane A.  Everything else is proved here
from the accepted `KWProjectionAction081` / `KWProjectionConsumer081` / `KWPole066` suppliers.
-/
import IntegerData084
import ProjectionAverage082

set_option autoImplicit false

noncomputable section

namespace KWAverage084

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084
open scoped ContDiff

/-! ## 0.  The bundled continuous linear realisation, and continuity. -/

/-- The bundled continuous real-linear realisation of the frozen integer-winding action:
the physical exponential at the ORIGINAL angle, scaled by the integer phase. -/
noncomputable def XiCLM084 (m : ℤ) (θ : ℝ) : (Fin 24 → ℂ) →L[ℝ] (Fin 24 → ℂ) :=
  KWPole066.Phase066 ((m : ℝ) * θ) • (NormedSpace.exp ℝ (θ • KWPole066.Jc066))

theorem XiCLM084_apply (m : ℤ) (θ : ℝ) (X : Fin 24 → ℂ) :
    XiCLM084 m θ X = Xi084 m θ X := by
  have h : XiCLM084 m θ X
      = KWPole066.Phase066 ((m : ℝ) * θ) • (KWPole066.ExpU066 θ X) := rfl
  funext i
  rw [h]
  simp [Xi084, KWPole066.expU_eq_Uc066, mul_comm]

/-- Joint continuity of the frozen integer-winding action in the angle and the vector. -/
theorem continuous_xi084 {X : Type} [TopologicalSpace X] (m : ℤ) {a : X → ℝ}
    {g : X → Fin 24 → ℂ} (ha : Continuous a) (hg : Continuous g) :
    Continuous fun x => Xi084 m (a x) (g x) := by
  have hE : Continuous fun x : X => NormedSpace.exp ℝ (a x • KWPole066.Jc066) :=
    NormedSpace.exp_continuous.comp (ha.smul continuous_const)
  have hE' : Continuous fun x : X => KWPole066.ExpU066 (a x) (g x) := hE.clm_apply hg
  have hphase : Continuous fun x : X => KWPole066.Phase066 ((m : ℝ) * a x) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul ha)).mul continuous_const)
  have heq : (fun x : X => Xi084 m (a x) (g x))
      = fun x : X => fun i =>
          KWPole066.ExpU066 (a x) (g x) i * KWPole066.Phase066 ((m : ℝ) * a x) := by
    funext x i
    show KWPole066.Uc066 (a x) (g x) i * KWPole066.Phase066 ((m : ℝ) * a x) = _
    rw [KWPole066.expU_eq_Uc066]
  rw [heq]
  exact continuous_pi fun i => ((continuous_apply i).comp hE').mul hphase

/-! ## 1.  The orbit integrand: continuity, integrability, periodicity. -/

/-- The literal integrand of the frozen integer-winding average. -/
noncomputable def orbitIntegrand084 (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ)
    (z : SpatialPoint) (θ : ℝ) : Fin 24 → ℂ := Xi084 m (-θ) (F (rot070 θ z))

theorem continuous_orbitIntegrand084 (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ)
    (hF : Continuous F) (z : SpatialPoint) : Continuous (orbitIntegrand084 m F z) := by
  have hg : Continuous fun θ : ℝ => F (rot070 θ z) :=
    hF.comp (KWAverage082.continuous_rot082 z)
  exact continuous_xi084 m continuous_neg hg

/-- **B1: orbit integrability.** -/
theorem orbit_integrable084 (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ) (hF : Continuous F)
    (z : SpatialPoint) :
    IntervalIntegrable (fun θ : ℝ => Xi084 m (-θ) (F (rot070 θ z)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
  (continuous_orbitIntegrand084 m F hF z).intervalIntegrable 0 (2 * Real.pi)

/-- The same on an arbitrary window. -/
theorem orbit_integrable_interval084 (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ)
    (hF : Continuous F) (z : SpatialPoint) (u v : ℝ) :
    IntervalIntegrable (orbitIntegrand084 m F z) MeasureTheory.volume u v :=
  (continuous_orbitIntegrand084 m F hF z).intervalIntegrable u v

/-- The integrand is `2π`-periodic: both the rotation and the integer phase are. -/
theorem orbitIntegrand_periodic084
    (hA4 : ∀ (m : ℤ) (θ : ℝ) (X : Fin 24 → ℂ), Xi084 m (θ + 2 * Real.pi) X = Xi084 m θ X)
    (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ) (z : SpatialPoint) (θ : ℝ) :
    orbitIntegrand084 m F z (θ + 2 * Real.pi) = orbitIntegrand084 m F z θ := by
  have hr : rot070 (θ + 2 * Real.pi) z = rot070 θ z :=
    KWProjectionConsumer081.rot070_periodic081 θ z
  have hsc : -(θ + 2 * Real.pi) + 2 * Real.pi = -θ := by ring
  have hx : Xi084 m (-(θ + 2 * Real.pi)) (F (rot070 θ z))
      = Xi084 m (-θ) (F (rot070 θ z)) := by
    have h := hA4 m (-(θ + 2 * Real.pi)) (F (rot070 θ z))
    rw [hsc] at h
    exact h.symm
  show Xi084 m (-(θ + 2 * Real.pi)) (F (rot070 (θ + 2 * Real.pi) z))
      = Xi084 m (-θ) (F (rot070 θ z))
  rw [hr]
  exact hx

/-! ## 2.  B2: covariance. -/

/-- **B2: covariance.**  The frozen integer-winding average intertwines the literal rotation
with the WHOLE frozen action `Xi084 m θ`. -/
theorem covariance084
    (hA1 : ∀ (m : ℤ) (θ φ : ℝ) (X : Fin 24 → ℂ), Xi084 m θ (Xi084 m φ X) = Xi084 m (θ + φ) X)
    (hA4 : ∀ (m : ℤ) (θ : ℝ) (X : Fin 24 → ℂ), Xi084 m (θ + 2 * Real.pi) X = Xi084 m θ X)
    (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ) (hF : Continuous F) (z : SpatialPoint) (θ : ℝ) :
    P084 m F (rot070 θ z) = Xi084 m θ (P084 m F z) := by
  have hG : Continuous (orbitIntegrand084 m F z) := continuous_orbitIntegrand084 m F hF z
  have hGs : Continuous fun φ : ℝ => orbitIntegrand084 m F z (φ + θ) :=
    hG.comp (continuous_id.add continuous_const)
  have hshift :
      (fun φ : ℝ => Xi084 m (-φ) (F (rot070 φ (rot070 θ z))))
        = fun φ : ℝ => XiCLM084 m θ (orbitIntegrand084 m F z (φ + θ)) := by
    funext φ
    have hr : rot070 (φ + θ) z = rot070 φ (rot070 θ z) :=
      KWProjectionConsumer081.rot070_add081 φ θ z
    have hsc : θ + -(φ + θ) = -φ := by ring
    have hxi : Xi084 m θ (Xi084 m (-(φ + θ)) (F (rot070 (φ + θ) z)))
        = Xi084 m (-φ) (F (rot070 φ (rot070 θ z))) := by
      rw [hA1, hsc, hr]
    rw [XiCLM084_apply]
    exact hxi.symm
  have hrhs : Xi084 m θ (P084 m F z)
      = ((2 * Real.pi)⁻¹ : ℝ) • XiCLM084 m θ
          (∫ φ in (0 : ℝ)..(2 * Real.pi), orbitIntegrand084 m F z φ) := by
    have hP : P084 m F z
        = ((2 * Real.pi)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * Real.pi), orbitIntegrand084 m F z φ := rfl
    rw [hP, ← XiCLM084_apply, map_smul]
  calc P084 m F (rot070 θ z)
      = ((2 * Real.pi)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
          XiCLM084 m θ (orbitIntegrand084 m F z (φ + θ)) := by
        show ((2 * Real.pi)⁻¹ : ℝ) • (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Xi084 m (-φ) (F (rot070 φ (rot070 θ z)))) = _
        rw [hshift]
    _ = ((2 * Real.pi)⁻¹ : ℝ) • XiCLM084 m θ
          (∫ φ in (0 : ℝ)..(2 * Real.pi), orbitIntegrand084 m F z (φ + θ)) := by
        rw [(XiCLM084 m θ).intervalIntegral_comp_comm
          (hGs.intervalIntegrable 0 (2 * Real.pi))]
    _ = ((2 * Real.pi)⁻¹ : ℝ) • XiCLM084 m θ
          (∫ φ in (0 + θ)..(2 * Real.pi + θ), orbitIntegrand084 m F z φ) := by
        rw [intervalIntegral.integral_comp_add_right (orbitIntegrand084 m F z) θ]
    _ = ((2 * Real.pi)⁻¹ : ℝ) • XiCLM084 m θ
          (∫ φ in (0 : ℝ)..(2 * Real.pi), orbitIntegrand084 m F z φ) := by
        rw [zero_add, KWAverage082.window_shift082 (orbitIntegrand084 m F z) hG
          (orbitIntegrand_periodic084 hA4 m F z) θ]
    _ = Xi084 m θ (P084 m F z) := hrhs.symm

/-- The covariance in the shape the parent consumes. -/
theorem covariance_all084
    (hA1 : ∀ (m : ℤ) (θ φ : ℝ) (X : Fin 24 → ℂ), Xi084 m θ (Xi084 m φ X) = Xi084 m (θ + φ) X)
    (hA4 : ∀ (m : ℤ) (θ : ℝ) (X : Fin 24 → ℂ), Xi084 m (θ + 2 * Real.pi) X = Xi084 m θ X)
    (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ) (hF : Continuous F) :
    ∀ (z : SpatialPoint) (θ : ℝ), P084 m F (rot070 θ z) = Xi084 m θ (P084 m F z) :=
  fun z θ => covariance084 hA1 hA4 m F hF z θ

/-! ## 3.  B3: complex linearity on continuous inputs. -/

theorem two_pi_ne_zero084 : (2 * Real.pi) ≠ 0 := ne_of_gt (by positivity)

/-- **B3: complex linearity.** -/
theorem linear084
    (hA5 : ∀ (m : ℤ) (θ : ℝ) (c : ℂ) (u v : Fin 24 → ℂ),
      Xi084 m θ (c • u + v) = c • Xi084 m θ u + Xi084 m θ v)
    (m : ℤ) (c : ℂ) (F G : SpatialPoint → Fin 24 → ℂ)
    (hF : Continuous F) (hG : Continuous G) :
    P084 m (fun z => c • F z + G z) = fun z => c • P084 m F z + P084 m G z := by
  funext z
  have hFc : Continuous (orbitIntegrand084 m F z) := continuous_orbitIntegrand084 m F hF z
  have hGc : Continuous (orbitIntegrand084 m G z) := continuous_orbitIntegrand084 m G hG z
  have hsplit : (fun φ : ℝ => Xi084 m (-φ) (c • F (rot070 φ z) + G (rot070 φ z)))
      = fun φ : ℝ => c • orbitIntegrand084 m F z φ + orbitIntegrand084 m G z φ := by
    funext φ
    exact hA5 m (-φ) c (F (rot070 φ z)) (G (rot070 φ z))
  show ((2 * Real.pi)⁻¹ : ℝ) • (∫ φ in (0 : ℝ)..(2 * Real.pi),
      Xi084 m (-φ) (c • F (rot070 φ z) + G (rot070 φ z)))
      = c • (((2 * Real.pi)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * Real.pi), orbitIntegrand084 m F z φ)
        + ((2 * Real.pi)⁻¹ : ℝ) • ∫ φ in (0 : ℝ)..(2 * Real.pi), orbitIntegrand084 m G z φ
  rw [hsplit, intervalIntegral.integral_add
      ((hFc.const_smul c).intervalIntegrable 0 (2 * Real.pi))
      (hGc.intervalIntegrable 0 (2 * Real.pi)),
    intervalIntegral.integral_smul, smul_add, smul_comm]

/-! ## 4.  B4: the orthogonality / composition law. -/

/-- The MIXED composition law: the winding-`m` inverse action applied to a winding-`n` vector
leaves the physical frame alone and returns the pure character `Phase066 ((n-m)θ)`.  Proved
from the accepted rotation group law, its complex homogeneity and the accepted phase
additivity; no lane-A hypothesis is used. -/
theorem xi_mixed084 (m n : ℤ) (θ : ℝ) (W : Fin 24 → ℂ) :
    Xi084 m (-θ) (Xi084 n θ W)
      = fun i => W i * KWPole066.Phase066 (((n - m : ℤ) : ℝ) * θ) := by
  have hsplit : Xi084 n θ W = KWPole066.Phase066 ((n : ℝ) * θ) • KWPole066.Uc066 θ W := by
    funext j
    show KWPole066.Uc066 θ W j * KWPole066.Phase066 ((n : ℝ) * θ) = _
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  have hzero : (-θ) + θ = 0 := by ring
  have hU : KWPole066.Uc066 (-θ) (KWPole066.Uc066 θ W) = W := by
    rw [← KWProjectionAction081.uc_add081, hzero, KWPole066.Uc066_zero066]
  have hph : KWPole066.Phase066 (((n - m : ℤ) : ℝ) * θ)
      = KWPole066.Phase066 ((n : ℝ) * θ) * KWPole066.Phase066 ((m : ℝ) * (-θ)) := by
    rw [← KWProjectionAction081.phase_add081]
    congr 1
    push_cast
    ring
  funext i
  show KWPole066.Uc066 (-θ) (Xi084 n θ W) i * KWPole066.Phase066 ((m : ℝ) * (-θ)) = _
  rw [hsplit, KWProjectionAction081.uc_smul081, hU, hph, Pi.smul_apply, smul_eq_mul]
  ring

/-- **B4: composition / orthogonality.**  Two different integer windings annihilate; equal
windings give idempotence.  Uniform proof through the character integral at `k = n - m`. -/
theorem compose084
    (hA1 : ∀ (m : ℤ) (θ φ : ℝ) (X : Fin 24 → ℂ), Xi084 m θ (Xi084 m φ X) = Xi084 m (θ + φ) X)
    (hA4 : ∀ (m : ℤ) (θ : ℝ) (X : Fin 24 → ℂ), Xi084 m (θ + 2 * Real.pi) X = Xi084 m θ X)
    (hAchar : ∀ k : ℤ, ∫ θ in (0 : ℝ)..(2 * Real.pi), KWPole066.Phase066 ((k : ℝ) * θ)
      = if k = 0 then (2 * Real.pi : ℂ) else 0)
    (m n : ℤ) (F : SpatialPoint → Fin 24 → ℂ) (hF : Continuous F) :
    P084 m (P084 n F) = if m = n then P084 n F else 0 := by
  funext z
  have hcov : ∀ θ : ℝ, P084 n F (rot070 θ z) = Xi084 n θ (P084 n F z) :=
    fun θ => covariance084 hA1 hA4 n F hF z θ
  have hfun : (fun θ : ℝ => Xi084 m (-θ) (P084 n F (rot070 θ z)))
      = fun θ : ℝ =>
          KWPole066.Phase066 (((n - m : ℤ) : ℝ) * θ) • (P084 n F z) := by
    funext θ
    rw [hcov θ, xi_mixed084]
    funext i
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]
  have hP : P084 m (P084 n F) z
      = ((2 * Real.pi)⁻¹ : ℝ) • ∫ θ in (0 : ℝ)..(2 * Real.pi),
          Xi084 m (-θ) (P084 n F (rot070 θ z)) := rfl
  rw [hP, hfun, intervalIntegral.integral_smul_const, hAchar (n - m)]
  by_cases hmn : m = n
  · subst hmn
    have hk : (m : ℤ) - m = 0 := sub_self m
    rw [hk, if_pos rfl, if_pos rfl]
    have hpiC : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    funext i
    have hcast : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * (Real.pi : ℂ))⁻¹ := by push_cast; ring
    have hgoal : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) * ((2 * (Real.pi : ℂ)) * P084 m F z i)
        = P084 m F z i := by
      rw [hcast, inv_mul_cancel_left₀ hpiC]
    simpa only [Pi.smul_apply, smul_eq_mul, Complex.real_smul] using hgoal
  · have hk : (n : ℤ) - m ≠ 0 := sub_ne_zero_of_ne (fun h => hmn h.symm)
    rw [if_neg hk, if_neg hmn, zero_smul, smul_zero]
    rfl

/-! ## 5.  B5: the one-radius retraction. -/

/-- The inverse action, from the two lane-A action laws. -/
theorem xi_inv084
    (hA1 : ∀ (m : ℤ) (θ φ : ℝ) (X : Fin 24 → ℂ), Xi084 m θ (Xi084 m φ X) = Xi084 m (θ + φ) X)
    (hA2 : ∀ (m : ℤ) (X : Fin 24 → ℂ), Xi084 m 0 X = X)
    (m : ℤ) (θ : ℝ) (X : Fin 24 → ℂ) : Xi084 m (-θ) (Xi084 m θ X) = X := by
  have hzero : (-θ) + θ = 0 := by ring
  rw [hA1, hzero]
  exact hA2 m X

/-- The projected trace IS the average: pure unpacking round trip. -/
theorem X070_pairProj084 (m : ℤ) (p : Pair084) (r : ℝ) (n : SpatialPoint) :
    X070 (pairProj084 m p).1 (pairProj084 m p).2 r n
      = P084 m (complexAt070 p.1 p.2) (fun i => r * n i) :=
  KWProjectionConsumer081.complexAt_unpack081
    (P084 m (complexAt070 p.1 p.2)) (fun i => r * n i)

/-- **B5: the one-radius retraction.**  If the INPUT pair already obeys the winding-`m` mode
law at the single radius `r`, the winding-`m` average returns the input trace at every upper
unit direction, the pole included.  No smoothness, support or continuity hypothesis. -/
theorem retract084
    (hA1 : ∀ (m : ℤ) (θ φ : ℝ) (X : Fin 24 → ℂ), Xi084 m θ (Xi084 m φ X) = Xi084 m (θ + φ) X)
    (hA2 : ∀ (m : ℤ) (X : Fin 24 → ℂ), Xi084 m 0 X = X)
    (m : ℤ) (p : Pair084) (r : ℝ) (hm : Mode084 m p r) :
    ∀ n : SpatialPoint, (∑ i, n i ^ 2) = 1 → 0 < n 2 →
      X070 (pairProj084 m p).1 (pairProj084 m p).2 r n = X070 p.1 p.2 r n := by
  intro n hn hpos
  have hx : ∀ φ : ℝ,
      Xi084 m (-φ) (complexAt070 p.1 p.2 (rot070 φ (fun i => r * n i)))
        = X070 p.1 p.2 r n := by
    intro φ
    have hrot : rot070 φ (fun i => r * n i) = (fun i => r * rot070 φ n i) :=
      (KWProjectionConsumer081.rot070_smul081 r φ n).symm
    rw [hrot]
    have hstep : X070 p.1 p.2 r (rot070 φ n) = Xi084 m φ (X070 p.1 p.2 r n) := hm n hn hpos φ
    show Xi084 m (-φ) (X070 p.1 p.2 r (rot070 φ n)) = X070 p.1 p.2 r n
    rw [hstep, xi_inv084 hA1 hA2]
  rw [X070_pairProj084, P084]
  have hcongr :
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
          Xi084 m (-φ) (complexAt070 p.1 p.2 (rot070 φ (fun i => r * n i))))
        = ∫ _φ in (0 : ℝ)..(2 * Real.pi), X070 p.1 p.2 r n :=
    intervalIntegral.integral_congr (fun φ _ => hx φ)
  rw [hcongr, intervalIntegral.integral_const, smul_smul, sub_zero,
    inv_mul_cancel₀ two_pi_ne_zero084, one_smul]

end KWAverage084

end
