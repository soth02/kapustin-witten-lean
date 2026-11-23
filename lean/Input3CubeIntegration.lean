import Input3CubeReconstruction
import Mathlib.MeasureTheory.Group.Integral
open MeasureTheory Set CubeOrthogonality1160
open scoped BigOperators ComplexConjugate
set_option autoImplicit false
noncomputable section
namespace Input3CubeTorus

noncomputable def torusMeasure : Measure Torus :=
  Measure.pi (fun _ : Fin 3 => (AddCircle.haarAddCircle : Measure UnitAddCircle))

theorem integral_of_cover (G : Torus → ℂ) (hG : Continuous G) (g : Tangent → ℂ)
    (he : ∀ x, G (unitCover x) = g ((6 : ℝ) • x)) :
    (∫ t, G t ∂torusMeasure) = (1/216 : ℂ) * ∫ r in Q 3, g r := by
  have h := Input3CubeHaar.unit_cover_preserves
  have hm : MeasurePreserving unitCover (volume.restrict (Q (1/2))) torusMeasure := h
  rw [← hm.map_eq, integral_map hm.measurable.aemeasurable hG.aestronglyMeasurable]
  simp_rw [he]
  exact Input3CubeHaar.scaled_cube_integral g

theorem cube_translate (f : Tangent → ℂ) (hf : Continuous f)
    (hp : ∀ x j, f (x + Pi.single j (6 : ℝ)) = f x) (z : Tangent) :
    (∫ r in Q 3, f (r + z)) = ∫ r in Q 3, f r := by
  let G := descended f hf hp
  let a := (6 : ℝ)⁻¹ • z
  have ha : (6 : ℝ) • a = z := smul_inv_smul₀ (by norm_num) z
  have h₁ := integral_of_cover G G.continuous f (descended_apply f hf hp)
  have h₂ := integral_of_cover (fun t => G (t + unitCover a))
    (G.continuous.comp (continuous_id.add continuous_const)) (fun r => f (r+z)) (by
      intro x
      change G (unitCover (x+a)) = _
      rw [descended_apply, smul_add, ha])
  haveI : torusMeasure.IsAddRightInvariant := by unfold torusMeasure; infer_instance
  rw [integral_add_right_eq_self, h₁] at h₂
  exact (mul_left_cancel₀ (by norm_num : (1 / 216 : ℂ) ≠ 0) h₂).symm

private theorem continuous_parseval (G : C(Torus,ℂ)) :
    HasSum (fun n => ‖UnitAddTorus.mFourierCoeff G n‖ ^ 2) (∫ t, ‖G t‖ ^ 2 ∂torusMeasure) := by
  let μ := torusMeasure
  haveI : IsFiniteMeasure μ := by dsimp [μ,torusMeasure]; infer_instance
  let g := G.toLp 2 μ ℂ
  have he : (fun t => g t) =ᵐ[μ] G := ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ G
  have hi : (∫ t, ‖g t‖ ^ 2 ∂μ) = ∫ t, ‖G t‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [he] with t ht
    rw [ht]
  have H := UnitAddTorus.hasSum_sq_mFourierCoeff g
  change HasSum _ (∫ t, ‖g t‖ ^ 2 ∂μ) at H
  rw [hi] at H
  apply H.congr_fun
  intro n
  rw [show UnitAddTorus.mFourierCoeff g n = UnitAddTorus.mFourierCoeff G n from
    UnitAddTorus.mFourierCoeff_toLp G n]

theorem cube_parseval (f : Tangent → ℂ) (hc : Continuous f)
    (hp : ∀ x j, f (x + Pi.single j (6 : ℝ)) = f x) :
    HasSum (fun n => ‖Input3SmoothPeriodicTests.coefficient f n‖ ^ 2)
      ((1/216 : ℝ) * ∫ r in Q 3, ‖f r‖ ^ 2) := by
  let G := descended f hc hp
  let b (n : Fin 3 → ℤ) := ‖UnitAddTorus.mFourierCoeff G n‖ ^ 2
  have H : HasSum b (∫ t, ‖G t‖ ^ 2 ∂torusMeasure) := continuous_parseval G
  have hr := ((Equiv.neg (Fin 3 → ℤ)).hasSum_iff (f := b)).2 H
  have hscaled := integral_of_cover (fun t => ((‖G t‖ ^ 2 : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (G.continuous.norm.pow 2)) (fun r => ((‖f r‖ ^ 2 : ℝ) : ℂ))
    (fun x => by simp only [G, descended_apply])
  rw [integral_complex_ofReal (f := fun t : Torus => ‖G t‖ ^ 2),
    integral_complex_ofReal (f := fun r : Tangent => ‖f r‖ ^ 2)] at hscaled
  have hs : (∫ t, ‖G t‖ ^ 2 ∂torusMeasure) = (1/216 : ℝ) * ∫ r in Q 3, ‖f r‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
    norm_num only [Complex.ofReal_ofNat]
    exact hscaled
  rw [← hs]
  apply hr.congr_fun
  intro n
  change _ = ‖UnitAddTorus.mFourierCoeff G (-n)‖ ^ 2
  rw [cube_coefficient]

end Input3CubeTorus
