import Input2WeightedPolar1542
import Input2LocalKnotMassGlobal324
set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set KWSeamm280 KWSzaHtail258
open scoped ENNReal
namespace MassTransport1544
theorem finite_mass_transport (c rho : ℝ) (hrho : 0 < rho) :
  let Sigma := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let sigma : Measure Sigma :=
    ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere).restrict
      {omega : Sigma | 0 < (omega : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}
  let K := Lp CValue 2 sigma
  let L := Lp K 2 (volume : Measure ℝ)
  let point : ℝ → Sigma → X3 := fun R omega j =>
    (if j = 0 then c else 0) + R * (omega : EuclideanSpace ℝ (Fin 3)) j
  let B : Set X3 :=
    {x | 0 < (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2 ∧
      (x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2 < (rho / 2) ^ 2}
  let law : (Carrier muX → L) → Prop := fun P =>
    ∀ g : Carrier muX, ∀ᵐ R ∂(volume : Measure ℝ),
      (((P g : ℝ → K) R) : Sigma → CValue) =ᵐ[sigma]
        (fun omega => if 0 < R ∧ R < rho then
          R • (g : X3 → CValue) (point R omega) else 0)
    ∀ P : Carrier muX →L[ℂ] L, law (fun g => P g) → ∀ g : Carrier muX,
      ∀ (hmass : (∫⁻ R in Ioo 0 (rho / 2), ENNReal.ofReal (‖(P g : ℝ → K) R‖ ^ 2 / R) ∂(volume : Measure ℝ)) < ⊤),
    IntegrableOn (fun x : X3 => ‖(g : X3 → CValue) x‖ ^ 2 / Real.sqrt ((x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2)) {x : X3 | 0 < Real.sqrt ((x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧ Real.sqrt ((x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2) < rho / 2} muX ∧
    Integrable (fun x : X3 =>
      ‖(g : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2)) muX ∧
    (∫ x : X3,
      ‖(g : X3 → CValue) x‖ ^ 2 /
        Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∂muX) ≤
      (∫ x in {x : X3 |
        0 < Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∧
        Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) < rho / 2},
        ‖(g : X3 → CValue) x‖ ^ 2 /
          Real.sqrt ((x 0 - c) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2) ∂muX) +
      (2 / rho) * ‖g‖ ^ 2 := by
  intro Sigma sigma K L point B law P hP g hmass
  have hsets : B = {x : X3 | 0 < Real.sqrt ((x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧ Real.sqrt ((x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2) < rho / 2} := by
    ext x
    change (0 < (x 0-c)^2+x 1^2+x 2^2 ∧ (x 0-c)^2+x 1^2+x 2^2 < (rho/2)^2) ↔ _
    simp only [Set.mem_setOf_eq]
    rw [Real.sqrt_pos, Real.sqrt_lt (by positivity) (by positivity)]
  have hid := Input2WeightedPolar1542.extended_inverse_radius_identity c rho hrho P hP g
  have hfinite : (∫⁻ x in {x : X3 | 0 < Real.sqrt ((x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧ Real.sqrt ((x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2) < rho / 2}, ENNReal.ofReal ((fun x : X3 => ‖(g : X3 → CValue) x‖ ^ 2 / Real.sqrt ((x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2)) x) ∂muX) < ⊤ := by
    rw [← hsets, ← hid]
    exact hmass
  have hn : Integrable (fun x : X3 => ‖(g : X3 → CValue) x‖ ^ 2) muX :=
    (Lp.memLp g).norm.integrable_sq
  have hr : Continuous (fun x : X3 => Real.sqrt ((x 0-c)^2+x 1^2+x 2^2)) :=
    Real.continuous_sqrt.comp (by fun_prop)
  have hm : AEStronglyMeasurable (fun x : X3 => ‖(g : X3 → CValue) x‖ ^ 2 / Real.sqrt ((x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2)) muX :=
    (hn.aestronglyMeasurable.aemeasurable.div hr.measurable.aemeasurable).aestronglyMeasurable
  have hlocal : IntegrableOn (fun x : X3 => ‖(g : X3 → CValue) x‖ ^ 2 / Real.sqrt ((x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2)) {x : X3 | 0 < Real.sqrt ((x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧ Real.sqrt ((x 0 - c) ^ 2 + x 1 ^ 2 + x 2 ^ 2) < rho / 2} muX :=
    (lintegral_ofReal_ne_top_iff_integrable hm.restrict
      (ae_of_all _ fun x => div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))).mp hfinite.ne
  exact ⟨hlocal, Input2LocalKnotMassGlobal324.global_inverse_radius_of_local g c rho hrho hlocal⟩

end MassTransport1544
