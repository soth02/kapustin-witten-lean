import Input2HchartHtrans489
import Input2HchartHbox489
import SphereFormula1437

set_option autoImplicit false
open MeasureTheory Metric
open scoped ENNReal
namespace Input2HchartFinal489
abbrev E := EuclideanSpace ℝ (Fin 3)
noncomputable def Q (b θ : ℝ) : E :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm
    (![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])
noncomputable def cap (g : E → ℝ≥0∞) (x : E) : ℝ≥0∞ :=
  {x : E | 0 < x 2}.indicator (fun x => g (‖x‖⁻¹ • x)) x
theorem cap_measurable (g : E → ℝ≥0∞) (hg : Measurable g) : Measurable (cap g) := by
  exact (hg.comp (measurable_id.norm.inv.smul measurable_id)).indicator
    (measurableSet_lt measurable_const ((continuous_apply 2).comp
      (PiLp.continuous_equiv 2 (fun _ : Fin 3 => ℝ))).measurable)
theorem normalize_unit (x : E) (hx : ‖x‖ = 1) : ‖x‖⁻¹ • x = x := by simp [hx]
theorem cap_unit (g : E → ℝ≥0∞) (x : E) (hx : ‖x‖ = 1) :
    cap g x = if 0 < x 2 then g x else 0 := by
  simp [cap, Set.indicator, hx]
theorem cap_hom (g : E → ℝ≥0∞) (n : sphere (0 : E) 1) (r : ℝ) (hr : 0 < r) :
    cap g (r • (n : E)) = cap g n := by
  have hn : ‖(n : E)‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
  have hnorm : ‖r • (n : E)‖ = r := by rw [norm_smul, hn, Real.norm_eq_abs, abs_of_pos hr, mul_one]
  have hcoord : (r • (n : E)) 2 = r * (n : E) 2 := rfl
  simp only [cap, Set.indicator, Set.mem_setOf_eq, hnorm, hn, inv_one, one_smul,
    smul_smul, inv_mul_cancel₀ hr.ne', hcoord, one_smul, mul_pos_iff_of_pos_left hr]

theorem hchart_sigmaPlus_pi (g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ n, g (n : EuclideanSpace ℝ (Fin 3)) ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}) =
      ∫⁻ b in Set.Ioo (0 : ℝ) 1, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        g ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
          (![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) := by
  have hm := cap_measurable g hg
  have H := Input2Archimedes418.toSphere_lintegral_archimedes (cap g) (cap_hom g)
    (Input2HchartHtrans489.htrans_of_measurable (cap g) hm (cap_hom g))
    (Input2HchartHbox489.hbox_of_measurable (cap g) hm) Input2HchartHbox489.hrad_eq
  have hs : MeasurableSet {n : sphere (0 : E) 1 | 0 < (n : E) 2} :=
    measurableSet_lt measurable_const ((measurable_pi_apply 2).comp measurable_subtype_coe)
  have lhs : (∫⁻ n, cap g (n : E) ∂(volume : Measure E).toSphere) =
      ∫⁻ n, g (n : E) ∂((volume : Measure E).toSphere.restrict {n : sphere (0 : E) 1 | 0 < (n : E) 2}) := by
    rw [← lintegral_indicator hs]
    apply lintegral_congr
    intro n
    rw [cap_unit g n (mem_sphere_zero_iff_norm.mp n.property)]
    rfl
  rw [lhs] at H
  change _ = ∫⁻ b in Set.Ioo (0 : ℝ) 1, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g (Q b θ)
  rw [H]
  have key : (∫⁻ b in Set.Ioo (-1 : ℝ) 1, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, cap g (Q b θ)) =
      ∫⁻ b in Set.Ioo (-1 : ℝ) 1, (Set.Ioi (0 : ℝ)).indicator
        (fun b => ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, g (Q b θ)) b := by
    apply setLIntegral_congr_fun measurableSet_Ioo
    apply Filter.Eventually.of_forall
    intro b hb
    have hb2 : b ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
    have hq (θ : ℝ) : ‖Q b θ‖ = 1 := mem_sphere_zero_iff_norm.mp
      (Input2Archimedes418.SphereFormula1437.chart_mem_sphere b θ hb2)
    have hc (θ : ℝ) : Q b θ 2 = b := rfl
    by_cases h : 0 < b
    · rw [Set.indicator_of_mem (show b ∈ Set.Ioi (0 : ℝ) from h)]
      apply lintegral_congr
      intro θ
      rw [cap_unit g _ (hq θ), hc]
      simp [h]
    · rw [Set.indicator_of_not_mem (show b ∉ Set.Ioi (0 : ℝ) from h)]
      have hz : (fun θ => cap g (Q b θ)) = fun _ => 0 := by
        funext θ
        rw [cap_unit g _ (hq θ), hc]
        simp [h]
      rw [hz, lintegral_zero]
  change (∫⁻ b in Set.Ioo (-1 : ℝ) 1, ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi, cap g (Q b θ)) = _
  rw [key, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have hi : Set.Ioi (0 : ℝ) ∩ Set.Ioo (-1 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext b
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioo]
    constructor
    · exact fun h => ⟨h.1, h.2.2⟩
    · exact fun h => ⟨h.1, by linarith [h.1], h.2⟩
  rw [hi]
end Input2HchartFinal489
