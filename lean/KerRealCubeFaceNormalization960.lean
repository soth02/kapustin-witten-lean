import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# KerReal N2N: the cube-face mass normalization (port of Written949 §3)

On `Face = Fin 2 → ℝ` with its coordinate product volume, the weight
`ρ⁻³ = 1 / √(1 + u² + v²)³` has mass `2π/3` on the square `[-1,1]²`, so the six
cube faces carry total normalized mass `6 · (1/(4π)) · (2π/3) = 1`.

Route (Written949 PROOF §3): with `ρ = √(1+u²+v²)` and `F(u,v) = arctan(uv/ρ)`,
`∂_u F = v/((1+u²)ρ)` and `∂_v ∂_u F = ρ⁻³`.  Transport the Pi volume to the
product volume (`volume_preserving_piFinTwo`), split by `setIntegral_prod`, and apply
interval FTC twice; the four corners give `4 · arctan(1/√3) = 4 · π/6`.
-/

set_option autoImplicit false
open MeasureTheory Set
namespace KerRealCubeFaceNormalization960
abbrev Face := Fin 2 → ℝ
noncomputable def square : Set Face := Set.Icc (fun _ => (-1 : ℝ)) (fun _ => 1)
noncomputable def weight (w : Face) : ℝ :=
  1 / (Real.sqrt (1 + (w 0)^2 + (w 1)^2))^3

/-- The weight on the product plane: `w2 u v = ρ(u,v)⁻³`. -/
noncomputable def w2 (u v : ℝ) : ℝ := 1 / (Real.sqrt (1 + u^2 + v^2))^3

/-- The mixed primitive `F(u,v) = arctan(uv/ρ)`. -/
noncomputable def F (u v : ℝ) : ℝ := Real.arctan (u * v / Real.sqrt (1 + u^2 + v^2))

/-- `∂_u F(u,v) = v / ((1+u²) ρ)`. -/
noncomputable def dF (u v : ℝ) : ℝ := v / ((1 + u^2) * Real.sqrt (1 + u^2 + v^2))

theorem rho_pos (u v : ℝ) : 0 < Real.sqrt (1 + u^2 + v^2) :=
  Real.sqrt_pos.2 (by positivity)

theorem rho_sq (u v : ℝ) : Real.sqrt (1 + u^2 + v^2) ^ 2 = 1 + u^2 + v^2 :=
  Real.sq_sqrt (by positivity)

/-! ### The two derivative identities (3.1) -/

theorem alg_u (u v r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = 1 + u^2 + v^2) :
    1 / (1 + (u * v / r) ^ 2) * ((1 * v * r - u * v * (2 * u / (2 * r))) / r ^ 2)
      = v / ((1 + u^2) * r) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hq : 0 < r ^ 2 + u ^ 2 * v ^ 2 := by positivity
  calc 1 / (1 + (u * v / r) ^ 2) * ((1 * v * r - u * v * (2 * u / (2 * r))) / r ^ 2)
      = v * (r ^ 2 - u ^ 2) / (r * (r ^ 2 + u ^ 2 * v ^ 2)) := by
        field_simp
        ring
    _ = v / ((1 + u^2) * r) := by
        rw [hr2]
        field_simp
        ring

theorem alg_v (u v r : ℝ) (hr : 0 < r) (hr2 : r ^ 2 = 1 + u^2 + v^2) :
    (1 * ((1 + u^2) * r) - v * ((1 + u^2) * (2 * v / (2 * r)))) / ((1 + u^2) * r) ^ 2
      = 1 / r ^ 3 := by
  have hr0 : r ≠ 0 := hr.ne'
  have hu : 0 < 1 + u ^ 2 := by positivity
  calc (1 * ((1 + u^2) * r) - v * ((1 + u^2) * (2 * v / (2 * r)))) / ((1 + u^2) * r) ^ 2
      = (1 + u^2) * (r ^ 2 - v ^ 2) / ((1 + u^2) ^ 2 * r ^ 3) := by
        field_simp
        ring
    _ = 1 / r ^ 3 := by
        rw [hr2]
        field_simp
        ring

/-- `∂_u F = v/((1+u²)ρ)`. -/
theorem hasDerivAt_F_u (u v : ℝ) : HasDerivAt (fun u => F u v) (dF u v) u := by
  have h1 : HasDerivAt (fun u : ℝ => 1 + u^2 + v^2) (2 * u) u :=
    (((hasDerivAt_pow 2 u).const_add 1).add_const (v^2)).congr_deriv (by norm_num)
  have h2 : HasDerivAt (fun u : ℝ => Real.sqrt (1 + u^2 + v^2))
      (2 * u / (2 * Real.sqrt (1 + u^2 + v^2))) u := h1.sqrt (by positivity)
  have h3 : HasDerivAt (fun u : ℝ => u * v) (1 * v) u := (hasDerivAt_id' u).mul_const v
  have h4 : HasDerivAt (fun u : ℝ => u * v / Real.sqrt (1 + u^2 + v^2))
      ((1 * v * Real.sqrt (1 + u^2 + v^2)
          - u * v * (2 * u / (2 * Real.sqrt (1 + u^2 + v^2))))
        / Real.sqrt (1 + u^2 + v^2) ^ 2) u := h3.div h2 (rho_pos u v).ne'
  exact h4.arctan.congr_deriv (alg_u u v _ (rho_pos u v) (rho_sq u v))

/-- `∂_v ∂_u F = ρ⁻³`. -/
theorem hasDerivAt_dF_v (u v : ℝ) : HasDerivAt (fun v => dF u v) (w2 u v) v := by
  have g1 : HasDerivAt (fun v : ℝ => 1 + u^2 + v^2) (2 * v) v :=
    ((hasDerivAt_pow 2 v).const_add (1 + u^2)).congr_deriv (by norm_num)
  have g2 : HasDerivAt (fun v : ℝ => Real.sqrt (1 + u^2 + v^2))
      (2 * v / (2 * Real.sqrt (1 + u^2 + v^2))) v := g1.sqrt (by positivity)
  have g3 : HasDerivAt (fun v : ℝ => (1 + u^2) * Real.sqrt (1 + u^2 + v^2))
      ((1 + u^2) * (2 * v / (2 * Real.sqrt (1 + u^2 + v^2)))) v := g2.const_mul (1 + u^2)
  have hne : (1 + u^2) * Real.sqrt (1 + u^2 + v^2) ≠ 0 :=
    (mul_pos (by positivity) (rho_pos u v)).ne'
  have g4 : HasDerivAt (fun v : ℝ => v / ((1 + u^2) * Real.sqrt (1 + u^2 + v^2)))
      ((1 * ((1 + u^2) * Real.sqrt (1 + u^2 + v^2))
          - v * ((1 + u^2) * (2 * v / (2 * Real.sqrt (1 + u^2 + v^2)))))
        / ((1 + u^2) * Real.sqrt (1 + u^2 + v^2)) ^ 2) v := (hasDerivAt_id' v).div g3 hne
  exact g4.congr_deriv (alg_v u v _ (rho_pos u v) (rho_sq u v))

/-! ### Continuity and integrability -/

theorem continuous_weight : Continuous weight := by
  unfold weight
  exact continuous_const.div ((Continuous.sqrt (by fun_prop)).pow 3)
    (fun w => (pow_pos (Real.sqrt_pos.2 (by positivity)) 3).ne')

theorem continuous_w2_prod : Continuous (fun p : ℝ × ℝ => w2 p.1 p.2) := by
  unfold w2
  exact continuous_const.div ((Continuous.sqrt (by fun_prop)).pow 3)
    (fun p => (pow_pos (rho_pos p.1 p.2) 3).ne')

theorem continuous_w2_right (u : ℝ) : Continuous (fun v => w2 u v) := by
  unfold w2
  exact continuous_const.div ((Continuous.sqrt (by fun_prop)).pow 3)
    (fun v => (pow_pos (rho_pos u v) 3).ne')

theorem continuous_dF_left (v : ℝ) : Continuous (fun u => dF u v) := by
  unfold dF
  exact continuous_const.div
    ((by fun_prop : Continuous fun u : ℝ => 1 + u^2).mul (Continuous.sqrt (by fun_prop)))
    (fun u => (mul_pos (by positivity) (rho_pos u v)).ne')

theorem weight_integrableOn : IntegrableOn weight square (volume : Measure Face) :=
  continuous_weight.continuousOn.integrableOn_compact isCompact_Icc

/-! ### Transport of the Pi volume to the product volume -/

theorem preimage_square :
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) ⁻¹' (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)
      = square := by
  ext x
  simp only [square, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, Pi.le_def,
    Fin.forall_fin_two, MeasurableEquiv.piFinTwo_apply]
  tauto

theorem transport (g : ℝ × ℝ → ℝ) :
    ∫ w in square, g (w 0, w 1) ∂(volume : Measure Face)
      = ∫ p in Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1, g p := by
  rw [← preimage_square]
  exact (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).setIntegral_preimage_emb
    (MeasurableEquiv.measurableEmbedding _) g _

/-! ### The two FTC applications and the corners -/

theorem inner_eval (u : ℝ) : ∫ v in Icc (-1:ℝ) 1, w2 u v = dF u 1 - dF u (-1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hasDerivAt_dF_v u v)
    ((continuous_w2_right u).intervalIntegrable _ _)

theorem outer_eval :
    ∫ u in Icc (-1:ℝ) 1, (dF u 1 - dF u (-1))
      = (F 1 1 - F 1 (-1)) - (F (-1) 1 - F (-1) (-1)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => F u 1 - F u (-1))
    (fun u _ => (hasDerivAt_F_u u 1).sub (hasDerivAt_F_u u (-1)))
    (((continuous_dF_left 1).sub (continuous_dF_left (-1))).intervalIntegrable _ _)

theorem arctan_inv_sqrt_three : Real.arctan (1 / Real.sqrt 3) = Real.pi / 6 := by
  rw [← Real.tan_pi_div_six, Real.arctan_tan] <;> linarith [Real.pi_pos]

theorem F_one_one : F 1 1 = Real.pi / 6 := by
  have h : (1:ℝ) * 1 / Real.sqrt (1 + 1^2 + 1^2) = 1 / Real.sqrt 3 := by
    rw [show (1:ℝ) + 1^2 + 1^2 = 3 by norm_num]; ring
  rw [F, h, arctan_inv_sqrt_three]

theorem F_one_neg : F 1 (-1) = -(Real.pi / 6) := by
  have h : (1:ℝ) * (-1) / Real.sqrt (1 + 1^2 + (-1)^2) = -(1 / Real.sqrt 3) := by
    rw [show (1:ℝ) + 1^2 + (-1)^2 = 3 by norm_num]; ring
  rw [F, h, Real.arctan_neg, arctan_inv_sqrt_three]

theorem F_neg_one : F (-1) 1 = -(Real.pi / 6) := by
  have h : (-1:ℝ) * 1 / Real.sqrt (1 + (-1)^2 + 1^2) = -(1 / Real.sqrt 3) := by
    rw [show (1:ℝ) + (-1)^2 + 1^2 = 3 by norm_num]; ring
  rw [F, h, Real.arctan_neg, arctan_inv_sqrt_three]

theorem F_neg_neg : F (-1) (-1) = Real.pi / 6 := by
  have h : (-1:ℝ) * (-1) / Real.sqrt (1 + (-1)^2 + (-1)^2) = 1 / Real.sqrt 3 := by
    rw [show (1:ℝ) + (-1)^2 + (-1)^2 = 3 by norm_num]; ring
  rw [F, h, arctan_inv_sqrt_three]

/-! ### The target statements -/

theorem cube_face_mass :
    IntegrableOn weight square (volume : Measure Face) ∧
    (∫ w in square, weight w ∂(volume : Measure Face)) = 2 * Real.pi / 3 := by
  refine ⟨weight_integrableOn, ?_⟩
  have hint : IntegrableOn (fun p : ℝ × ℝ => w2 p.1 p.2) (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    continuous_w2_prod.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  calc (∫ w in square, weight w ∂(volume : Measure Face))
      = ∫ p in Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1, w2 p.1 p.2 :=
        transport (fun p : ℝ × ℝ => w2 p.1 p.2)
    _ = ∫ u in Icc (-1:ℝ) 1, ∫ v in Icc (-1:ℝ) 1, w2 u v :=
        setIntegral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
          (fun p : ℝ × ℝ => w2 p.1 p.2) hint
    _ = ∫ u in Icc (-1:ℝ) 1, (dF u 1 - dF u (-1)) := by
        congr 1
        funext u
        exact inner_eval u
    _ = (F 1 1 - F 1 (-1)) - (F (-1) 1 - F (-1) (-1)) := outer_eval
    _ = 2 * Real.pi / 3 := by
        rw [F_one_one, F_one_neg, F_neg_one, F_neg_neg]
        ring

theorem six_faces_normalized :
    6 * (1 / (4 * Real.pi)) *
      (∫ w in square, weight w ∂(volume : Measure Face)) = 1 := by
  rw [cube_face_mass.2]
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring
end KerRealCubeFaceNormalization960
