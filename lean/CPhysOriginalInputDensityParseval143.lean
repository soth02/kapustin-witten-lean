import CPhysOriginalMassParseval132
import CPhysOriginalRadialParseval135
import CPhysOriginalHeightParseval137
import CPhysOriginalAngularParseval137
import CPhysSourceValueSmooth114
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Matrix ENNReal
namespace CPhysOriginalInputDensityParseval143
/-- The literal IEP chart is jointly continuous in (log-radius, height, angle). -/
theorem chart_continuous :
    Continuous (fun x : ℝ × ℝ × ℝ =>
      (Real.exp x.1 • ![Real.sqrt (1 - x.2.1 ^ 2) * Real.cos x.2.2,
        Real.sqrt (1 - x.2.1 ^ 2) * Real.sin x.2.2, x.2.1] :
          KWA3StaticSlices.SpatialPoint)) := by
  have h1 : Continuous (fun x : ℝ × ℝ × ℝ =>
      Real.sqrt (1 - x.2.1 ^ 2) * Real.cos x.2.2) := by fun_prop
  have h2 : Continuous (fun x : ℝ × ℝ × ℝ =>
      Real.sqrt (1 - x.2.1 ^ 2) * Real.sin x.2.2) := by fun_prop
  have h3 : Continuous (fun x : ℝ × ℝ × ℝ => x.2.1) := by fun_prop
  exact (Real.continuous_exp.comp continuous_fst).smul
    (h1.matrixVecCons (h2.matrixVecCons (h3.matrixVecCons continuous_const)))

/-- Each literal chart coordinate F_k is jointly continuous; smoothness is inherited from hv. -/
theorem chart_field_continuous
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v) (k : Fin 24) :
    Continuous (fun x : ℝ × ℝ × ℝ =>
      Real.exp (x.1 / 2) * KWCPhys363.sourceValue v
        (Real.exp x.1 • ![Real.sqrt (1 - x.2.1 ^ 2) * Real.cos x.2.2,
          Real.sqrt (1 - x.2.1 ^ 2) * Real.sin x.2.2, x.2.1]) k) :=
  (Real.continuous_exp.comp (continuous_fst.div_const 2)).mul
    ((CPhysOriginalRadialParseval135.source_contDiff v hv k).continuous.comp chart_continuous)

/-- Fixed-height radial derivative section: measurable in the angle. -/
theorem measurable_radial_section (G : ℝ → ℝ → ℝ → ℝ)
    (hG : Continuous (fun x : ℝ × ℝ × ℝ => G x.1 x.2.1 x.2.2)) (t z : ℝ) :
    Measurable (fun φ : ℝ => deriv (fun u => G u z φ) t) := by
  have g : Continuous (fun q : ℝ × ℝ => (q.2, (z, q.1))) := by fun_prop
  have hc : Continuous (Function.uncurry (fun (φ : ℝ) (u : ℝ) => G u z φ)) := hG.comp g
  have gt : Measurable (fun φ : ℝ => (φ, t)) := measurable_id.prodMk measurable_const
  exact (measurable_deriv_with_param hc).comp gt

/-- Fixed-radius height derivative section: measurable in the angle. -/
theorem measurable_height_section (G : ℝ → ℝ → ℝ → ℝ)
    (hG : Continuous (fun x : ℝ × ℝ × ℝ => G x.1 x.2.1 x.2.2)) (t z : ℝ) :
    Measurable (fun φ : ℝ => deriv (fun w => G t w φ) z) := by
  have g : Continuous (fun q : ℝ × ℝ => (t, (q.2, q.1))) := by fun_prop
  have hc : Continuous (Function.uncurry (fun (φ : ℝ) (w : ℝ) => G t w φ)) := hG.comp g
  have gt : Measurable (fun φ : ℝ => (φ, z)) := measurable_id.prodMk measurable_const
  exact (measurable_deriv_with_param hc).comp gt

/-- Fixed (t,z) value section: measurable in the angle. -/
theorem measurable_value_section (G : ℝ → ℝ → ℝ → ℝ)
    (hG : Continuous (fun x : ℝ × ℝ × ℝ => G x.1 x.2.1 x.2.2)) (t z : ℝ) :
    Measurable (fun φ : ℝ => G t z φ) := by
  have g : Continuous (fun φ : ℝ => (t, (z, φ))) := by fun_prop
  exact (hG.comp g).measurable

/-- Splitting one coordinate's four nonnegative real terms, with positive finite weights. -/
theorem ofReal_four_split (a b c d z P : ℝ) (hP : 0 < P) (hz : 0 < z ^ 2) :
    ENNReal.ofReal (a ^ 2 + P * b ^ 2 + c ^ 2 / P + (d / z) ^ 2) =
      ENNReal.ofReal (a ^ 2) + (ENNReal.ofReal P * ENNReal.ofReal (b ^ 2) +
        (ENNReal.ofReal P⁻¹ * ENNReal.ofReal (c ^ 2) +
          ENNReal.ofReal (z ^ 2)⁻¹ * ENNReal.ofReal (d ^ 2))) := by
  have p0 := hP.le
  have i0 := inv_nonneg.2 hP.le
  have z0 := inv_nonneg.2 hz.le
  have e : a ^ 2 + P * b ^ 2 + c ^ 2 / P + (d / z) ^ 2 =
      a ^ 2 + (P * b ^ 2 + (P⁻¹ * c ^ 2 + (z ^ 2)⁻¹ * d ^ 2)) := by ring
  rw [e, ENNReal.ofReal_add (sq_nonneg _)
      (add_nonneg (mul_nonneg p0 (sq_nonneg _))
        (add_nonneg (mul_nonneg i0 (sq_nonneg _)) (mul_nonneg z0 (sq_nonneg _)))),
    ENNReal.ofReal_add (mul_nonneg p0 (sq_nonneg _))
      (add_nonneg (mul_nonneg i0 (sq_nonneg _)) (mul_nonneg z0 (sq_nonneg _))),
    ENNReal.ofReal_add (mul_nonneg i0 (sq_nonneg _)) (mul_nonneg z0 (sq_nonneg _)),
    ENNReal.ofReal_mul p0, ENNReal.ofReal_mul i0, ENNReal.ofReal_mul z0]

/-- Splitting the mode density's three weighted nonnegative terms. -/
theorem ofReal_three_split (B C D z P : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hP : 0 < P) (hz : 0 < z ^ 2) :
    ENNReal.ofReal (P * B + C / P + D / z ^ 2) =
      ENNReal.ofReal P * ENNReal.ofReal B +
        (ENNReal.ofReal P⁻¹ * ENNReal.ofReal C + ENNReal.ofReal (z ^ 2)⁻¹ * ENNReal.ofReal D) := by
  have p0 := hP.le
  have i0 := inv_nonneg.2 hP.le
  have z0 := inv_nonneg.2 hz.le
  have e : P * B + C / P + D / z ^ 2 = P * B + (P⁻¹ * C + (z ^ 2)⁻¹ * D) := by ring
  rw [e, ENNReal.ofReal_add (mul_nonneg p0 hB)
      (add_nonneg (mul_nonneg i0 hC) (mul_nonneg z0 hD)),
    ENNReal.ofReal_add (mul_nonneg i0 hC) (mul_nonneg z0 hD),
    ENNReal.ofReal_mul p0, ENNReal.ofReal_mul i0, ENNReal.ofReal_mul z0]

theorem square_nonneg (w : KWCPhys363.C24) : 0 ≤ KWCPhys363.square w :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- PRM's complex mass square of the real chart vector is the sum of real squares. -/
theorem ofReal_square_real (x : Fin 24 → ℝ) :
    ENNReal.ofReal (KWCPhys363.square (fun k => (x k : ℂ))) =
      ∑ k : Fin 24, ENNReal.ofReal ((x k) ^ 2) := by
  unfold KWCPhys363.square
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => sq_nonneg _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem original_input_density_parseval
    (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (t : ℝ) (h : KWCPhys363.Height) (hh : (h : ℝ) < 1) :
    let Φ : ℝ → ℝ → ℝ → KWA3StaticSlices.SpatialPoint := fun u z φ =>
      Real.exp u • ![Real.sqrt (1 - z ^ 2) * Real.cos φ,
        Real.sqrt (1 - z ^ 2) * Real.sin φ, z]
    let F : Fin 24 → ℝ → ℝ → ℝ → ℝ := fun k u z φ =>
      Real.exp (u / 2) * KWCPhys363.sourceValue v (Φ u z φ) k
    let ρ : ℤ → ℝ → ℝ → ℝ≥0∞ := fun n u z =>
      ENNReal.ofReal (KWCPhys363.square
        (KWCPhys363.radialDeriv v n u z -
          (1 / 2 : ℂ) • KWCPhys363.extend (KWCPhys363.prof v n u) z)) +
        ENNReal.ofReal
          (KWCPhys363.p z *
              KWCPhys363.square (KWCPhys363.heightDeriv (KWCPhys363.prof v n u) z) +
            KWCPhys363.square (KWCPhys363.angular n (KWCPhys363.prof v n u) z) /
              KWCPhys363.p z +
            KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n u) z) / z ^ 2)
    (∫⁻ φ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        ∑ k : Fin 24, ENNReal.ofReal
          ((deriv (fun u => F k u (h : ℝ) φ) t - F k t (h : ℝ) φ / 2) ^ 2 +
            (1 - (h : ℝ) ^ 2) * (deriv (fun z => F k t z φ) (h : ℝ)) ^ 2 +
            (deriv (fun α => F k t (h : ℝ) α) φ) ^ 2 / (1 - (h : ℝ) ^ 2) +
            (F k t (h : ℝ) φ / (h : ℝ)) ^ 2)) =
      ∑' n : ℤ, ρ n t (h : ℝ) := by
  intro Φ F ρ
  have h0 : 0 < (h : ℝ) := h.2.1
  have hpos : 0 < 1 - (h : ℝ) ^ 2 := by nlinarith
  have hp' : KWCPhys363.p (h : ℝ) = 1 - (h : ℝ) ^ 2 := rfl
  have hz : 0 < (h : ℝ) ^ 2 := pow_pos h0 2
  have hF : ∀ k : Fin 24, Continuous (fun x : ℝ × ℝ × ℝ => F k x.1 x.2.1 x.2.2) :=
    fun k => chart_field_continuous v hv k
  -- pointwise split inside the finite coordinate sum
  have hpt : ∀ φ : ℝ,
      (∑ k : Fin 24, ENNReal.ofReal
          ((deriv (fun u => F k u (h : ℝ) φ) t - F k t (h : ℝ) φ / 2) ^ 2 +
            (1 - (h : ℝ) ^ 2) * (deriv (fun z => F k t z φ) (h : ℝ)) ^ 2 +
            (deriv (fun α => F k t (h : ℝ) α) φ) ^ 2 / (1 - (h : ℝ) ^ 2) +
            (F k t (h : ℝ) φ / (h : ℝ)) ^ 2)) =
        (∑ k : Fin 24, ENNReal.ofReal
            ((deriv (fun u => F k u (h : ℝ) φ) t - F k t (h : ℝ) φ / 2) ^ 2)) +
          (ENNReal.ofReal (1 - (h : ℝ) ^ 2) *
              ∑ k : Fin 24, ENNReal.ofReal ((deriv (fun z => F k t z φ) (h : ℝ)) ^ 2) +
            (ENNReal.ofReal (1 - (h : ℝ) ^ 2)⁻¹ *
                ∑ k : Fin 24, ENNReal.ofReal ((deriv (fun α => F k t (h : ℝ) α) φ) ^ 2) +
              ENNReal.ofReal ((h : ℝ) ^ 2)⁻¹ *
                ∑ k : Fin 24, ENNReal.ofReal ((F k t (h : ℝ) φ) ^ 2))) := by
    intro φ
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => ofReal_four_split _ _ _ _ _ _ hpos hz
  -- split the angular lintegral: three measurable summands and finite weights
  have m1 : Measurable (fun φ : ℝ => ∑ k : Fin 24, ENNReal.ofReal
      ((deriv (fun u => F k u (h : ℝ) φ) t - F k t (h : ℝ) φ / 2) ^ 2)) :=
    Finset.measurable_sum _ fun k _ =>
      (((measurable_radial_section (F k) (hF k) t h).sub
        ((measurable_value_section (F k) (hF k) t h).div_const 2)).pow_const 2).ennreal_ofReal
  have m2 : Measurable (fun φ : ℝ => ∑ k : Fin 24,
      ENNReal.ofReal ((deriv (fun z => F k t z φ) (h : ℝ)) ^ 2)) :=
    Finset.measurable_sum _ fun k _ =>
      ((measurable_height_section (F k) (hF k) t h).pow_const 2).ennreal_ofReal
  have m3 : Measurable (fun φ : ℝ => ∑ k : Fin 24,
      ENNReal.ofReal ((deriv (fun α => F k t (h : ℝ) α) φ) ^ 2)) :=
    Finset.measurable_sum _ fun k _ => ((measurable_deriv _).pow_const 2).ennreal_ofReal
  rw [lintegral_congr fun φ => hpt φ, lintegral_add_left m1,
    lintegral_add_left (m2.const_mul _), lintegral_add_left (m3.const_mul _),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- split the signed-mode tsum of the literal combined density
  have hext : ∀ n : ℤ, KWCPhys363.extend (KWCPhys363.prof v n t) (h : ℝ) =
      KWCPhys363.prof v n t h := by
    intro n
    unfold KWCPhys363.extend
    rw [dif_pos h.2]
  have hR :
      (∑' n : ℤ, ρ n t (h : ℝ)) =
        (∑' n : ℤ, ENNReal.ofReal (KWCPhys363.square
          (KWCPhys363.radialDeriv v n t (h : ℝ) -
            (1 / 2 : ℂ) • KWCPhys363.extend (KWCPhys363.prof v n t) (h : ℝ)))) +
          (ENNReal.ofReal (1 - (h : ℝ) ^ 2) *
              (∑' n : ℤ, ENNReal.ofReal (KWCPhys363.square
                (KWCPhys363.heightDeriv (KWCPhys363.prof v n t) (h : ℝ)))) +
            (ENNReal.ofReal (1 - (h : ℝ) ^ 2)⁻¹ *
                (∑' n : ℤ, ENNReal.ofReal (KWCPhys363.square
                  (KWCPhys363.angular n (KWCPhys363.prof v n t) (h : ℝ)))) +
              ENNReal.ofReal ((h : ℝ) ^ 2)⁻¹ *
                (∑' n : ℤ, ENNReal.ofReal
                  (KWCPhys363.square (KWCPhys363.prof v n t h))))) := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_add, ← ENNReal.tsum_add, ← ENNReal.tsum_add]
    refine tsum_congr fun n => ?_
    show ENNReal.ofReal _ + ENNReal.ofReal
      (KWCPhys363.p (h : ℝ) *
          KWCPhys363.square (KWCPhys363.heightDeriv (KWCPhys363.prof v n t) (h : ℝ)) +
        KWCPhys363.square (KWCPhys363.angular n (KWCPhys363.prof v n t) (h : ℝ)) /
          KWCPhys363.p (h : ℝ) +
        KWCPhys363.square (KWCPhys363.extend (KWCPhys363.prof v n t) (h : ℝ)) /
          (h : ℝ) ^ 2) = _
    rw [hp', ofReal_three_split _ _ _ _ _ (square_nonneg _) (square_nonneg _)
      (square_nonneg _) hpos hz, hext n]
  -- the four accepted Parseval leaves at the same v, hv, t, h
  have PR := CPhysOriginalRadialParseval135.original_shifted_radial_parseval v hv t h
  have PH := CPhysOriginalHeightParseval137.original_height_parseval v hv t h hh
  have PA := CPhysOriginalAngularParseval137.original_angular_parseval v hv t h
  have PM := CPhysOriginalMassParseval132.original_mass_parseval v hv t h
  have hmass : ∀ φ : ℝ,
      ENNReal.ofReal (KWCPhys363.square
          (fun k : Fin 24 => (Real.exp (t / 2) : ℂ) *
            (KWCPhys363.sourceValue v
              (KWCPhys363.spatialPoint (Real.exp t) h φ) k : ℂ))) =
        ∑ k : Fin 24, ENNReal.ofReal ((F k t (h : ℝ) φ) ^ 2) := by
    intro φ
    simp only [← Complex.ofReal_mul]
    exact ofReal_square_real _
  rw [lintegral_congr fun φ => hmass φ] at PM
  rw [hR, PR, PH, PA, PM]
  -- the remaining sides differ only by unfolding spatialPoint/spherePoint and the let-bound charts
  rfl
end CPhysOriginalInputDensityParseval143
