import Input2ProfilePackage505
import Input2HchartMap491

set_option autoImplicit false

open MeasureTheory Metric

namespace Input2TypeKProfile556

/-- TYPEK-PROFILE (a): a continuous representative of a type-`k` class has a pointwise
`θ`-independent twisted chart profile, equal to its meridian value. -/
theorem typek_pointwise_profile
    (D : KWCircle.Datum (F := EuclideanSpace ℂ (Fin 8 × Fin 3))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (hWc : Continuous D.W)
    (hρ : ∀ (s : ℝ) (n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      ((D.rho s n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : EuclideanSpace ℝ (Fin 3)) =
        (WithLp.equiv 2 (Fin 3 → ℝ)).symm
          ![Real.cos s * (n : EuclideanSpace ℝ (Fin 3)) 0 + Real.sin s * (n : EuclideanSpace ℝ (Fin 3)) 1,
            -(Real.sin s * (n : EuclideanSpace ℝ (Fin 3)) 0) + Real.cos s * (n : EuclideanSpace ℝ (Fin 3)) 1,
            (n : EuclideanSpace ℝ (Fin 3)) 2])
    (k : ℤ)
    (x : Lp (EuclideanSpace ℂ (Fin 8 × Fin 3)) 2
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}))
    (hx : ∀ t : ℝ, D.U t x = CirclePairing1416.phase k t • x)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℂ (Fin 8 × Fin 3)) (hf : Continuous f)
    (hfx : (fun n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => f (n : EuclideanSpace ℝ (Fin 3)))
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.restrict
        {n : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | 0 < (n : EuclideanSpace ℝ (Fin 3)) (2 : Fin 3)}] ⇑x) :
    ∀ b ∈ Set.Ioo (0 : ℝ) 1, ∀ θ : ℝ,
      CirclePairing1416.phase k θ • D.W (-θ) (f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ![Real.sqrt (1 - b ^ 2) * Real.cos θ, Real.sqrt (1 - b ^ 2) * Real.sin θ, b])) =
      f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sqrt (1 - b ^ 2), 0, b]) := by
  -- the square-root latitude chart is continuous (same short argument as testplus src:16-26; not imported)
  have hchart : Continuous (fun p : ℝ × ℝ => (WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]) := by
    apply (PiLp.continuous_equiv_symm 2 (fun _ : Fin 3 => ℝ)).comp
    apply continuous_pi
    intro i
    fin_cases i
    · exact ((continuous_const.sub (continuous_fst.pow 2)).sqrt).mul
        (Real.continuous_cos.comp continuous_snd)
    · exact ((continuous_const.sub (continuous_fst.pow 2)).sqrt).mul
        (Real.continuous_sin.comp continuous_snd)
    · exact continuous_fst
  -- the twisted chart profile of `f`
  set H : ℝ × ℝ → EuclideanSpace ℂ (Fin 8 × Fin 3) := fun p =>
    CirclePairing1416.phase k p.2 • D.W (-p.2) (f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
      ![Real.sqrt (1 - p.1 ^ 2) * Real.cos p.2, Real.sqrt (1 - p.1 ^ 2) * Real.sin p.2, p.1]))
    with hHdef
  have hph : Continuous (fun p : ℝ × ℝ => CirclePairing1416.phase k p.2) := by
    unfold CirclePairing1416.phase
    exact Complex.continuous_exp.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)).mul continuous_const)
  have hHc : Continuous H := hph.smul ((hWc.comp continuous_snd.neg).clm_apply (hf.comp hchart))
  -- accepted supplier: the a.e. profile
  obtain ⟨-, v, -, hrec, -⟩ := Input2ProfilePackage505.profile_package D hWc hρ
    Input2HchartMap491.hchart_map k x hx f hf.stronglyMeasurable hfx H (fun _ => rfl)
  -- the meridian value
  have hzero : ∀ b : ℝ, H (b, 0) = f ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sqrt (1 - b ^ 2), 0, b]) := by
    intro b
    simp only [hHdef, CirclePairing1416.phase, neg_zero, D.W_zero, Complex.ofReal_zero, mul_zero,
      zero_mul, Complex.exp_zero, one_smul, ContinuousLinearMap.id_apply, Real.cos_zero, Real.sin_zero,
      mul_one]
  -- step 1: for a.e. `b`, the continuous angular slice is a.e. constant, hence constant
  have h1 : ∀ᵐ b ∂((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)), ∀ θ : ℝ, H (b, θ) = H (b, 0) := by
    filter_upwards [hrec] with b hb
    have hcont : Continuous (fun θ : ℝ => H (b, θ)) := hHc.comp (Continuous.prodMk_right b)
    have heq : (fun θ : ℝ => H (b, θ)) = fun _ => v b :=
      (hcont.ae_eq_iff_eq (volume : Measure ℝ) continuous_const).1 hb
    intro θ
    exact (congrFun heq θ).trans (congrFun heq 0).symm
  -- step 2: upgrade from a.e. `b` to every `b ∈ Ioo 0 1` by continuity in `b`
  intro b hb θ
  have h2 : (fun b' : ℝ => H (b', θ)) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)]
      (fun b' : ℝ => H (b', 0)) := by
    filter_upwards [h1] with b' hb'
    exact hb' θ
  have hθc : Continuous (fun b' : ℝ => H (b', θ)) := hHc.comp (continuous_id.prodMk continuous_const)
  have h0c : Continuous (fun b' : ℝ => H (b', 0)) := hHc.comp (continuous_id.prodMk continuous_const)
  have key : H (b, θ) = H (b, 0) :=
    MeasureTheory.Measure.eqOn_Ioo_of_ae_eq (μ := (volume : Measure ℝ)) h2 hθc.continuousOn h0c.continuousOn hb
  rw [hzero b] at key
  exact key

end Input2TypeKProfile556
