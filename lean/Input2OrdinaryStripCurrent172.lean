import Input2RestrictedCurrentPairing172
import Input2OrdinaryCurrentWeak147
import Mathlib.MeasureTheory.Integral.Bochner.Set
set_option autoImplicit false
open MeasureTheory Filter Set KWSeamm280 KWSzaHtail258
open scoped Topology ContDiff BigOperators ENNReal InnerProductSpace ComplexInnerProductSpace
namespace Input2OrdinaryStripCurrent172

/-- A Hermitian fibre map is a real continuous linear map (same construction as
778 `continuous_of_herm`, using 768 `adj_add` and `adj_smul`). -/
theorem herm_clm (T : CValue → CValue)
    (hT : ∀ z w : CValue, ⟪T z, w⟫_ℂ = ⟪z, T w⟫_ℂ) :
    ∃ A : CValue →L[ℝ] CValue, ∀ z, A z = T z := by
  have hstar : ∀ w z : CValue, ⟪w, T z⟫_ℂ = ⟪T w, z⟫_ℂ := fun w z => (hT w z).symm
  let L_lm : CValue →ₗ[ℂ] CValue :=
    { toFun := T
      map_add' := Input2OrdinaryModelCurrent141.adj_add hstar
      map_smul' := fun c z => by
        simp only [RingHom.id_apply, Input2OrdinaryModelCurrent141.adj_smul hstar c z] }
  exact ⟨(LinearMap.toContinuousLinearMap L_lm).restrictScalars ℝ, fun z => rfl⟩

/-- Real-CLM packaging of the five current fibre maps `beta`, `beta ∘ Ctan 0`,
`beta ∘ Ctan 1`, `beta ∘ alpha` (by composing `beta` and `alpha`), and `beta ∘ (-G 2)`. -/
theorem current_maps_clm :
    (∃ A : CValue →L[ℝ] CValue, ∀ z, A z = Input2OrdinaryModelCurrent141.betaC z) ∧
    (∃ A : CValue →L[ℝ] CValue, ∀ z,
      A z = Input2OrdinaryModelCurrent141.betaC (Input2OrdinaryModelCurrent141.CtanC 0 z)) ∧
    (∃ A : CValue →L[ℝ] CValue, ∀ z,
      A z = Input2OrdinaryModelCurrent141.betaC (Input2OrdinaryModelCurrent141.CtanC 1 z)) ∧
    (∃ A : CValue →L[ℝ] CValue, ∀ z,
      A z = Input2OrdinaryModelCurrent141.betaC (Input2OrdinaryModelPolynomial141.alphaC z)) ∧
    (∃ A : CValue →L[ℝ] CValue, ∀ z,
      A z = Input2OrdinaryModelCurrent141.betaC (-(KWPairPrincipal314.principal 2 z))) := by
  obtain ⟨Ab, hAb⟩ := herm_clm Input2OrdinaryModelCurrent141.betaC
    Input2OrdinaryModelCurrent141.beta_herm
  obtain ⟨Aa, hAa⟩ := herm_clm Input2OrdinaryModelPolynomial141.alphaC
    Input2OrdinaryModelPolynomial141.alpha_herm
  refine ⟨⟨Ab, hAb⟩,
    herm_clm (fun z => Input2OrdinaryModelCurrent141.betaC (Input2OrdinaryModelCurrent141.CtanC 0 z))
      (fun z w => Input2OrdinaryModelCurrent141.beta_Ctan_herm 0 (by decide) z w),
    herm_clm (fun z => Input2OrdinaryModelCurrent141.betaC (Input2OrdinaryModelCurrent141.CtanC 1 z))
      (fun z w => Input2OrdinaryModelCurrent141.beta_Ctan_herm 1 (by decide) z w),
    ⟨Ab.comp Aa, fun z => by rw [ContinuousLinearMap.comp_apply, hAa, hAb]⟩,
    herm_clm (fun z => Input2OrdinaryModelCurrent141.betaC (-(KWPairPrincipal314.principal 2 z)))
      (fun z w => Input2OrdinaryModelCurrent141.beta_neg_G2_herm z w)⟩

/-- Direct application of accepted 813 `Input2RestrictedCurrentPairing172.strip_pairing_tendsto`
to a fibre map `T` packaged as a real CLM. -/
theorem strip_term (Q : Set X3) (hQ : MeasurableSet Q)
    (T : CValue → CValue) (hT : ∃ A : CValue →L[ℝ] CValue, ∀ z, A z = T z)
    (h : X3 → ℝ) (hcont : Continuous h) (hcs : HasCompactSupport h)
    (hoff : ∀ x : X3, x ∉ Q → h x = 0)
    (f g : X3 → CValue) (fn gn : ℕ → X3 → CValue)
    (hf : MemLp f 2 (muX.restrict Q)) (hg : MemLp g 2 (muX.restrict Q))
    (hfn : ∀ n, MemLp (fn n) 2 (muX.restrict Q)) (hgn : ∀ n, MemLp (gn n) 2 (muX.restrict Q))
    (hfconv : Tendsto (fun n => eLpNorm (fun x => fn n x - f x) 2 (muX.restrict Q))
      atTop (𝓝 (0 : ℝ≥0∞)))
    (hgconv : Tendsto (fun n => eLpNorm (fun x => gn n x - g x) 2 (muX.restrict Q))
      atTop (𝓝 (0 : ℝ≥0∞))) :
    Integrable (fun x => (⟪T (f x), g x⟫_ℂ).re * h x) muX ∧
      (∀ n, Integrable (fun x => (⟪T (fn n x), gn n x⟫_ℂ).re * h x) muX) ∧
      Tendsto (fun n => ∫ x, (⟪T (fn n x), gn n x⟫_ℂ).re * h x ∂muX) atTop
        (𝓝 (∫ x, (⟪T (f x), g x⟫_ℂ).re * h x ∂muX)) := by
  obtain ⟨A, hA⟩ := hT
  have h0 := Input2RestrictedCurrentPairing172.strip_pairing_tendsto
    Q hQ A h hcont hcs hoff f g fn gn hf hg hfn hgn hfconv hgconv
  simp only [hA] at h0
  exact h0

/-- Measurability of the closed horizontal strip `Q = {x | lo ≤ x 2 ∧ x 2 ≤ hi}`. -/
theorem strip_measurable (lo hi : ℝ) :
    MeasurableSet {x : X3 | lo ≤ x 2 ∧ x 2 ≤ hi} := by
  have h1 : MeasurableSet {x : X3 | lo ≤ x 2} :=
    measurableSet_le measurable_const (measurable_pi_apply (2 : Fin 3))
  have h2 : MeasurableSet {x : X3 | x 2 ≤ hi} :=
    measurableSet_le (measurable_pi_apply (2 : Fin 3)) measurable_const
  exact h1.inter h2

/-- Volume integrals of integrands vanishing outside the positive strip `Q` agree with `muX` integrals. -/
theorem integral_muX_eq_volume_of_off_strip (lo hi : ℝ) (hlo : 0 < lo)
    (f : X3 → ℝ) (hf : ∀ x : X3, x ∉ {x : X3 | lo ≤ x 2 ∧ x 2 ≤ hi} → f x = 0) :
    (∫ x, f x ∂muX) = ∫ x, f x := by
  show (∫ x in {q : X3 | 0 < q 2}, f x) = ∫ x, f x
  exact setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => hf x (fun hq => hx (lt_of_lt_of_le hlo hq.1)))

/-- Pointwise source reconstruction: positive square with coefficient `1/9` via accepted 768
`beta_alpha_re`, and `2 / p 2` replaced by the globally continuous `2 / max (p 2) lo`
wherever `phi` is supported in the strip `Q`. -/
theorem source_pointwise_eq (lo hi : ℝ) (phi : X3 → ℝ)
    (hsub : tsupport phi ⊆ {x : X3 | lo ≤ x 2 ∧ x 2 ≤ hi})
    (v H : CValue) (p : X3) :
    ((2 / p 2) * (‖v‖ ^ 2 + ((1 : ℝ) / 9) *
      ‖Input2OrdinaryModelPolynomial141.alphaC
        (Input2OrdinaryModelPolynomial141.alphaC v) - v‖ ^ 2) +
      2 * (⟪Input2OrdinaryModelCurrent141.betaC
        (-(KWPairPrincipal314.principal 2 H)), v⟫_ℂ).re) * phi p =
    (⟪Input2OrdinaryModelCurrent141.betaC
        (Input2OrdinaryModelPolynomial141.alphaC v), v⟫_ℂ).re *
        ((2 / max (p 2) lo) * phi p) +
      (⟪Input2OrdinaryModelCurrent141.betaC
        (-(KWPairPrincipal314.principal 2 H)), v⟫_ℂ).re * (2 * phi p) := by
  rw [Input2OrdinaryModelCurrent141.beta_alpha_re]
  by_cases hp : phi p = 0
  · rw [hp]
    ring
  · have hq : p ∈ {x : X3 | lo ≤ x 2 ∧ x 2 ≤ hi} := hsub (subset_tsupport phi hp)
    have hm : max (p 2) lo = p 2 := max_eq_left hq.1
    rw [hm]
    ring

/-- Separated smooth five-term balance on `muX` for a `C¹` field `v`, transferring accepted 778
`ordinary_current_weak_test` from ambient `volume` to `muX` and splitting with supplied integrability. -/
theorem smooth_five_term_balance
    (lo hi : ℝ) (hlo : 0 < lo)
    (v : X3 → CValue) (hv : ContDiff ℝ 1 v)
    (phi : X3 → ℝ) (hphi : ContDiff ℝ 1 phi) (hc : HasCompactSupport phi)
    (hsub : tsupport phi ⊆ {x : X3 | lo ≤ x 2 ∧ x 2 ≤ hi}) :
    let G : Fin 3 → CValue → CValue := KWPairPrincipal314.principal
    let M : CValue → CValue := fun z =>
      Input2OrdinaryPhaseAlgebra139.Cm 0
        (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z
    let HN : (X3 → CValue) → X3 → CValue := fun u x =>
      (∑ j : Fin 3, G j (fderiv ℝ u x (Pi.single j 1))) +
        (x 2)⁻¹ • M (u x)
    let f2 : X3 → ℝ := fun x =>
      (⟪Input2OrdinaryModelCurrent141.betaC (v x), v x⟫_ℂ).re *
        fderiv ℝ phi x (Pi.single (2 : Fin 3) 1)
    let f0 : X3 → ℝ := fun x =>
      (⟪Input2OrdinaryModelCurrent141.betaC
        (Input2OrdinaryModelCurrent141.CtanC 0 (v x)), v x⟫_ℂ).re *
        fderiv ℝ phi x (Pi.single (0 : Fin 3) 1)
    let f1 : X3 → ℝ := fun x =>
      (⟪Input2OrdinaryModelCurrent141.betaC
        (Input2OrdinaryModelCurrent141.CtanC 1 (v x)), v x⟫_ℂ).re *
        fderiv ℝ phi x (Pi.single (1 : Fin 3) 1)
    let f4 : X3 → ℝ := fun x =>
      (⟪Input2OrdinaryModelCurrent141.betaC
        (Input2OrdinaryModelPolynomial141.alphaC (v x)), v x⟫_ℂ).re *
        ((2 / max (x 2) lo) * phi x)
    let f5 : X3 → ℝ := fun x =>
      (⟪Input2OrdinaryModelCurrent141.betaC (-(G 2 (HN v x))), v x⟫_ℂ).re *
        (2 * phi x)
    Integrable f2 muX →
    Integrable f0 muX →
    Integrable f1 muX →
    Integrable f4 muX →
    Integrable f5 muX →
    (∫ x, f2 x ∂muX) + ((∫ x, f0 x ∂muX) + (∫ x, f1 x ∂muX)) =
      -((∫ x, f4 x ∂muX) + (∫ x, f5 x ∂muX)) := by
  intro G M HN f2 f0 f1 f4 f5 i2 i0 i1 i4 i5
  have hpos : tsupport phi ⊆ {p : Fin 3 → ℝ | 0 < p 2} := fun x hx =>
    lt_of_lt_of_le hlo (hsub hx).1
  have hphi0 : ∀ x : X3, x ∉ {x : X3 | lo ≤ x 2 ∧ x 2 ≤ hi} → phi x = 0 := by
    intro x hx
    by_contra h0
    exact hx (hsub (subset_tsupport phi h0))
  have hd : ∀ (j : Fin 3) (x : X3),
      x ∉ {x : X3 | lo ≤ x 2 ∧ x 2 ≤ hi} → fderiv ℝ phi x (Pi.single j 1) = 0 := by
    intro j x hx
    by_contra h0
    exact hx (hsub
      (Input2OrdinaryCurrentWeak147.support_fderiv_apply_subset_tsupport phi (Pi.single j 1) h0))
  have hL_split :
      (∫ x, f2 x ∂muX) + ((∫ x, f0 x ∂muX) + (∫ x, f1 x ∂muX)) =
        ∫ x, (f2 x + (f0 x + f1 x)) ∂muX := by
    rw [integral_add i2 (i0.add'' i1), integral_add i0 i1]
  have hL_vol :
      (∫ x, (f2 x + (f0 x + f1 x)) ∂muX) = ∫ x, (f2 x + (f0 x + f1 x)) := by
    refine integral_muX_eq_volume_of_off_strip lo hi hlo (fun x => f2 x + (f0 x + f1 x)) ?_
    intro x hx
    dsimp only [f2, f0, f1]
    rw [hd 2 x hx, hd 0 x hx, hd 1 x hx]
    ring
  have hR_split :
      (∫ x, f4 x ∂muX) + (∫ x, f5 x ∂muX) = ∫ x, (f4 x + f5 x) ∂muX := by
    rw [integral_add i4 i5]
  have hR_vol :
      (∫ x, (f4 x + f5 x) ∂muX) = ∫ x, (f4 x + f5 x) := by
    refine integral_muX_eq_volume_of_off_strip lo hi hlo (fun x => f4 x + f5 x) ?_
    intro x hx
    dsimp only [f4, f5]
    rw [hphi0 x hx]
    ring
  have hL_778 :
      (∫ x, (f2 x + (f0 x + f1 x))) =
        ∫ p : X3, ((⟪Input2OrdinaryModelCurrent141.betaC (v p), v p⟫_ℂ).re *
            fderiv ℝ phi p (Pi.single (2 : Fin 3) 1) +
          ∑ j : Fin 2, (⟪Input2OrdinaryModelCurrent141.betaC
            (Input2OrdinaryModelCurrent141.CtanC j.castSucc (v p)), v p⟫_ℂ).re *
            fderiv ℝ phi p (Pi.single j.castSucc 1)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    dsimp only [f2, f0, f1]
    rw [Fin.sum_univ_two]
    rfl
  have hR_778 :
      (∫ p : X3, (((2 / p 2) * (‖v p‖ ^ 2 + ((1 : ℝ) / 9) *
          ‖Input2OrdinaryModelPolynomial141.alphaC
            (Input2OrdinaryModelPolynomial141.alphaC (v p)) - v p‖ ^ 2) +
          2 * (⟪Input2OrdinaryModelCurrent141.betaC (-(G 2 (HN v p))), v p⟫_ℂ).re) * phi p)) =
        ∫ x, (f4 x + f5 x) := by
    refine integral_congr_ae (Filter.Eventually.of_forall (fun p => ?_))
    exact source_pointwise_eq lo hi phi hsub (v p) (HN v p) p
  have h778 :
      (∫ p : X3, ((⟪Input2OrdinaryModelCurrent141.betaC (v p), v p⟫_ℂ).re *
          fderiv ℝ phi p (Pi.single (2 : Fin 3) 1) +
        ∑ j : Fin 2, (⟪Input2OrdinaryModelCurrent141.betaC
          (Input2OrdinaryModelCurrent141.CtanC j.castSucc (v p)), v p⟫_ℂ).re *
          fderiv ℝ phi p (Pi.single j.castSucc 1))) =
      -(∫ p : X3, (((2 / p 2) * (‖v p‖ ^ 2 + ((1 : ℝ) / 9) *
          ‖Input2OrdinaryModelPolynomial141.alphaC
            (Input2OrdinaryModelPolynomial141.alphaC (v p)) - v p‖ ^ 2) +
          2 * (⟪Input2OrdinaryModelCurrent141.betaC (-(G 2 (HN v p))), v p⟫_ℂ).re) * phi p)) :=
    (Input2OrdinaryCurrentWeak147.ordinary_current_weak_test v hv phi hphi hc hpos).2.2
  rw [hL_split, hL_vol, hL_778, h778, hR_778, ← hR_vol, ← hR_split]

/-- Abstract five-term limit and integral-splitting assembly on `muX`. -/
theorem limit_five_term_assembly
    {t2 t0 t1 t4 t5 L J : X3 → ℝ}
    {s2 s0 s1 s4 s5 : ℕ → ℝ}
    (hL : L = fun x => t2 x + (t0 x + t1 x))
    (hJ : J = fun x => t4 x + t5 x)
    (i2 : Integrable t2 muX) (i0 : Integrable t0 muX) (i1 : Integrable t1 muX)
    (i4 : Integrable t4 muX) (i5 : Integrable t5 muX)
    (c2 : Tendsto s2 atTop (𝓝 (∫ x, t2 x ∂muX)))
    (c0 : Tendsto s0 atTop (𝓝 (∫ x, t0 x ∂muX)))
    (c1 : Tendsto s1 atTop (𝓝 (∫ x, t1 x ∂muX)))
    (c4 : Tendsto s4 atTop (𝓝 (∫ x, t4 x ∂muX)))
    (c5 : Tendsto s5 atTop (𝓝 (∫ x, t5 x ∂muX)))
    (hn : ∀ n, s2 n + (s0 n + s1 n) = -(s4 n + s5 n)) :
    Integrable L muX ∧ Integrable J muX ∧
      (∫ x : X3, L x ∂muX) = -(∫ x : X3, J x ∂muX) := by
  have tL := (tendsto_congr hn).mp (c2.add (c0.add c1))
  have huniq := tendsto_nhds_unique tL (c4.add c5).neg
  refine ⟨?_, ?_, ?_⟩
  · rw [hL]
    exact i2.add'' (i0.add'' i1)
  · rw [hJ]
    exact i4.add'' i5
  · rw [hL, hJ, integral_add i2 (i0.add'' i1), integral_add i0 i1, integral_add i4 i5]
    exact huniq

theorem weak_current_of_strip_graph_limit
  (lo hi : ℝ) (hlo : 0 < lo) (hlh : lo < hi)
  (w F : X3 → CValue) (vn : ℕ → X3 → CValue)
  (hvn : ∀ n, ContDiff ℝ 1 (vn n)) :
  let G : Fin 3 → CValue → CValue := KWPairPrincipal314.principal
  let M : CValue → CValue := fun z =>
    Input2OrdinaryPhaseAlgebra139.Cm 0
      (KWStaticKWAlgebra.staticPhi 1 1 0 ![0, 0, 1]) z
  let HN : (X3 → CValue) → X3 → CValue := fun v x =>
    (∑ j : Fin 3, G j (fderiv ℝ v x (Pi.single j 1))) +
      (x 2)⁻¹ • M (v x)
  let Q : Set X3 := {x : X3 | lo ≤ x 2 ∧ x 2 ≤ hi}
  MemLp w 2 (muX.restrict Q) →
  MemLp F 2 (muX.restrict Q) →
  (∀ n, MemLp (vn n) 2 (muX.restrict Q) ∧
    MemLp (HN (vn n)) 2 (muX.restrict Q)) →
  Tendsto (fun n => eLpNorm (fun x => vn n x - w x)
    2 (muX.restrict Q)) atTop (𝓝 (0 : ℝ≥0∞)) →
  Tendsto (fun n => eLpNorm (fun x => HN (vn n) x - F x)
    2 (muX.restrict Q)) atTop (𝓝 (0 : ℝ≥0∞)) →
  ∀ phi : X3 → ℝ, ContDiff ℝ 1 phi → HasCompactSupport phi →
    tsupport phi ⊆ Q →
    let alpha : CValue → CValue := Input2OrdinaryModelPolynomial141.alphaC
    let beta : CValue → CValue := Input2OrdinaryModelCurrent141.betaC
    let Ctan : Fin 3 → CValue → CValue := Input2OrdinaryModelCurrent141.CtanC
    let L : X3 → ℝ := fun x =>
      (⟪beta (w x), w x⟫_ℂ).re *
          fderiv ℝ phi x (Pi.single (2 : Fin 3) 1) +
        ∑ j : Fin 2,
          (⟪beta (Ctan j.castSucc (w x)), w x⟫_ℂ).re *
            fderiv ℝ phi x (Pi.single j.castSucc 1)
    let J : X3 → ℝ := fun x =>
      ((2 / x 2) * (‖w x‖ ^ 2 + ((1 : ℝ) / 9) *
        ‖alpha (alpha (w x)) - w x‖ ^ 2) +
        2 * (⟪beta (-(G 2 (F x))), w x⟫_ℂ).re) * phi x
    Integrable L muX ∧ Integrable J muX ∧
      (∫ x : X3, L x ∂muX) = -(∫ x : X3, J x ∂muX) := by
  intro G M HN Q hw hF hseq hv hH phi hphi hc hsub alpha beta Ctan L J
  have hQ : MeasurableSet Q := strip_measurable lo hi
  have hphi0 : ∀ x : X3, x ∉ Q → phi x = 0 := by
    intro x hx
    by_contra h0
    exact hx (hsub (subset_tsupport phi h0))
  have hd : ∀ (j : Fin 3) (x : X3), x ∉ Q → fderiv ℝ phi x (Pi.single j 1) = 0 := by
    intro j x hx
    by_contra h0
    exact hx (hsub
      (Input2OrdinaryCurrentWeak147.support_fderiv_apply_subset_tsupport phi (Pi.single j 1) h0))
  have cd : ∀ j : Fin 3, Continuous (fun x : X3 => fderiv ℝ phi x (Pi.single j 1)) :=
    fun j => (hphi.continuous_fderiv le_rfl).clm_apply continuous_const
  have csd : ∀ j : Fin 3, HasCompactSupport (fun x : X3 => fderiv ℝ phi x (Pi.single j 1)) :=
    fun j => Input2OrdinaryCurrentWeak147.hasCompactSupport_fderiv_apply_of_hasCompactSupport
      hc (Pi.single j 1)
  have hvQ : ∀ n, MemLp (vn n) 2 (muX.restrict Q) := fun n => (hseq n).1
  have hHQ : ∀ n, MemLp (HN (vn n)) 2 (muX.restrict Q) := fun n => (hseq n).2
  have c4 : Continuous (fun x : X3 => (2 / max (x 2) lo) * phi x) := by
    have hy : Continuous (fun x : X3 => x 2) := continuous_apply (2 : Fin 3)
    refine (continuous_const.div (hy.max continuous_const) (fun x => ?_)).mul hphi.continuous
    exact (lt_of_lt_of_le hlo (le_max_right _ _)).ne'
  have cs4 : HasCompactSupport (fun x : X3 => (2 / max (x 2) lo) * phi x) :=
    Input2OrdinaryCurrentWeak147.hasCompactSupport_mul_of_right hc
  have off4 : ∀ x : X3, x ∉ Q → (2 / max (x 2) lo) * phi x = 0 := fun x hx => by
    rw [hphi0 x hx, mul_zero]
  have c5 : Continuous (fun x : X3 => 2 * phi x) := continuous_const.mul hphi.continuous
  have cs5 : HasCompactSupport (fun x : X3 => 2 * phi x) :=
    Input2OrdinaryCurrentWeak147.hasCompactSupport_mul_of_right hc
  have off5 : ∀ x : X3, x ∉ Q → 2 * phi x = 0 := fun x hx => by
    rw [hphi0 x hx, mul_zero]
  obtain ⟨hAb, hAc0, hAc1, hA4, hAg⟩ := current_maps_clm
  obtain ⟨i2, i2n, t2⟩ := strip_term Q hQ Input2OrdinaryModelCurrent141.betaC hAb
    (fun x => fderiv ℝ phi x (Pi.single (2 : Fin 3) 1)) (cd 2) (csd 2) (hd 2)
    w w vn vn hw hw hvQ hvQ hv hv
  obtain ⟨i0, i0n, t0⟩ := strip_term Q hQ
    (fun z => Input2OrdinaryModelCurrent141.betaC (Input2OrdinaryModelCurrent141.CtanC 0 z)) hAc0
    (fun x => fderiv ℝ phi x (Pi.single (0 : Fin 3) 1)) (cd 0) (csd 0) (hd 0)
    w w vn vn hw hw hvQ hvQ hv hv
  obtain ⟨i1, i1n, t1⟩ := strip_term Q hQ
    (fun z => Input2OrdinaryModelCurrent141.betaC (Input2OrdinaryModelCurrent141.CtanC 1 z)) hAc1
    (fun x => fderiv ℝ phi x (Pi.single (1 : Fin 3) 1)) (cd 1) (csd 1) (hd 1)
    w w vn vn hw hw hvQ hvQ hv hv
  obtain ⟨i4, i4n, t4⟩ := strip_term Q hQ
    (fun z => Input2OrdinaryModelCurrent141.betaC (Input2OrdinaryModelPolynomial141.alphaC z)) hA4
    (fun x => (2 / max (x 2) lo) * phi x) c4 cs4 off4
    w w vn vn hw hw hvQ hvQ hv hv
  obtain ⟨i5, i5n, t5⟩ := strip_term Q hQ
    (fun z => Input2OrdinaryModelCurrent141.betaC (-(G 2 z))) hAg
    (fun x => 2 * phi x) c5 cs5 off5
    F w (fun n => HN (vn n)) vn hF hw hHQ hvQ hH hv
  have hL_eq : L = fun x =>
      (⟪Input2OrdinaryModelCurrent141.betaC (w x), w x⟫_ℂ).re *
          fderiv ℝ phi x (Pi.single (2 : Fin 3) 1) +
        ((⟪Input2OrdinaryModelCurrent141.betaC
            (Input2OrdinaryModelCurrent141.CtanC 0 (w x)), w x⟫_ℂ).re *
            fderiv ℝ phi x (Pi.single (0 : Fin 3) 1) +
          (⟪Input2OrdinaryModelCurrent141.betaC
            (Input2OrdinaryModelCurrent141.CtanC 1 (w x)), w x⟫_ℂ).re *
            fderiv ℝ phi x (Pi.single (1 : Fin 3) 1)) := by
    funext x
    dsimp only [L, beta, Ctan]
    rw [Fin.sum_univ_two]
    rfl
  have hJ_eq : J = fun x =>
      (⟪Input2OrdinaryModelCurrent141.betaC
          (Input2OrdinaryModelPolynomial141.alphaC (w x)), w x⟫_ℂ).re *
          ((2 / max (x 2) lo) * phi x) +
        (⟪Input2OrdinaryModelCurrent141.betaC (-(G 2 (F x))), w x⟫_ℂ).re * (2 * phi x) := by
    funext x
    exact source_pointwise_eq lo hi phi hsub (w x) (F x) x
  exact limit_five_term_assembly hL_eq hJ_eq i2 i0 i1 i4 i5 t2 t0 t1 t4 t5
    (fun n => smooth_five_term_balance lo hi hlo (vn n) (hvn n) phi hphi hc hsub
      (i2n n) (i0n n) (i1n n) (i4n n) (i5n n))
end Input2OrdinaryStripCurrent172
