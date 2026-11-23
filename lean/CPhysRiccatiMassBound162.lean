import CPhysRiccatiWindow149
import CPhysRiccatiCurrentPole141
import CPhysOutputCurrentIdentification144
import CPhysDomainBnDensityIntegrable125
import CPhysDomainPoleJetBound122
import CPhysDomainInteriorSmooth106

set_option autoImplicit false
open MeasureTheory Filter
open scoped BigOperators Matrix
namespace CPhysRiccatiMassBound162
open KWCPhys363

theorem square_nonneg (x : C24) : 0 ≤ square x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem domain_mass_continuous (n : ℤ) (g : P) (hg : Dn n g) :
    ContinuousOn (fun u => square (extend g u)) (Set.Ioo (0 : ℝ) 1) := by
  have he := (CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g hg).continuousOn
  have hE := continuousOn_pi.1 he
  unfold square
  exact continuousOn_finset_sum Finset.univ fun k _ => (hE k).norm.pow 2

theorem domain_mass_integrable (n : ℤ) (g : P) (hg : Dn n g) :
    IntegrableOn (fun u => square (extend g u)) (Set.Ioo (0 : ℝ) 1) := by
  obtain ⟨C, _, hC⟩ := CPhysDomainPoleJetBound122.domain_pole_jet_bound n g hg
  have hconst : IntegrableOn (fun _ : ℝ => C) (Set.Ioo (0 : ℝ) 1) :=
    integrableOn_const.2 (Or.inr measure_Ioo_lt_top)
  refine Integrable.mono' hconst
    ((domain_mass_continuous n g hg).aestronglyMeasurable measurableSet_Ioo) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioo ?_
  intro u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (square_nonneg _)]
  exact (hC u hu).1

theorem subinterval_integrable (f : ℝ → ℝ)
    (hf : IntegrableOn f (Set.Ioo (0 : ℝ) 1))
    (a b : ℝ) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IntervalIntegrable f volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
  apply integrableOn_Ioc_iff_integrableOn_Ioo.mpr
  exact hf.mono_set (by intro u hu; exact ⟨ha.trans_lt hu.1, hu.2.trans_le hb⟩)

theorem primitive_limit (f : ℝ → ℝ) (b : ℝ) (hb1 : b < 1)
    (hf : IntervalIntegrable f volume b 1) :
    Tendsto (fun c => ∫ u in b..c, f u)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (∫ u in b..1, f u)) := by
  have ht := (intervalIntegral.continuousOn_primitive_interval' hf
    (a := b) Set.left_mem_uIcc) 1 Set.right_mem_uIcc
  rw [Set.uIcc_of_le hb1.le] at ht
  have ht' := ht.mono Set.Ioo_subset_Icc_self
  unfold ContinuousWithinAt at ht'
  rw [nhdsWithin_Ioo_eq_nhdsLT hb1] at ht'
  exact ht'

/- A calculus helper, not an extra hypothesis of the physical theorem. -/
theorem exhaust_window (m O J : ℝ → ℝ) (b : ℝ)
    (hb : 0 < b) (hb1 : b < 1)
    (hm : IntegrableOn m (Set.Ioo (0 : ℝ) 1))
    (hO : IntegrableOn O (Set.Ioo (0 : ℝ) 1))
    (hOnn : ∀ u, 0 ≤ O u)
    (hcol : ∀ u ∈ Set.Icc (0 : ℝ) b, m u = 0)
    (hJ : Tendsto J (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
    (hwin : ∀ c : ℝ, b < c → c < 1 →
      (∫ u in b..c, m u) ≤ (∫ u in b..c, O u) - J c) :
    (∫ u in Set.Ioo (0 : ℝ) 1, m u) ≤
      (∫ u in Set.Ioo (0 : ℝ) 1, O u) := by
  have hO01 := subinterval_integrable O hO 0 1 le_rfl le_rfl zero_le_one
  have hmB := subinterval_integrable m hm b 1 hb.le le_rfl hb1.le
  have hOB := subinterval_integrable O hO b 1 hb.le le_rfl hb1.le
  have hmLim : Tendsto (fun c => ∫ u in b..c, m u)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (∫ u in b..1, m u)) := by
    exact primitive_limit m b hb1 hmB
  have hOLim : Tendsto (fun c => ∫ u in b..c, O u)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (∫ u in b..1, O u)) := by
    exact primitive_limit O b hb1 hOB
  have hbound : (∫ u in b..1, m u) ≤ (∫ u in b..1, O u) := by
    have ht := hOLim.sub hJ
    simp only [sub_zero] at ht
    apply le_of_tendsto_of_tendsto hmLim ht
    filter_upwards [Ioo_mem_nhdsLT hb1] with c hc
    exact hwin c hc.1 hc.2
  have hm0B := subinterval_integrable m hm 0 b le_rfl hb1.le hb.le
  have hz : (∫ u in (0 : ℝ)..b, m u) = 0 := by
    calc
      (∫ u in (0 : ℝ)..b, m u) = ∫ _u in (0 : ℝ)..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le hb.le] at hu
        exact hcol u hu
      _ = 0 := by simp
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hm0B hmB
  rw [hz, zero_add] at hsplit
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), ← hsplit]
  exact hbound.trans (intervalIntegral.integral_mono_interval hb.le hb1.le le_rfl
    (Eventually.of_forall hOnn) hO01)



theorem literal_residual_mass_bound
    (n : ℤ) (g : P) (hg : Dn n g) :
    let B : ℝ → Mat24 := fun u => (M u).transpose * C u;
    let R : ℝ → Mat24 := fun u => B u * (G + a u • L) +
      (M u).transpose * V0 u - (1 / 2 : ℝ) • (1 : Mat24);
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u i j =>
      (R u i j : ℂ) + Complex.I * (n : ℂ) * (B u i j : ℂ);
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ);
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
      fun u => (s u : ℂ) • (Xc * Z u);
    let Kp : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
      fun u i j => deriv (fun v : ℝ => K v i j) u;
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
      (n : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • Gc;
    let Residual : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u =>
      (Z u).conjTranspose * Z u - Kp u +
        ((1 / (4 * u ^ 2) + 3 / 4 : ℝ) : ℂ) • 1 +
        (2 : ℂ) • Mn - ((u ^ 2 / p u : ℝ) : ℂ) • (Mn * Mn);
    (∀ u : ℝ, 0 < u → u < 1 → ∀ x : C24,
      square x ≤ (∑ i : Fin 24, ∑ j : Fin 24,
        star (x i) * Residual u i j * x j).re) →
    (∫⁻ u : ℝ in Set.Ioo (0 : ℝ) 1,
      ENNReal.ofReal (square (extend g u))) ≤ Bn n g := by
  intro B R Z Xc K Kp Gc Mn Residual hpos
  let J : ℝ → ℝ := fun u =>
    (∑ i : Fin 24, ∑ j : Fin 24,
      star (extend g u i) * K u i j * extend g u j).re
  let mg : ℝ → C24 := fun u =>
    (n : ℂ) • extend g u - Complex.I • mv G (extend g u)
  let JR : ℝ → ℝ := fun u =>
    (p u / (2 * u)) * square (extend g u) -
      u * (∑ k : Fin 24, star (extend g u k) * mg u k).re
  let D : ℝ → ℝ := fun u =>
    p u * square
      (heightDeriv g u -
        (((1 / (2 * u) : ℝ) : ℂ) • extend g u -
          ((u / p u : ℝ) : ℂ) • mg u)) +
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g u i) * Residual u i j * extend g u j).re
  have he := CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g hg
  have hE : ∀ i, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => extend g u i) (Set.Ioo 0 1) :=
    contDiffOn_pi.1 he
  have hB : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => B u i j) (Set.Ioo 0 1) :=
    CPhysWindowSmooth145.B_smooth
  have hR : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => R u i j) (Set.Ioo 0 1) :=
    CPhysWindowSmooth145.R_smooth
  have hZ : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => Z u i j) (Set.Ioo 0 1) := fun i j =>
    (CPhysWindowSmooth145.ofReal (hR i j)).add
      (contDiffOn_const.mul (CPhysWindowSmooth145.ofReal (hB i j)))
  have hK : ∀ i j, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => K u i j) (Set.Ioo 0 1) := by
    intro i j
    simp only [K, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    exact (CPhysWindowSmooth145.ofReal CPhysWindowSmooth145.coefficients.1).mul
      (ContDiffOn.sum fun k _ => contDiffOn_const.mul (hZ k j))
  have hJ : ContDiffOn ℝ (⊤ : ℕ∞) J (Set.Ioo 0 1) := by
    have hsum := ContDiffOn.sum (s := Finset.univ) fun i _ =>
      ContDiffOn.sum (s := Finset.univ) fun j _ =>
      ((Complex.conjCLE.contDiff.comp_contDiffOn (hE i)).mul (hK i j)).mul (hE j)
    exact Complex.reCLM.contDiff.comp_contDiffOn hsum
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) p (Set.Ioo 0 1) :=
    contDiffOn_const.sub (contDiffOn_id.pow 2)
  have hden : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 2 * u ≠ 0 := by
    intro u hu; exact mul_ne_zero (by norm_num) hu.1.ne'
  have hmg : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => mg u k) (Set.Ioo 0 1) := by
    intro k
    simp only [mg, mv, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    exact (contDiffOn_const.mul (hE k)).sub
      (contDiffOn_const.mul (ContDiffOn.sum fun j _ => contDiffOn_const.mul (hE j)))
  have hSqE : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => square (extend g u)) (Set.Ioo 0 1) := by
    have hn : ∀ k, ContDiffOn ℝ (⊤ : ℕ∞) (fun u => ‖extend g u k‖ ^ 2) (Set.Ioo 0 1) := by
      intro k
      simp only [Complex.sq_norm, Complex.normSq_apply]
      simpa only [pow_two, Function.comp_def, Complex.reCLM_apply, Complex.imCLM_apply] using
        ((Complex.reCLM.contDiff.comp_contDiffOn (hE k)).pow 2).add
          ((Complex.imCLM.contDiff.comp_contDiffOn (hE k)).pow 2)
    exact ContDiffOn.sum fun k _ => hn k
  have hPair : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun u => (∑ k : Fin 24, star (extend g u k) * mg u k).re) (Set.Ioo 0 1) := by
    have hsum := ContDiffOn.sum (s := Finset.univ) fun k _ =>
      (Complex.conjCLE.contDiff.comp_contDiffOn (hE k)).mul (hmg k)
    exact Complex.reCLM.contDiff.comp_contDiffOn hsum
  have hJR : ContDiffOn ℝ (⊤ : ℕ∞) JR (Set.Ioo 0 1) :=
    ((hp.div (contDiffOn_const.mul contDiffOn_id) hden).mul hSqE).sub
      (contDiffOn_id.mul hPair)
  have hCombined : ContDiffOn ℝ (⊤ : ℕ∞) (fun u => J u + JR u) (Set.Ioo 0 1) :=
    hJ.add hJR
  have hjp : ContinuousOn (deriv (fun u => J u + JR u)) (Set.Ioo 0 1) :=
    hCombined.continuousOn_deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_top)
  have hs := CPhysWindowSmooth145.coefficients.1.continuousOn
  have hEc : ∀ i, ContinuousOn (fun u => extend g u i) (Set.Ioo 0 1) :=
    fun i => (hE i).continuousOn
  have hDc := CPhysWindowSmooth145.profile_deriv_continuous n g hg
  have hBc : ∀ i j, ContinuousOn (fun u => (B u i j : ℂ)) (Set.Ioo 0 1) :=
    fun i j => (CPhysWindowSmooth145.ofReal (hB i j)).continuousOn
  have hRc : ∀ i j, ContinuousOn (fun u => (R u i j : ℂ)) (Set.Ioo 0 1) :=
    fun i j => (CPhysWindowSmooth145.ofReal (hR i j)).continuousOn
  let W : ℝ → C24 := fun u =>
    ((-(s u) : ℝ) : ℂ) • mv X (heightDeriv g u) +
      (mv (R u) (extend g u) + (Complex.I * (n : ℂ)) • mv (B u) (extend g u))
  have hW : ∀ i, ContinuousOn (fun u => W u i) (Set.Ioo 0 1) := by
    intro i
    simp only [W, mv, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((Complex.ofRealCLM.continuous.comp_continuousOn hs.neg).mul
      (continuousOn_finset_sum Finset.univ fun k _ => continuousOn_const.mul (hDc k))).add
      ((continuousOn_finset_sum Finset.univ fun k _ => (hRc i k).mul (hEc k)).add
        (continuousOn_const.mul
          (continuousOn_finset_sum Finset.univ fun k _ => (hBc i k).mul (hEc k))))
  have hSqW : ContinuousOn (fun u => square (W u)) (Set.Ioo 0 1) := by
    unfold square
    fun_prop
  have hOut : ContinuousOn (fun u => square (Tn n g u - (1 / 2 : ℂ) • extend g u))
      (Set.Ioo 0 1) := by
    apply hSqW.congr
    intro u hu
    change square (Tn n g u - (1 / 2 : ℂ) • extend g u) = square (W u)
    rw [CPhysLiteralOutputSquare140.output_split n g u hu.1 hu.2]
  have hid : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      square (Tn n g u - (1 / 2 : ℂ) • extend g u) =
        D u + deriv (fun v => J v + JR v) u := by
    intro u hu
    exact CPhysRiccatiCompletion145.literal_riccati_completion n g hg u hu.1 hu.2
  have hD : ContinuousOn D (Set.Ioo 0 1) := by
    apply (hOut.sub hjp).congr
    intro u hu
    have := hid u hu
    dsimp
    linarith

  have hm := domain_mass_integrable n g hg
  have hmcont := domain_mass_continuous n g hg
  have hO := CPhysDomainBnDensityIntegrable125.domain_bnDensity_integrable n g hg
  obtain ⟨ε, hε, hcol⟩ := hg.2
  obtain ⟨b, hb, hbmax⟩ := exists_between (lt_min hε zero_lt_one)
  have hbε : b < ε := hbmax.trans_le (min_le_left _ _)
  have hb1 : b < 1 := hbmax.trans_le (min_le_right _ _)
  have heb : extend g b = 0 :=
    CPhysDomainPoleJetBound122.collar_extend_zero g ε hcol b hbε
  have hJb : J b = 0 := by simp [J, heb]
  have hJRb : JR b = 0 := by simp [JR, heb, square]
  have hJlim : Tendsto J (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) :=
    CPhysOutputCurrentIdentification144.matrix_current_pole_limit n g hg
  have hJRlim : Tendsto JR (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    simpa only [JR, mg, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using
      CPhysRiccatiCurrentPole141.domain_riccati_current_pole_limit n g hg
  have hmassReal : (∫ u in Set.Ioo (0 : ℝ) 1, square (extend g u)) ≤
      (∫ u in Set.Ioo (0 : ℝ) 1,
        square (Tn n g u - (1 / 2 : ℂ) • extend g u)) := by
    apply exhaust_window (fun u => square (extend g u))
      (fun u => square (Tn n g u - (1 / 2 : ℂ) • extend g u))
      (fun u => J u + JR u) b hb hb1 hm hO (fun _ => square_nonneg _)
    · intro u hu
      have heu := CPhysDomainPoleJetBound122.collar_extend_zero g ε hcol u
        (hu.2.trans_lt hbε)
      simp [heu, square]
    · simpa only [add_zero] using hJlim.add hJRlim
    · intro c hbc hc
      have hw : Set.Icc b c ⊆ Set.Ioo (0 : ℝ) 1 := by
        intro u hu; exact ⟨hb.trans_le hu.1, hu.2.trans_lt hc⟩
      have hmWin : IntervalIntegrable (fun u => square (extend g u)) volume b c :=
        ContinuousOn.intervalIntegrable_of_Icc hbc.le (hmcont.mono hw)
      have hdWin : IntervalIntegrable D volume b c :=
        ContinuousOn.intervalIntegrable_of_Icc hbc.le (hD.mono hw)
      have hle : (∫ u in b..c, square (extend g u)) ≤ ∫ u in b..c, D u := by
        apply intervalIntegral.integral_mono_on hbc.le hmWin hdWin
        intro u hu
        have hi := hw hu
        have hp : 0 ≤ p u := by unfold p; nlinarith [hi.1, hi.2]
        have hsq := square_nonneg
          (heightDeriv g u - (((1 / (2 * u) : ℝ) : ℂ) • extend g u -
            ((u / p u : ℝ) : ℂ) • mg u))
        have hres := hpos u hi.1 hi.2 (extend g u)
        dsimp only [D]
        linarith [mul_nonneg hp hsq]
      have hidWin := CPhysRiccatiWindow149.literal_riccati_square_window n g hg b c hb hbc hc
      dsimp only at hidWin
      change (∫ u in b..c, square (Tn n g u - (1 / 2 : ℂ) • extend g u)) =
        (∫ u in b..c, D u) + (J c + JR c) - (J b + JR b) at hidWin
      rw [hJb, hJRb] at hidWin
      linarith
  rw [CPhysDomainBnDensityIntegrable125.domain_Bn_eq_ofReal_integral n g hg]
  rw [← ofReal_integral_eq_lintegral_ofReal hm
    (Eventually.of_forall (fun _ => square_nonneg _))]
  exact ENNReal.ofReal_le_ofReal hmassReal

end CPhysRiccatiMassBound162
