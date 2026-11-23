import CPhysActualHighTailPotentialComparison223
import CPhysOutputSquareWindow145
import CPhysDomainWeightedHardyWindow120
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators
namespace CPhysTail016ConditionalWindow231

/-- Continuity of the SWI window density on the open interval (proof copied from the
accepted SWI window proof, which keeps it internal). -/
theorem swi_D_continuousOn
    (n : ℤ) (g : P) (hg : Dn n g) :
    let B : ℝ → Mat24 := fun u => (M u).transpose * C u
    let R : ℝ → Mat24 := fun u => B u * (G + a u • L) +
      (M u).transpose * V0 u - (1 / 2 : ℝ) • (1 : Mat24)
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u i j =>
      (R u i j : ℂ) + Complex.I * (n : ℂ) * (B u i j : ℂ)
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ)
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
      fun u => (s u : ℂ) • (Xc * Z u)
    let Kp : ℝ → Matrix (Fin 24) (Fin 24) ℂ :=
      fun u i j => deriv (fun v : ℝ => K v i j) u
    let J : ℝ → ℝ := fun u =>
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g u i) * K u i j * extend g u j).re
    let D : ℝ → ℝ := fun u =>
      p u * square (heightDeriv g u) +
        (∑ i : Fin 24, ∑ j : Fin 24,
          star (extend g u i) *
            ((Z u).conjTranspose * Z u -
              Kp u) i j *
              extend g u j).re
    ContinuousOn D (Set.Ioo 0 1) ∧
      ContinuousOn (fun u => square (Tn n g u - (1 / 2 : ℂ) • extend g u)) (Set.Ioo 0 1) := by
  intro B R Z Xc K Kp J D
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
  have hjp : ContinuousOn (deriv J) (Set.Ioo 0 1) :=
    hJ.continuousOn_deriv_of_isOpen isOpen_Ioo (by exact_mod_cast le_top)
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
      square (Tn n g u - (1 / 2 : ℂ) • extend g u) = D u + deriv J u := by
    intro u hu
    exact CPhysLiteralOutputSquare140.literal_output_square n g hg u hu.1 hu.2
  have hD : ContinuousOn D (Set.Ioo 0 1) := by
    apply (hOut.sub hjp).congr
    intro u hu
    have := hid u hu
    dsimp
    linarith
  exact ⟨hD, hOut⟩

/-- A function continuous on `(0,1)` and zero below a positive collar is interval
integrable on `[0,c]` for `c < 1`. -/
theorem collar_intervalIntegrable (F : ℝ → ℝ) (ε c : ℝ) (hε : 0 < ε) (hc0 : 0 < c)
    (hc1 : c < 1) (hF : ContinuousOn F (Set.Ioo 0 1)) (hz : ∀ x : ℝ, x < ε → F x = 0) :
    IntervalIntegrable F volume 0 c := by
  apply ContinuousOn.intervalIntegrable_of_Icc hc0.le
  intro x hx
  apply ContinuousAt.continuousWithinAt
  by_cases hxε : x < ε
  · have he : F =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [eventually_lt_nhds hxε] with y hy
      exact hz y hy
    exact continuousAt_const.congr_of_eventuallyEq he
  · exact hF.continuousAt (Ioo_mem_nhds (lt_of_lt_of_le hε (le_of_not_gt hxε))
      (lt_of_le_of_lt hx.2 hc1))

/-- Dropping the zero collar `[0,b]` from an interval integral. -/
theorem collar_integral_eq (F : ℝ → ℝ) (b c : ℝ) (hb : 0 < b) (hbc : b ≤ c)
    (hz : ∀ x : ℝ, x ≤ b → F x = 0) (hi : IntervalIntegrable F volume 0 c) :
    (∫ h in (0 : ℝ)..c, F h) = ∫ h in b..c, F h := by
  have h1 : IntervalIntegrable F volume 0 b := hi.mono_set (by
    rw [Set.uIcc_of_le hb.le, Set.uIcc_of_le (hb.le.trans hbc)]
    exact Set.Icc_subset_Icc le_rfl hbc)
  have h2 : IntervalIntegrable F volume b c := hi.mono_set (by
    rw [Set.uIcc_of_le hbc, Set.uIcc_of_le (hb.le.trans hbc)]
    exact Set.Icc_subset_Icc hb.le le_rfl)
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have h0 : (∫ h in (0 : ℝ)..b, F h) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun x hx => by
      rw [Set.uIcc_of_le hb.le] at hx
      exact hz x hx.2)]
    simp
  rw [h0, zero_add]

/-- Pointwise lower bound for the actual mode-`n` potential from ONE instance of the
explicit base-four hypothesis, via SPQ at mode 4 and HTM. -/
theorem potential_lower (n : ℤ) (hn : 4 ≤ n) (h : ℝ) (hh0 : 0 < h) (hh1 : h < 1)
    (u : C24)
    (h3 : 0 ≤
        square (fun k => Complex.I * (4 : ℂ) * u k +
          mv G u k + (a h : ℂ) * mv L u k) / p h +
        (∑ i : Fin 24, ∑ j : Fin 24, star (u i) *
          (CPhysOutputHermitianSymmetries134.lift
            (ZPN209.litN h (s h)) i j) * u j).re /
              (h ^ 2 * (q h) ^ 2) +
        (1 / (16 * h ^ 2) + 39 / 64) * square u -
        (1 / 16 : ℝ) * square
          (fun k => Complex.I * (4 : ℂ) * u k + mv G u k) / p h) :
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun v =>
      CPhysOutputHermitianSymmetries134.lift
        (CPhysOutputHermitianSymmetries134.R v) +
      (Complex.I * (n : ℂ)) • CPhysOutputHermitianSymmetries134.lift
        (CPhysOutputHermitianSymmetries134.B v)
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun v =>
      (s v : ℂ) • (CPhysOutputHermitianSymmetries134.lift X * Z v)
    let Kp : Matrix (Fin 24) (Fin 24) ℂ := fun i j => deriv (fun v : ℝ => K v i j) h
    (1 / 16 : ℝ) * square (fun k => Complex.I * (n : ℂ) * u k + mv G u k) / p h -
        (1 / (16 * h ^ 2) + 23 / 64) * square u ≤
      (∑ i : Fin 24, ∑ j : Fin 24, star (u i) *
        (((Z h).conjTranspose * Z h - Kp) i j) *
          u j).re := by
  intro Z K Kp
  dsimp only [Z, K, Kp]
  have h1 := CPhysActualHighTailPotentialComparison223.literal_high_tail_potential_comparison
    n hn h hh0 hh1 u
  have h2 := CPhysLiteralSignedPotentialQuadratic223.literal_signed_potential_quadratic
    4 h hh0 hh1 u
  dsimp only at h1 h2
  have e4 : ((4 : ℤ) : ℂ) = (4 : ℂ) := by norm_num
  simp only [e4] at h1 h2
  have hp : 0 < p h := by
    dsimp [p]
    nlinarith
  have hsq : 0 ≤ square u := Finset.sum_nonneg (fun k _ => sq_nonneg ‖u k‖)
  have hn4 : (0 : ℝ) ≤ (n : ℝ) - 4 := by
    have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hnn : 0 ≤ ((n : ℝ) - 4) * ((7 / 2 : ℝ) * square u) / p h :=
    div_nonneg (mul_nonneg hn4 (by positivity)) hp.le
  linarith

theorem literal_tail016_window_of_base_four
    (hBase : ∀ (h : ℝ), 0 < h → h < 1 → ∀ (u : C24),
      0 ≤
        square (fun k => Complex.I * (4 : ℂ) * u k +
          mv G u k + (a h : ℂ) * mv L u k) / p h +
        (∑ i : Fin 24, ∑ j : Fin 24, star (u i) *
          (CPhysOutputHermitianSymmetries134.lift
            (ZPN209.litN h (s h)) i j) * u j).re /
              (h ^ 2 * (q h) ^ 2) +
        (1 / (16 * h ^ 2) + 39 / 64) * square u -
        (1 / 16 : ℝ) * square
          (fun k => Complex.I * (4 : ℂ) * u k + mv G u k) / p h)
    (n : ℤ) (hn : 4 ≤ n) (g : P) (hg : Dn n g)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun h =>
      CPhysOutputHermitianSymmetries134.lift
        (CPhysOutputHermitianSymmetries134.R h) +
      (Complex.I * (n : ℂ)) • CPhysOutputHermitianSymmetries134.lift
        (CPhysOutputHermitianSymmetries134.B h);
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun h =>
      (s h : ℂ) • (CPhysOutputHermitianSymmetries134.lift X * Z h);
    let J : ℝ → ℝ := fun h =>
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g h i) * K h i j * extend g h j).re;
    (1 / 16 : ℝ) * (∫ h in (0 : ℝ)..c, AnDensity n g h) +
      (7 / 16 : ℝ) *
        (∫ h in (0 : ℝ)..c, p h * square (heightDeriv g h)) ≤
      (∫ h in (0 : ℝ)..c,
        square (Tn n g h - (1 / 2 : ℂ) • extend g h)) - J c := by
  intro Z K J
  obtain ⟨ε, hε, hcollar⟩ := hg.2
  have hz : ∀ x : ℝ, x < ε → extend g x = 0 := by
    intro x hx
    unfold KWCPhys363.extend
    split_ifs with hh
    · exact hcollar ⟨x, hh⟩ hx
    · rfl
  have hdz : ∀ x : ℝ, x < ε → heightDeriv g x = 0 := by
    intro x hx
    ext k
    change deriv (fun y => extend g y k) x = 0
    have heq : (fun y => extend g y k) =ᶠ[nhds x] (fun _ => (0 : ℂ)) := by
      filter_upwards [eventually_lt_nhds hx] with y hy
      simp only [hz y hy, Pi.zero_apply]
    rw [heq.deriv_eq]
    simp
  have hmin : 0 < min ε c := lt_min hε hc0
  obtain ⟨b, hb0, hbε, hbc⟩ : ∃ b : ℝ, 0 < b ∧ b < ε ∧ b < c :=
    ⟨min ε c / 2, half_pos hmin, lt_of_lt_of_le (half_lt_self hmin) (min_le_left _ _),
      lt_of_lt_of_le (half_lt_self hmin) (min_le_right _ _)⟩
  have he := CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior n g hg
  have hEc : ∀ i, ContinuousOn (fun u => extend g u i) (Set.Ioo 0 1) :=
    fun i => (contDiffOn_pi.1 he i).continuousOn
  have hDc := CPhysWindowSmooth145.profile_deriv_continuous n g hg
  have hsqE : ContinuousOn (fun u => square (extend g u)) (Set.Ioo 0 1) := by
    unfold square
    exact continuousOn_finset_sum _ fun k _ => (hEc k).norm.pow 2
  have hsqD : ContinuousOn (fun u => square (heightDeriv g u)) (Set.Ioo 0 1) := by
    unfold square
    exact continuousOn_finset_sum _ fun k _ => (hDc k).norm.pow 2
  have hsqA : ContinuousOn (fun u => square (angular n g u)) (Set.Ioo 0 1) := by
    unfold square angular mv
    exact continuousOn_finset_sum _ fun k _ =>
      ((continuousOn_const.mul (hEc k)).add
        (continuousOn_finset_sum _ fun j _ => continuousOn_const.mul (hEc j))).norm.pow 2
  have hpc : ContinuousOn p (Set.Ioo 0 1) := by
    unfold p
    fun_prop
  have hpne : ∀ x ∈ Set.Ioo (0 : ℝ) 1, p x ≠ 0 := by
    intro x hx
    apply ne_of_gt
    dsimp [p]
    nlinarith [hx.1, hx.2]
  have hh2ne : ∀ x ∈ Set.Ioo (0 : ℝ) 1, x ^ 2 ≠ 0 := fun x hx => pow_ne_zero _ hx.1.ne'
  let Dsq : ℝ → ℝ := fun h => p h * square (heightDeriv g h)
  let H2 : ℝ → ℝ := fun h => (1 / (4 * h ^ 2) + 3 / 4) * square (extend g h)
  let Kpw : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun h i j => deriv (fun v : ℝ => K v i j) h
  let Dw : ℝ → ℝ := fun h => p h * square (heightDeriv g h) +
    (∑ i : Fin 24, ∑ j : Fin 24, star (extend g h i) *
      (((Z h).conjTranspose * Z h - Kpw h) i j) * extend g h j).re
  let Out : ℝ → ℝ := fun h => square (Tn n g h - (1 / 2 : ℂ) • extend g h)
  let f : ℝ → ℝ := fun h =>
    (1 / 16 : ℝ) * AnDensity n g h + (15 / 16 : ℝ) * Dsq h - (1 / 2 : ℝ) * H2 h
  have hAc : ContinuousOn (AnDensity n g) (Set.Ioo 0 1) := by
    show ContinuousOn (fun h => square (extend g h) / 4 + p h * square (heightDeriv g h) +
      square (angular n g h) / p h + square (extend g h) / h ^ 2) (Set.Ioo 0 1)
    exact (((hsqE.div_const 4).add (hpc.mul hsqD)).add (hsqA.div hpc hpne)).add
      (hsqE.div (continuousOn_id.pow 2) hh2ne)
  have hDsqc : ContinuousOn Dsq (Set.Ioo 0 1) := hpc.mul hsqD
  have hH2c : ContinuousOn H2 (Set.Ioo 0 1) :=
    ((continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
      (fun x hx => mul_ne_zero four_ne_zero (hh2ne x hx))).add continuousOn_const).mul hsqE
  have hswiC := swi_D_continuousOn n g hg
  have hDwc : ContinuousOn Dw (Set.Ioo 0 1) := hswiC.1
  have hOutc : ContinuousOn Out (Set.Ioo 0 1) := hswiC.2
  have hzero : ∀ x : ℝ, x < ε →
      AnDensity n g x = 0 ∧ Dsq x = 0 ∧ H2 x = 0 ∧ Dw x = 0 ∧ Out x = 0 := by
    intro x hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [AnDensity, Dsq, H2, Dw, Out, angular, Tn, mv, square, hz x hx, hdz x hx]
  have hAi := collar_intervalIntegrable _ ε c hε hc0 hc1 hAc (fun x hx => (hzero x hx).1)
  have hDsqi := collar_intervalIntegrable Dsq ε c hε hc0 hc1 hDsqc
    (fun x hx => (hzero x hx).2.1)
  have hH2i := collar_intervalIntegrable H2 ε c hε hc0 hc1 hH2c
    (fun x hx => (hzero x hx).2.2.1)
  have hDwi := collar_intervalIntegrable Dw ε c hε hc0 hc1 hDwc
    (fun x hx => (hzero x hx).2.2.2.1)
  have hOuti := collar_intervalIntegrable Out ε c hε hc0 hc1 hOutc
    (fun x hx => (hzero x hx).2.2.2.2)
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) c, f x ≤ Dw x := by
    intro x hx
    by_cases hxε : x < ε
    · obtain ⟨h1, h2, h3, h4, -⟩ := hzero x hxε
      simp only [f, h1, h2, h3, h4]
      norm_num
    · have hx0 : 0 < x := lt_of_lt_of_le hε (le_of_not_gt hxε)
      have hx1 : x < 1 := lt_of_le_of_lt hx.2 hc1
      have hpl := potential_lower n hn x hx0 hx1 (extend g x) (hBase x hx0 hx1 (extend g x))
      dsimp only at hpl
      have hp : p x ≠ 0 := hpne x ⟨hx0, hx1⟩
      have hx2 : x ≠ 0 := hx0.ne'
      have key : f x = Dsq x + ((1 / 16 : ℝ) *
          square (fun k => Complex.I * (n : ℂ) * extend g x k + mv G (extend g x) k) / p x -
          (1 / (16 * x ^ 2) + 23 / 64) * square (extend g x)) := by
        have hang : angular n g x =
            fun k => Complex.I * (n : ℂ) * extend g x k + mv G (extend g x) k := rfl
        simp only [f, Dsq, H2, AnDensity]
        rw [hang]
        field_simp
        ring
      rw [key]
      dsimp only [Dw, Dsq, Z, K, Kpw]
      linarith
  have hfi : IntervalIntegrable f volume 0 c :=
    ((hAi.const_mul (1 / 16 : ℝ)).add (hDsqi.const_mul (15 / 16 : ℝ))).sub
      (hH2i.const_mul (1 / 2 : ℝ))
  have hmono := intervalIntegral.integral_mono_on hc0.le hfi hDwi hpoint
  have hfint : (∫ h in (0 : ℝ)..c, f h) =
      (1 / 16 : ℝ) * (∫ h in (0 : ℝ)..c, AnDensity n g h) +
        (15 / 16 : ℝ) * (∫ h in (0 : ℝ)..c, Dsq h) -
        (1 / 2 : ℝ) * (∫ h in (0 : ℝ)..c, H2 h) := by
    simp only [f]
    rw [intervalIntegral.integral_sub ((hAi.const_mul _).add (hDsqi.const_mul _))
        (hH2i.const_mul _),
      intervalIntegral.integral_add (hAi.const_mul _) (hDsqi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  have hhww : (∫ h in (0 : ℝ)..c, H2 h) ≤ ∫ h in (0 : ℝ)..c, Dsq h :=
    CPhysDomainWeightedHardyWindow120.domain_weighted_hardy_window n g hg c hc0 hc1
  have hswi : (∫ h in b..c, Out h) = (∫ h in b..c, Dw h) + J c - J b :=
    CPhysOutputSquareWindow145.literal_output_square_window n g hg b c hb0 hbc hc1
  have hJb : J b = 0 := by
    simp [J, hz b hbε]
  have hDw0 : (∫ h in (0 : ℝ)..c, Dw h) = ∫ h in b..c, Dw h :=
    collar_integral_eq Dw b c hb0 hbc.le
      (fun x hx => (hzero x (lt_of_le_of_lt hx hbε)).2.2.2.1) hDwi
  have hOut0 : (∫ h in (0 : ℝ)..c, Out h) = ∫ h in b..c, Out h :=
    collar_integral_eq Out b c hb0 hbc.le
      (fun x hx => (hzero x (lt_of_le_of_lt hx hbε)).2.2.2.2) hOuti
  show (1 / 16 : ℝ) * (∫ h in (0 : ℝ)..c, AnDensity n g h) +
      (7 / 16 : ℝ) * (∫ h in (0 : ℝ)..c, Dsq h) ≤ (∫ h in (0 : ℝ)..c, Out h) - J c
  linarith

end CPhysTail016ConditionalWindow231
