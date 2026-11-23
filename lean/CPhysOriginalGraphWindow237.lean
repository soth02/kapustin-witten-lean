import CPhysSignedPotentialGraphLower237
import CPhysTail016ConditionalWindow231
import CPhysAzimuthGraphComparison156
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators
namespace CPhysOriginalGraphWindow237
theorem literal_original_graph_window
    (n : ℤ) (hn : n ≠ 0) (g : P) (hg : Dn n g)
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
    (∫ h in (0 : ℝ)..c, AnDensity n g h) ≤
      (5 : ℝ) * (∫ h in (0 : ℝ)..c,
        square (Tn n g h - (1 / 2 : ℂ) • extend g h)) +
      (69 : ℝ) * (∫ h in (0 : ℝ)..c, square (extend g h)) -
      (5 : ℝ) * J c := by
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
    5 * Dw h + 69 * square (extend g h) + 4 * (H2 h - Dsq h)
  have hAc : ContinuousOn (AnDensity n g) (Set.Ioo 0 1) := by
    show ContinuousOn (fun h => square (extend g h) / 4 + p h * square (heightDeriv g h) +
      square (angular n g h) / p h + square (extend g h) / h ^ 2) (Set.Ioo 0 1)
    exact (((hsqE.div_const 4).add (hpc.mul hsqD)).add (hsqA.div hpc hpne)).add
      (hsqE.div (continuousOn_id.pow 2) hh2ne)
  have hDsqc : ContinuousOn Dsq (Set.Ioo 0 1) := hpc.mul hsqD
  have hH2c : ContinuousOn H2 (Set.Ioo 0 1) :=
    ((continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
      (fun x hx => mul_ne_zero four_ne_zero (hh2ne x hx))).add continuousOn_const).mul hsqE
  have hswiC := CPhysTail016ConditionalWindow231.swi_D_continuousOn n g hg
  have hDwc : ContinuousOn Dw (Set.Ioo 0 1) := hswiC.1
  have hOutc : ContinuousOn Out (Set.Ioo 0 1) := hswiC.2
  have hzero : ∀ x : ℝ, x < ε →
      AnDensity n g x = 0 ∧ Dsq x = 0 ∧ H2 x = 0 ∧ Dw x = 0 ∧ Out x = 0 := by
    intro x hx
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [AnDensity, Dsq, H2, Dw, Out, angular, Tn, mv, square, hz x hx, hdz x hx]
  have hAi := CPhysTail016ConditionalWindow231.collar_intervalIntegrable _ ε c hε hc0 hc1 hAc (fun x hx => (hzero x hx).1)
  have hDsqi := CPhysTail016ConditionalWindow231.collar_intervalIntegrable Dsq ε c hε hc0 hc1 hDsqc
    (fun x hx => (hzero x hx).2.1)
  have hH2i := CPhysTail016ConditionalWindow231.collar_intervalIntegrable H2 ε c hε hc0 hc1 hH2c
    (fun x hx => (hzero x hx).2.2.1)
  have hDwi := CPhysTail016ConditionalWindow231.collar_intervalIntegrable Dw ε c hε hc0 hc1 hDwc
    (fun x hx => (hzero x hx).2.2.2.1)
  have hOuti := CPhysTail016ConditionalWindow231.collar_intervalIntegrable Out ε c hε hc0 hc1 hOutc
    (fun x hx => (hzero x hx).2.2.2.2)
  have hMi := CPhysTail016ConditionalWindow231.collar_intervalIntegrable
    (fun h => square (extend g h)) ε c hε hc0 hc1 hsqE
    (fun x hx => by simp [hz x hx, square])
  have hfi : IntervalIntegrable f volume 0 c :=
    ((hDwi.const_mul 5).add (hMi.const_mul 69)).add
      ((hH2i.sub hDsqi).const_mul 4)
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) c, AnDensity n g x ≤ f x := by
    intro x hx
    by_cases hxε : x < ε
    · obtain ⟨h1, h2, h3, h4, -⟩ := hzero x hxε
      simp [f, h1, h2, h3, h4, hz x hxε, square]
    · have hx0 : 0 < x := lt_of_lt_of_le hε (le_of_not_gt hxε)
      have hx1 : x < 1 := lt_of_le_of_lt hx.2 hc1
      have hp : 0 < p x := CPhysAzimuthGraphComparison156.p_pos x hx0 hx1
      have hp1 : p x ≤ 1 := by unfold p; nlinarith [sq_nonneg x]
      have hm := CPhysAzimuthGraphComparison156.square_nonneg (extend g x)
      have hcov := div_nonneg (CPhysAzimuthGraphComparison156.square_nonneg
        (fun k => Complex.I * (n : ℂ) * extend g x k +
          mv G (extend g x) k + (a x : ℂ) * mv L (extend g x) k)) hp.le
      have hagc : square (angular n g x) / p x ≤
          2 * square (fun k => Complex.I * (n : ℂ) * extend g x k +
            mv G (extend g x) k + (a x : ℂ) * mv L (extend g x) k) / p x +
          8 * p x * square (extend g x) :=
        CPhysAzimuthGraphComparison156.ordinary_azimuth_le_covariant n x hx0 hx1 (extend g x)
      have hwlb := CPhysSignedPotentialGraphLower237.literal_signed_potential_graph_lower
        n x hx0 hx1 (extend g x)
      have hmass : p x * square (extend g x) ≤ square (extend g x) := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hp1) hm]
      have hH : square (extend g x) / x ^ 2 =
          4 * H2 x - 3 * square (extend g x) := by
        dsimp only [H2]
        field_simp
        <;> ring
      dsimp only at hwlb
      dsimp only [f, Dw, Dsq, Z, K, Kpw]
      change square (extend g x) / 4 + p x * square (heightDeriv g x) +
        square (angular n g x) / p x + square (extend g x) / x^2 ≤ _
      rw [hH]
      rw [mul_div_assoc] at hagc
      linarith
  have hmono := intervalIntegral.integral_mono_on hc0.le hAi hfi hpoint
  have hfint : (∫ h in (0 : ℝ)..c, f h) =
      5 * (∫ h in (0 : ℝ)..c, Dw h) +
      69 * (∫ h in (0 : ℝ)..c, square (extend g h)) +
      4 * ((∫ h in (0 : ℝ)..c, H2 h) - (∫ h in (0 : ℝ)..c, Dsq h)) := by
    simp only [f]
    rw [intervalIntegral.integral_add ((hDwi.const_mul _).add (hMi.const_mul _))
        ((hH2i.sub hDsqi).const_mul _),
      intervalIntegral.integral_add (hDwi.const_mul _) (hMi.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hH2i hDsqi]
  have hhww : (∫ h in (0 : ℝ)..c, H2 h) ≤ ∫ h in (0 : ℝ)..c, Dsq h :=
    CPhysDomainWeightedHardyWindow120.domain_weighted_hardy_window n g hg c hc0 hc1
  have hswi : (∫ h in b..c, Out h) = (∫ h in b..c, Dw h) + J c - J b :=
    CPhysOutputSquareWindow145.literal_output_square_window n g hg b c hb0 hbc hc1
  have hJb : J b = 0 := by
    simp [J, hz b hbε]
  have hDw0 : (∫ h in (0 : ℝ)..c, Dw h) = ∫ h in b..c, Dw h :=
    CPhysTail016ConditionalWindow231.collar_integral_eq Dw b c hb0 hbc.le
      (fun x hx => (hzero x (lt_of_le_of_lt hx hbε)).2.2.2.1) hDwi
  have hOut0 : (∫ h in (0 : ℝ)..c, Out h) = ∫ h in b..c, Out h :=
    CPhysTail016ConditionalWindow231.collar_integral_eq Out b c hb0 hbc.le
      (fun x hx => (hzero x (lt_of_le_of_lt hx hbε)).2.2.2.2) hOuti
  show (∫ h in (0 : ℝ)..c, AnDensity n g h) ≤
    5 * (∫ h in (0 : ℝ)..c, Out h) +
    69 * (∫ h in (0 : ℝ)..c, square (extend g h)) - 5 * J c
  linarith
end CPhysOriginalGraphWindow237
