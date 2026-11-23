import CPhysUnit557PolynomialMultiplierJet237
import CPhysUnitPhysicalCompletion151
import CPhysTail016ConditionalWindow231
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557OriginalWindow240

theorem square_continuousOn {f : ℝ → C24} {U : Set ℝ}
    (hf : ContinuousOn f U) : ContinuousOn (fun t => square (f t)) U := by
  unfold square
  exact continuousOn_finset_sum Finset.univ fun k _ =>
    ((continuousOn_pi.1 hf) k).norm.pow 2

theorem energy_continuousOn (g : P) (hg : Dn 1 g) :
    ContinuousOn (AnDensity 1 g) (Set.Ioo 0 1) := by
  have he := (CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior 1 g hg).continuousOn
  have hd : ContinuousOn (heightDeriv g) (Set.Ioo 0 1) :=
    continuousOn_pi.2 (CPhysWindowSmooth145.profile_deriv_continuous 1 g hg)
  have ha : ContinuousOn (angular 1 g) (Set.Ioo 0 1) := by
    apply continuousOn_pi.2
    intro k
    simp only [angular, mv]
    exact (continuousOn_const.mul ((continuousOn_pi.1 he) k)).add
      (continuousOn_finset_sum Finset.univ fun j _ =>
        continuousOn_const.mul ((continuousOn_pi.1 he) j))
  have hp : ContinuousOn p (Set.Ioo 0 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have hp0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, p t ≠ 0 := by
    intro t ht
    have : 0 < p t := by unfold p; nlinarith [ht.1, ht.2]
    exact this.ne'
  exact (((square_continuousOn he).div_const 4).add (hp.mul (square_continuousOn hd))).add
    ((square_continuousOn ha).div hp hp0) |>.add
      ((square_continuousOn he).div (continuousOn_id.pow 2)
        (fun t ht => pow_ne_zero 2 ht.1.ne'))

theorem literal_unit557_original_window_of_residual
    (Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (hSym : ∀ j : Fin 8, (Cj j).transpose = Cj j)
    (g : P) (hg : Dn 1 g)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    let α : ℝ := 556 / 557;
    let δ : ℝ := 1 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Corr : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, ((2 * t - 1) ^ j.val) • Cj j;
    let Corrp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, (2 * (j.val : ℝ) * (2 * t - 1) ^ (j.val - 1)) • Cj j;
    let S : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (t • Λ - (p t / (2 * t)) • 1) + (t * p t) • Corr t;
    let Sp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (Λ + (1 / (2 * t ^ 2) + 1 / 2) • 1) +
      (1 - 3 * t ^ 2) • Corr t + (t * p t) • Corrp t;
    let B : ℝ → Mat24 := fun t => (M t).transpose * C t;
    let R : ℝ → Mat24 := fun t => B t * (G + a t • L) +
      (M t).transpose * V0 t - (1 / 2 : ℝ) • (1 : Mat24);
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j =>
      (R t i j : ℂ) + Complex.I * (B t i j : ℂ);
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ);
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let F : Matrix (Fin 24) (Fin 24) ℂ := Gc + Complex.I • 1;
    let Qinput : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (((1 / 4 + 1 / t ^ 2 : ℝ) : ℂ)) • 1 +
      (((p t)⁻¹ : ℝ) : ℂ) • (F.conjTranspose * F);
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t => (s t : ℂ) • (Xc * Z t);
    let Kp : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j => deriv (fun v => K v i j) t;
    let Pm : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (Z t).conjTranspose * Z t - Kp t - (δ : ℂ) • Qinput t;
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    let H : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      rho (Pm t) - (α * p t)⁻¹ • (S t * S t) + Sp t;
    let x : ℝ → Fin (24 + 24) → ℝ := fun t =>
      Fin.addCases (fun k => (extend g t k).re) (fun k => (extend g t k).im);
    let JH : ℝ → ℝ := fun t =>
      (∑ i : Fin 24, ∑ j : Fin 24,
        star (extend g t i) * K t i j * extend g t j).re;
    let JS : ℝ → ℝ := fun t =>
      ∑ i : Fin (24 + 24), x t i * ((S t).mulVec (x t)) i;
    (∀ t : ℝ, 0 < t → t < 1 → ∀ x : Fin (24 + 24) → ℝ,
      0 ≤ ∑ i : Fin (24 + 24), x i * ((H t).mulVec x) i) →
    δ * (∫ t in (0 : ℝ)..c, AnDensity 1 g t) ≤
      (∫ t in (0 : ℝ)..c, square (Tn 1 g t - (1 / 2 : ℂ) • extend g t)) -
        JH c + JS c := by
  classical
  intro α δ Λ Corr Corrp S Sp B R Z Xc Gc F Qinput K Kp Pm rho H x JH JS hPos
  let Out : ℝ → ℝ := fun t => square (Tn 1 g t - (1 / 2 : ℂ) • extend g t)
  let A : ℝ → ℝ := AnDensity 1 g
  let J : ℝ → ℝ := fun t => JH t - JS t
  let D : ℝ → ℝ := fun t => Out t - δ * A t
  have hjet : ∀ t : ℝ, 0 < t → t < 1 →
      (S t).transpose = S t ∧
        ∀ i j : Fin 48, HasDerivAt (fun v => S v i j) (Sp t i j) t := by
    intro t ht0 ht1
    exact CPhysUnit557PolynomialMultiplierJet237.polynomial_multiplier_symmetric_hasDerivAt
      Cj hSym t ht0 ht1
  have hpoint : ∀ t : ℝ, 0 < t → t < 1 → deriv J t ≤ D t := by
    intro t ht0 ht1
    have hid := CPhysUnitPhysicalCompletion151.actual_mode_one_completed_square
      g hg t ht0 ht1 S (Sp t) (hjet t ht0 ht1).2 (hjet t ht0 ht1).1
    change Out t - δ * A t = _ +
      (∑ i : Fin 48, x t i * ((H t).mulVec (x t)) i) + deriv J t at hid
    have hp : 0 < p t := by unfold p; nlinarith
    have hn := hPos t ht0 ht1 (x t)
    have hs : 0 ≤ (α * p t) *
        (∑ i : Fin 48,
          ((Fin.addCases (fun k : Fin 24 => (heightDeriv g t k).re)
            (fun k : Fin 24 => (heightDeriv g t k).im) i) +
              (α * p t)⁻¹ * ((S t).mulVec (x t)) i)^2) :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ α) hp.le)
        (Finset.sum_nonneg (fun i _ => sq_nonneg _))
    dsimp only [D]
    rw [hid]
    exact le_add_of_nonneg_left (add_nonneg hs hn)
  have hJdiff : ∀ t : ℝ, 0 < t → t < 1 → DifferentiableAt ℝ J t := by
    intro t ht0 ht1
    have he0 := CPhysDomainInteriorSmooth106.domain_extend_contDiffOn_interior 1 g hg
    have he : ∀ k, HasDerivAt (fun v => extend g v k) (heightDeriv g t k) t :=
      fun k => (differentiableAt_pi.1
        ((he0.contDiffAt (Ioo_mem_nhds ht0 ht1)).differentiableAt
          (by exact_mod_cast le_top)) k).hasDerivAt
    let d : Fin 48 → ℝ := fun i => Fin.addCases
      (fun k : Fin 24 => (heightDeriv g t k).re)
      (fun k : Fin 24 => (heightDeriv g t k).im) i
    have hx : ∀ i : Fin 48, HasDerivAt (fun v => x v i) (d i) t := by
      intro i
      refine Fin.addCases (m := 24) (n := 24) ?_ ?_ i
      · intro k
        simpa only [x, d, Fin.addCases_left, Function.comp_def, Complex.reCLM_apply]
          using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (he k)
      · intro k
        simpa only [x, d, Fin.addCases_right, Function.comp_def, Complex.imCLM_apply]
          using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (he k)
    have hJS := CPhysUnitRealCurrentJet107.real48_quadratic_current_hasDerivAt
      x S d (Sp t) t hx (hjet t ht0 ht1).2 (hjet t ht0 ht1).1
    have hJH := CPhysLiteralCurrentDerivative140.literal_current_hasDerivAt 1 g hg t ht0 ht1
    have hJHd : DifferentiableAt ℝ JH t := by
      simpa only [Int.cast_one, mul_one] using hJH.differentiableAt
    exact hJHd.sub hJS.differentiableAt
  have hJcont : ContinuousOn J (Set.Ioo 0 1) :=
    fun t ht => (hJdiff t ht.1 ht.2).continuousAt.continuousWithinAt
  have hOut : ContinuousOn Out (Set.Ioo 0 1) :=
    (CPhysTail016ConditionalWindow231.swi_D_continuousOn 1 g hg).2
  have hA : ContinuousOn A (Set.Ioo 0 1) := energy_continuousOn g hg
  have hD : ContinuousOn D (Set.Ioo 0 1) := hOut.sub (continuousOn_const.mul hA)
  obtain ⟨ε, hε, hcollar⟩ := hg.2
  have hz : ∀ t : ℝ, t < ε → extend g t = 0 := by
    intro t ht
    unfold KWCPhys363.extend
    split_ifs with hh
    · exact hcollar ⟨t, hh⟩ ht
    · rfl
  have hdz : ∀ t : ℝ, t < ε → heightDeriv g t = 0 := by
    intro t ht
    ext k
    change deriv (fun v => extend g v k) t = 0
    have heq : (fun v => extend g v k) =ᶠ[nhds t] (fun _ => (0 : ℂ)) := by
      filter_upwards [eventually_lt_nhds ht] with v hv
      simp only [hz v hv, Pi.zero_apply]
    rw [heq.deriv_eq]
    simp
  have hzero : ∀ t : ℝ, t < ε → Out t = 0 ∧ A t = 0 ∧ J t = 0 := by
    intro t ht
    have hxz : x t = 0 := by
      ext i
      refine Fin.addCases (m := 24) (n := 24) ?_ ?_ i <;> intro k <;>
        simp only [x, Fin.addCases_left, Fin.addCases_right, hz t ht,
          Pi.zero_apply, Complex.zero_re, Complex.zero_im]
    simp [Out, A, J, JH, JS, Tn, angular, mv, AnDensity, square,
      hz t ht, hdz t ht, hxz]
  have hOi := CPhysTail016ConditionalWindow231.collar_intervalIntegrable
    Out ε c hε hc0 hc1 hOut (fun t ht => (hzero t ht).1)
  have hAi := CPhysTail016ConditionalWindow231.collar_intervalIntegrable
    A ε c hε hc0 hc1 hA (fun t ht => (hzero t ht).2.1)
  have hDi : IntervalIntegrable D volume 0 c := hOi.sub (hAi.const_mul δ)
  obtain ⟨b, hb0, hbc, hbε⟩ : ∃ b : ℝ, 0 < b ∧ b < c ∧ b < ε := by
    obtain ⟨b, hb0, hbm⟩ := exists_between (lt_min hc0 hε)
    exact ⟨b, hb0, lt_of_lt_of_le hbm (min_le_left _ _),
      lt_of_lt_of_le hbm (min_le_right _ _)⟩
  have hsub : Set.Icc b c ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun t ht => ⟨lt_of_lt_of_le hb0 ht.1, lt_of_le_of_lt ht.2 hc1⟩
  have hFTC : J c - J b ≤ ∫ t in b..c, D t := by
    apply intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hbc.le
      (hJcont.mono hsub)
    · intro t ht
      exact (hJdiff t (lt_trans hb0 ht.1) (lt_trans ht.2 hc1)).hasDerivAt.hasDerivWithinAt
    · exact (hD.mono hsub).integrableOn_Icc
    · intro t ht
      exact hpoint t (lt_trans hb0 ht.1) (lt_trans ht.2 hc1)
  have hdrop : (∫ t in (0 : ℝ)..c, D t) = ∫ t in b..c, D t :=
    CPhysTail016ConditionalWindow231.collar_integral_eq D b c hb0 hbc.le
      (fun t ht => by
        have htε := lt_of_le_of_lt ht hbε
        simp only [D, (hzero t htε).1, (hzero t htε).2.1, mul_zero, sub_self]) hDi
  have hlin : (∫ t in (0 : ℝ)..c, D t) =
      (∫ t in (0 : ℝ)..c, Out t) - δ * (∫ t in (0 : ℝ)..c, A t) := by
    rw [intervalIntegral.integral_sub hOi (hAi.const_mul δ),
      intervalIntegral.integral_const_mul]
  rw [← hdrop, hlin, (hzero b hbε).2.2, sub_zero] at hFTC
  change δ * (∫ t in (0 : ℝ)..c, A t) ≤
    (∫ t in (0 : ℝ)..c, Out t) - JH c + JS c
  dsimp only [J] at hFTC
  linarith
end CPhysUnit557OriginalWindow240
