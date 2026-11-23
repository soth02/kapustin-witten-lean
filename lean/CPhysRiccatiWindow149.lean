import CPhysRiccatiCompletion145
import CPhysWindowSmooth145
import CPhysRiccatiCurrentDerivative145
import CPhysLiteralCurrentDerivative140
import CPhysDomainInteriorSmooth106
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
open MeasureTheory
open scoped BigOperators Matrix
namespace CPhysRiccatiWindow149
open KWCPhys363
theorem literal_riccati_square_window
    (n : ℤ) (g : P) (hg : Dn n g)
    (b c : ℝ) (hb : 0 < b) (hbc : b < c) (hc : c < 1) :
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
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ)
    let Mn : Matrix (Fin 24) (Fin 24) ℂ :=
      (n : ℂ) • (1 : Matrix (Fin 24) (Fin 24) ℂ) - Complex.I • Gc
    let mg : ℝ → C24 := fun u =>
      (n : ℂ) • extend g u - Complex.I • mv G (extend g u)
    let JR : ℝ → ℝ := fun u =>
      (p u / (2 * u)) * square (extend g u) -
        u * (∑ k : Fin 24, star (extend g u k) * mg u k).re
    let Residual : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun u =>
      (Z u).conjTranspose * Z u -
        Kp u +
        ((1 / (4 * u ^ 2) + 3 / 4 : ℝ) : ℂ) • 1 +
        (2 : ℂ) • Mn - ((u ^ 2 / p u : ℝ) : ℂ) • (Mn * Mn)
    let D : ℝ → ℝ := fun u =>
      p u * square
        (heightDeriv g u -
          (((1 / (2 * u) : ℝ) : ℂ) • extend g u -
            ((u / p u : ℝ) : ℂ) • mg u)) +
        (∑ i : Fin 24, ∑ j : Fin 24,
          star (extend g u i) * Residual u i j * extend g u j).re
    (∫ u in b..c, square (Tn n g u - (1 / 2 : ℂ) • extend g u)) =
      (∫ u in b..c, D u) + (J c + JR c) - (J b + JR b) := by
  intro B R Z Xc K Kp J Gc Mn mg JR Residual D
  have hw : Set.Icc b c ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro u hu; exact ⟨hb.trans_le hu.1, hu.2.trans_lt hc⟩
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
  have hjint : IntervalIntegrable (deriv (fun u => J u + JR u)) volume b c :=
    ContinuousOn.intervalIntegrable_of_Icc hbc.le (hjp.mono hw)
  have hFTC : (∫ u in b..c, deriv (fun u => J u + JR u) u) =
      (J c + JR c) - (J b + JR b) := by
    apply intervalIntegral.integral_deriv_eq_sub _ hjint
    intro u hu
    rw [Set.uIcc_of_le hbc.le] at hu
    exact (hCombined.contDiffAt (Ioo_mem_nhds (hw hu).1 (hw hu).2)).differentiableAt
      (by exact_mod_cast le_top)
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
  have hdint : IntervalIntegrable D volume b c :=
    ContinuousOn.intervalIntegrable_of_Icc hbc.le (hD.mono hw)
  calc
    (∫ u in b..c, square (Tn n g u - (1 / 2 : ℂ) • extend g u)) =
        ∫ u in b..c, D u + deriv (fun v => J v + JR v) u := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hbc.le] at hu
      exact hid u (hw hu)
    _ = (∫ u in b..c, D u) + (∫ u in b..c, deriv (fun v => J v + JR v) u) :=
      intervalIntegral.integral_add hdint hjint
    _ = (∫ u in b..c, D u) + (J c + JR c) - (J b + JR b) := by rw [hFTC]; ring
end CPhysRiccatiWindow149
