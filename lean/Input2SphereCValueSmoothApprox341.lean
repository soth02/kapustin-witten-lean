import Input2SphereScalarSmoothApprox341
import Mathlib.Analysis.Calculus.ContDiff.WithLp
set_option autoImplicit false
open KWSzaHtail258 Input2PolarTensorCore946 MeasureTheory
open scoped ContDiff ENNReal BigOperators Topology
namespace Input2SphereCValueSmoothApprox341

theorem uniform_ambient_cvalue_smooth_approx
    (g : Sphere3 → CValue) (hg : Continuous g) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Euc3 → CValue, ContDiff ℝ ∞ F ∧
      ∀ n : Sphere3, ‖F (n : Euc3) - g n‖ < ε := by
  have hε8 : 0 < ε / 8 := by positivity
  -- real and imaginary part of every complex slot `rk : Fin 8 × Fin 3`, approximated at `ε / 8`
  have hre : ∀ rk : Fin 8 × Fin 3, Continuous (fun n : Sphere3 => (g n rk).re) := fun rk =>
    Complex.continuous_re.comp ((EuclideanSpace.proj (𝕜 := ℂ) rk).continuous.comp hg)
  have him : ∀ rk : Fin 8 × Fin 3, Continuous (fun n : Sphere3 => (g n rk).im) := fun rk =>
    Complex.continuous_im.comp ((EuclideanSpace.proj (𝕜 := ℂ) rk).continuous.comp hg)
  choose Fre hFre hFre_approx using fun rk : Fin 8 × Fin 3 =>
    Input2SphereScalarSmoothApprox341.uniform_ambient_real_smooth_approx
      (fun n : Sphere3 => (g n rk).re) (hre rk) (ε / 8) hε8
  choose Fim hFim hFim_approx using fun rk : Fin 8 × Fin 3 =>
    Input2SphereScalarSmoothApprox341.uniform_ambient_real_smooth_approx
      (fun n : Sphere3 => (g n rk).im) (him rk) (ε / 8) hε8
  refine ⟨fun q : Euc3 => (WithLp.equiv 2 (Fin 8 × Fin 3 → ℂ)).symm
      (fun rk => (Fre rk q : ℂ) + Complex.I * (Fim rk q : ℂ)), ?_, ?_⟩
  · -- smoothness, slot by slot, through the real-linear inclusion `ℝ → ℂ`
    rw [contDiff_piLp]
    intro rk
    have h1 : ContDiff ℝ ∞ (fun q : Euc3 => ((Fre rk q : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hFre rk)
    have h2 : ContDiff ℝ ∞ (fun q : Euc3 => ((Fim rk q : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hFim rk)
    exact h1.add (contDiff_const.mul h2)
  · intro n
    set d : CValue := (WithLp.equiv 2 (Fin 8 × Fin 3 → ℂ)).symm
      (fun rk => (Fre rk (n : Euc3) : ℂ) + Complex.I * (Fim rk (n : Euc3) : ℂ)) - g n with hd
    -- each of the 24 complex slots contributes `re ^ 2 + im ^ 2 < 2 * (ε / 8) ^ 2`
    have hslot : ∀ rk : Fin 8 × Fin 3, ‖d rk‖ ^ 2 < 2 * (ε / 8) ^ 2 := by
      intro rk
      have hdre : (d rk).re = Fre rk (n : Euc3) - (g n rk).re := by
        simp [hd]
      have hdim : (d rk).im = Fim rk (n : Euc3) - (g n rk).im := by
        simp [hd]
      have ha := abs_lt.mp (hFre_approx rk n)
      have hb := abs_lt.mp (hFim_approx rk n)
      rw [Complex.sq_norm, Complex.normSq_apply, hdre, hdim]
      nlinarith [ha.1, ha.2, hb.1, hb.2]
    -- the actual Euclidean fibre norm: sum over all `24 = 8 * 3` slots
    have hsum : ‖d‖ ^ 2 < ε ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ rk : Fin 8 × Fin 3, ‖d rk‖ ^ 2
          < ∑ _rk : Fin 8 × Fin 3, 2 * (ε / 8) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun rk _ => hslot rk)
        _ = 48 * (ε / 8) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul]
            push_cast
            ring
        _ < ε ^ 2 := by nlinarith
    have hdn : 0 ≤ ‖d‖ := norm_nonneg d
    nlinarith

end Input2SphereCValueSmoothApprox341
