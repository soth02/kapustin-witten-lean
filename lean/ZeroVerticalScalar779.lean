import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace ZeroVerticalScalar779

theorem update_ray (q : Fin 2 → ℝ) (a y : ℝ) :
    Function.update ![q 0, q 1, a] 2 y = ![q 0, q 1, y] := by
  ext i
  fin_cases i <;> simp [Function.update_apply]

theorem ray_contDiff (q : Fin 2 → ℝ) :
    ContDiff ℝ ∞ (fun y : ℝ => ![q 0, q 1, y]) := by
  have heq : Function.update ![q 0, q 1, (1 : ℝ)] (2 : Fin 3) =
      (fun y : ℝ => ![q 0, q 1, y]) := funext (update_ray q 1)
  rw [← heq]
  exact contDiff_update (𝕜 := ℝ) (∞ : WithTop ℕ∞) _ _

theorem halfSpace_open : IsOpen {z : Fin 3 → ℝ | 0 < z 2} :=
  isOpen_lt continuous_const (continuous_apply 2)

/-- No trace assumption: a smooth scalar field with zero vertical derivative is constant
on each positive vertical ray. In particular the conclusion need not be zero. -/
theorem vertical_const (f : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiffOn ℝ ∞ f {z | 0 < z 2})
    (hd : ∀ z : Fin 3 → ℝ, 0 < z 2 →
      deriv (fun s => f (Function.update z 2 s)) (z 2) = 0)
    (q : Fin 2 → ℝ) (y : ℝ) (hy : 0 < y) :
    f ![q 0, q 1, y] = f ![q 0, q 1, 1] := by
  have hdiff : DifferentiableOn ℝ (fun s : ℝ => f ![q 0, q 1, s]) (Ioi 0) := by
    intro s hs
    have hfs : ContDiffAt ℝ ∞ f ![q 0, q 1, s] :=
      hf.contDiffAt (halfSpace_open.mem_nhds (by simpa using hs))
    exact ((hfs.differentiableAt (by simp)).comp s
      (((ray_contDiff q).differentiable (by simp)) s)).differentiableWithinAt
  have hzero : (Ioi (0 : ℝ)).EqOn (deriv (fun s : ℝ => f ![q 0, q 1, s])) 0 := by
    intro s hs
    simpa only [update_ray, Matrix.cons_val_two, Pi.zero_apply] using
      hd ![q 0, q 1, s] (by simpa using hs)
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
    hdiff hzero hy (by norm_num)

/-- Smooth horizontal tests separate continuous scalar functions. -/
theorem continuous_zero_of_tests (g : (Fin 2 → ℝ) → ℝ) (hg : Continuous g)
    (ht : ∀ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ q, g q * φ q) = 0) : ∀ q, g q = 0 := by
  have hae : ∀ᵐ q, g q = 0 :=
    ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable
      (fun φ hφ hc => by simpa only [smul_eq_mul, mul_comm] using ht φ hφ hc)
  have heq : g = (0 : (Fin 2 → ℝ) → ℝ) :=
    (hg.ae_eq_iff_eq volume continuous_const).mp hae
  exact fun q => congrFun heq q

theorem scalar_zero (f : (Fin 3 → ℝ) → ℝ)
    (hf : ContDiffOn ℝ ∞ f {z | 0 < z 2})
    (hd : ∀ z : Fin 3 → ℝ, 0 < z 2 →
      deriv (fun s => f (Function.update z 2 s)) (z 2) = 0)
    (ht : ∀ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      Tendsto (fun y : ℝ => ∫ q, f ![q 0, q 1, y] * φ q)
        (nhdsWithin 0 (Ioi 0)) (nhds 0)) :
    ∀ z : Fin 3 → ℝ, 0 < z 2 → f z = 0 := by
  let g : (Fin 2 → ℝ) → ℝ := fun q => f ![q 0, q 1, 1]
  have hc : Continuous (fun q : Fin 2 → ℝ => (![q 0, q 1, (1 : ℝ)] : Fin 3 → ℝ)) := by
    apply continuous_pi
    intro i
    fin_cases i
    · simpa using (continuous_apply (0 : Fin 2))
    · simpa using (continuous_apply (1 : Fin 2))
    · exact continuous_const
  have hg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro q
    exact (hf.continuousOn.continuousAt
      (halfSpace_open.mem_nhds (by change (0 : ℝ) < 1; norm_num))).comp hc.continuousAt
  have hg0 : ∀ q, g q = 0 := by
    apply continuous_zero_of_tests g hg
    intro φ hφ hs
    have heq : (fun y : ℝ => ∫ q, f ![q 0, q 1, y] * φ q) =ᶠ[nhdsWithin 0 (Ioi 0)]
        (fun _ => ∫ q, g q * φ q) := by
      filter_upwards [self_mem_nhdsWithin] with y hy
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun q => by
        change f ![q 0, q 1, y] * φ q = f ![q 0, q 1, 1] * φ q
        rw [vertical_const f hf hd q y hy])
    have ht0 : Tendsto (fun _ : ℝ => ∫ q, g q * φ q) (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
      (ht φ hφ hs).congr' heq
    exact tendsto_nhds_unique tendsto_const_nhds ht0
  intro z hz
  have hzvec : (![z 0, z 1, z 2] : Fin 3 → ℝ) = z := by
    ext i
    fin_cases i <;> rfl
  calc
    f z = f ![z 0, z 1, z 2] := congrArg f hzvec.symm
    _ = g ![z 0, z 1] := by
      simpa only [g, Matrix.cons_val_zero, Matrix.cons_val_one] using
        (vertical_const f hf hd ![z 0, z 1] (z 2) hz)
    _ = 0 := hg0 _

end ZeroVerticalScalar779
