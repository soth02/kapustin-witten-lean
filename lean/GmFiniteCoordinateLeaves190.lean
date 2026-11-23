import GmCoordinateMonomialDerivative187
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped BigOperators Topology
namespace GmFiniteCoordinateCertificate190

-- Locality holds for arbitrary functions, with no smooth extension premise.
theorem within_eq_on_open (W : Set ℝ) (f : ℝ → ℝ) (hW : IsOpen W)
    (k : ℕ) (z : ℝ) (hz : z ∈ W) :
    iteratedDerivWithin k f W z = iteratedDeriv k f z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ,
      derivWithin_of_isOpen hW hz]
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hW.mem_nhds hz] with y hy
    exact ih y hy

theorem jet_on_open (W : Set ℝ) (f : ℝ → ℝ) (hW : IsOpen W)
    (hf : ContDiffOn ℝ 6 f W) (k : ℕ) (hk : k < 6) (z : ℝ) (hz : z ∈ W) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f z) z := by
  have hk' : (k : WithTop ℕ∞) < 6 := by exact_mod_cast hk
  have hd := (hf.differentiableOn_iteratedDerivWithin hk' hW.uniqueDiffOn z hz).differentiableAt (hW.mem_nhds hz)
  have he : iteratedDeriv k f =ᶠ[nhds z] iteratedDerivWithin k f W := by
    filter_upwards [hW.mem_nhds hz] with y hy
    exact (within_eq_on_open W f hW k y hy).symm
  have hh := hd.hasDerivAt.congr_of_eventuallyEq he
  rw [iteratedDeriv_succ]
  apply hh.congr_deriv
  exact he.symm.deriv_eq

-- The exact frozen existential at m=0; the full target remains in STATEMENT.lean.txt.
theorem finite_coordinate_certificate190_zero
    (q0 s0 : ℕ) (hQ : q0 + s0 ≤ 2) :
    ∃ (N : ℕ) (c : Fin N → ℤ) (e : Fin N → Fin 6 → ℕ),
      (∀ i, e i 0 ≤ 0 ∧
        e i 1 + e i 2 + e i 3 ≤ 0 + q0 + s0 ∧
        e i 2 + e i 4 = q0 ∧ e i 3 + e i 5 = s0) ∧
      (∑ i : Fin N, |(c i : ℝ)|) ≤
        (∏ j ∈ Finset.range 0, (3 * (j : ℝ) + 5)) ∧
      (∀ (x b u v w z r : ℝ)
        (hb : 0 ≤ b) (hr : 0 < x ^ 2 + b)
        (hrdef : r = Real.sqrt (x ^ 2 + b))
        (f : ℝ → ℝ) (hf : ContDiffAt ℝ 6 f r),
        iteratedDeriv 0
          (fun t : ℝ =>
            f (Real.sqrt ((x + t) ^ 2 + b)) *
              ((u + v * t) / Real.sqrt ((x + t) ^ 2 + b)) ^ q0 *
              ((w + z * t) / Real.sqrt ((x + t) ^ 2 + b)) ^ s0) 0 =
          ∑ i : Fin N,
            (c i : ℝ) * v ^ (e i 4) * z ^ (e i 5) *
              iteratedDeriv (e i 0) f r *
              (x / r) ^ (e i 1) * (u / r) ^ (e i 2) *
              (w / r) ^ (e i 3) / r ^ (0 - e i 0)) := by
  refine ⟨1, (fun _ => 1), (fun _ => ![0,0,q0,s0,0,0]), ?_, ?_, ?_⟩
  · intro i; simp
  · simp
  · intro x b u v w z r hb hr hrdef f hf
    simp [hrdef]

end GmFiniteCoordinateCertificate190
