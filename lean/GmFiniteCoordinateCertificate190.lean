import GmFiniteCoordinateNeighborhood190
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
open scoped BigOperators
set_option autoImplicit false
set_option relaxedAutoImplicit false
namespace GmFiniteCoordinateCertificate190

theorem sum_get (L : List Term) (g : Term → ℝ) :
    (∑ i : Fin L.length, g (L.get i)) = (L.map g).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (g ∘ L.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]
theorem finite_coordinate_certificate190
    (q0 s0 m : ℕ) (hQ : q0 + s0 ≤ 2) (hm : m ≤ 6) :
    ∃ (N : ℕ) (c : Fin N → ℤ) (e : Fin N → Fin 6 → ℕ),
      (∀ i, e i 0 ≤ m ∧
        e i 1 + e i 2 + e i 3 ≤ m + q0 + s0 ∧
        e i 2 + e i 4 = q0 ∧ e i 3 + e i 5 = s0) ∧
      (∑ i : Fin N, |(c i : ℝ)|) ≤
        (∏ j ∈ Finset.range m, (3 * (j : ℝ) + 5)) ∧
      (∀ (x b u v w z r : ℝ)
        (hb : 0 ≤ b) (hr : 0 < x ^ 2 + b)
        (hrdef : r = Real.sqrt (x ^ 2 + b))
        (f : ℝ → ℝ) (hf : ContDiffAt ℝ 6 f r),
        iteratedDeriv m
          (fun t : ℝ =>
            f (Real.sqrt ((x + t) ^ 2 + b)) *
              ((u + v * t) / Real.sqrt ((x + t) ^ 2 + b)) ^ q0 *
              ((w + z * t) / Real.sqrt ((x + t) ^ 2 + b)) ^ s0) 0 =
          ∑ i : Fin N,
            (c i : ℝ) * v ^ (e i 4) * z ^ (e i 5) *
              iteratedDeriv (e i 0) f r *
              (x / r) ^ (e i 1) * (u / r) ^ (e i 2) *
              (w / r) ^ (e i 3) / r ^ (m - e i 0)) := by
  let L := terms q0 s0 m
  refine ⟨L.length, (fun i => (L.get i).c),
    (fun i => ![(L.get i).k,(L.get i).p,(L.get i).q,(L.get i).s,
      (L.get i).h1,(L.get i).h2]), ?_, ?_, ?_⟩
  · intro i
    exact terms_valid q0 s0 m (L.get i) (List.get_mem L i)
  · have hs : (∑ i : Fin L.length, |((L.get i).c : ℝ)|) = (mass L : ℝ) := by
      rw [sum_get L (fun e => |(e.c : ℝ)|)]
      unfold mass
      induction L with
      | nil => simp
      | cons e L ih => simp [Int.cast_natAbs, ih]
    rw [hs]
    have hmass := terms_mass q0 s0 m hQ
    have hc : (mass L : ℝ) ≤ (C m : ℝ) := by exact_mod_cast hmass
    simpa [C] using hc
  · intro x b u v w z r hb hr hrdef f hf
    have hf' : ContDiffAt ℝ 6 f (R x b 0) := by simpa [R,← hrdef] using hf
    obtain ⟨I,hI,h0,hE⟩ := neighborhood_identity q0 s0 x b u v w z hb hr f hf'
    have he := hE m hm 0 h0
    have hS : mono 0 0 q0 s0 x b u v w z f =
        (fun t : ℝ => f (Real.sqrt ((x+t)^2+b)) *
          ((u+v*t)/Real.sqrt ((x+t)^2+b))^q0 *
          ((w+z*t)/Real.sqrt ((x+t)^2+b))^s0) := by
      funext t; simp [mono,R]
    rw [hS] at he
    rw [he]
    let g : Term → ℝ := fun e => (e.c : ℝ) * v^e.h1 * z^e.h2 *
      iteratedDeriv e.k f r * (x/r)^e.p * (u/r)^e.q * (w/r)^e.s / r^(m-e.k)
    change eval m x b u v w z f L 0 = ∑ i : Fin L.length, g (L.get i)
    rw [sum_get]
    unfold eval
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    simp [g,value,mono,R,← hrdef]
    ring
end GmFiniteCoordinateCertificate190
