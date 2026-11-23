import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

set_option autoImplicit false

/-! Direct coordinate-grid proof of TELESCOPES.md's exact unit-net statement.
No compactness or completeness theorem is used. The only finite-dimensional
supplier is the orthonormal basis of the subspace itself. -/

namespace HRKUnitNet327

/-- Lower grid rounding, including both endpoints and every grid face. -/
theorem scalar_rounding (J : ℕ) (hJ : 0 < J) (a : ℝ)
    (ha0 : -1 ≤ a) (ha1 : a ≤ 1) :
    ∃ k : Fin (J + 1),
      0 ≤ a - (-1 + 2 * (k.val : ℝ) / (J : ℝ)) ∧
      a - (-1 + 2 * (k.val : ℝ) / (J : ℝ)) < 2 / (J : ℝ) := by
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hx0 : 0 ≤ (J : ℝ) * (a + 1) / 2 :=
    div_nonneg (mul_nonneg hJr.le (by linarith)) (by linarith)
  have hxJ : (J : ℝ) * (a + 1) / 2 ≤ (J : ℝ) := by nlinarith
  let k : Fin (J + 1) :=
    ⟨Nat.floor ((J : ℝ) * (a + 1) / 2),
      Nat.lt_succ_of_le (Nat.floor_le_of_le hxJ)⟩
  have hlo : (k.val : ℝ) ≤ (J : ℝ) * (a + 1) / 2 := Nat.floor_le hx0
  have hhi : (J : ℝ) * (a + 1) / 2 < (k.val : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have heq : (a - (-1 + 2 * (k.val : ℝ) / (J : ℝ))) * (J : ℝ) =
      (J : ℝ) * (a + 1) - 2 * (k.val : ℝ) := by
    field_simp
    <;> ring
  refine ⟨k, ?_, ?_⟩
  · nlinarith
  · apply (lt_div_iff₀ hJr).2
    nlinarith

/-- The explicitly degenerate subspace has the one-centre net `{0}`. -/
theorem bottom_unit_net
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : Set H, t.Finite ∧
      ∀ g : H, g ∈ (⊥ : Submodule ℝ H) → ‖g‖ ≤ 1 →
        ∃ y ∈ t, ‖g - y‖ < δ := by
  refine ⟨{0}, Set.finite_singleton 0, ?_⟩
  intro g hg _
  have hg0 : g = 0 := by simpa only [Submodule.mem_bot] using hg
  subst g
  exact ⟨0, Set.mem_singleton 0, by simpa using hδ⟩

end HRKUnitNet327

/-- A direct finite grid covers the closed unit ball of a finite-dimensional
real inner-product subspace in its original ambient norm. -/
theorem finite_dimensional_unit_net
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (V : Submodule ℝ H) [FiniteDimensional ℝ V]
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : Set H, t.Finite ∧
      ∀ g : H, g ∈ V → ‖g‖ ≤ 1 →
        ∃ y ∈ t, ‖g - y‖ < δ := by
  classical
  let m := Module.finrank ℝ V
  by_cases hm : m = 0
  · haveI : Subsingleton V := (Module.finrank_zero_iff (R := ℝ) (M := V)).1 hm
    refine ⟨{0}, Set.finite_singleton 0, ?_⟩
    intro g hg _
    have hx : (⟨g, hg⟩ : V) = 0 := Subsingleton.elim _ _
    have hg0 : g = 0 := congrArg (fun x : V => (x : H)) hx
    subst g
    exact ⟨0, Set.mem_singleton 0, by simpa using hδ⟩
  · let b := stdOrthonormalBasis ℝ V
    let J : ℕ := Nat.floor (2 * Real.sqrt (m : ℝ) / δ) + 1
    have hJ : 0 < J := Nat.succ_pos _
    have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
    have hJbig : 2 * Real.sqrt (m : ℝ) / δ < (J : ℝ) := by
      simpa only [J, Nat.cast_add, Nat.cast_one] using
        Nat.lt_floor_add_one (2 * Real.sqrt (m : ℝ) / δ)
    have hclose : 2 * Real.sqrt (m : ℝ) / (J : ℝ) < δ := by
      apply (div_lt_iff₀ hJr).2
      have hh := (div_lt_iff₀ hδ).1 hJbig
      nlinarith
    let center : (Fin m → Fin (J + 1)) → V := fun k =>
      b.repr.symm ((WithLp.equiv 2 (Fin m → ℝ)).symm
        (fun i => -1 + 2 * ((k i).val : ℝ) / (J : ℝ)))
    refine ⟨Set.range (fun k => (center k : H)), Set.finite_range _, ?_⟩
    intro g hg hgnorm
    let x : V := ⟨g, hg⟩
    have hxnorm : ‖x‖ ≤ 1 := hgnorm
    have hcoords : ∀ i : Fin m, -1 ≤ b.repr x i ∧ b.repr x i ≤ 1 := by
      intro i
      have hi : |b.repr x i| ≤ 1 := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le (b.repr x) i).trans
          ((b.repr.norm_map x).le.trans hxnorm)
      exact abs_le.mp hi
    let k : Fin m → Fin (J + 1) := fun i => Classical.choose
      (HRKUnitNet327.scalar_rounding J hJ (b.repr x i) (hcoords i).1 (hcoords i).2)
    have herr : ∀ i : Fin m,
        0 ≤ b.repr x i - (-1 + 2 * ((k i).val : ℝ) / (J : ℝ)) ∧
        b.repr x i - (-1 + 2 * ((k i).val : ℝ) / (J : ℝ)) < 2 / (J : ℝ) := by
      intro i
      exact Classical.choose_spec
        (HRKUnitNet327.scalar_rounding J hJ (b.repr x i) (hcoords i).1 (hcoords i).2)
    have hre : b.repr (x - center k) = b.repr x -
        (WithLp.equiv 2 (Fin m → ℝ)).symm
          (fun i => -1 + 2 * ((k i).val : ℝ) / (J : ℝ)) := by
      rw [b.repr.map_sub]
      simp only [center, b.repr.apply_symm_apply]
    have hsq : ‖x - center k‖ ^ 2 ≤ (m : ℝ) * (2 / (J : ℝ)) ^ 2 := by
      rw [← b.repr.norm_map (x - center k), PiLp.norm_sq_eq_of_L2]
      calc
        ∑ i : Fin m, ‖b.repr (x - center k) i‖ ^ 2 ≤
            ∑ _i : Fin m, (2 / (J : ℝ)) ^ 2 := by
          apply Finset.sum_le_sum
          intro i _
          rw [hre]
          change ‖b.repr x i - (-1 + 2 * ((k i).val : ℝ) / (J : ℝ))‖ ^ 2 ≤ _
          rw [Real.norm_eq_abs, abs_of_nonneg (herr i).1]
          exact pow_le_pow_left₀ (herr i).1 (herr i).2.le 2
        _ = (m : ℝ) * (2 / (J : ℝ)) ^ 2 := by simp
    have hsqeq : (m : ℝ) * (2 / (J : ℝ)) ^ 2 =
        (2 * Real.sqrt (m : ℝ) / (J : ℝ)) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      ring
    rw [hsqeq] at hsq
    have hnonneg : 0 ≤ 2 * Real.sqrt (m : ℝ) / (J : ℝ) := by positivity
    have hnorm : ‖x - center k‖ ≤ 2 * Real.sqrt (m : ℝ) / (J : ℝ) := by
      nlinarith [norm_nonneg (x - center k)]
    refine ⟨(center k : H), ⟨k, rfl⟩, ?_⟩
    have hambient : ‖g - (center k : H)‖ = ‖x - center k‖ := rfl
    rw [hambient]
    exact hnorm.trans_lt hclose
