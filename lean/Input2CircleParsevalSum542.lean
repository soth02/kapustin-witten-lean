import Input2CircleParseval542
import OrbitComplete

set_option autoImplicit false

open MeasureTheory
open scoped InnerProductSpace

namespace Input2CircleParsevalSum542

section Helpers

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The type-`k` vectors of `U`: `U t y = phase k t • y` for every `t`. -/
noncomputable def typeSpace (U : ℝ → H →L[ℂ] H) (k : ℤ) : Submodule ℂ H where
  carrier := {y | ∀ t : ℝ, U t y = CirclePairing1416.phase k t • y}
  add_mem' := by
    intro a b ha hb t
    rw [map_add, ha t, hb t, smul_add]
  zero_mem' := by
    intro t
    simp
  smul_mem' := by
    intro c a ha t
    rw [map_smul, ha t, smul_comm]

/-- The normalized circle-type projection `x_k := (2π)⁻¹ • project U k x`. -/
noncomputable def nproj (U : ℝ → H →L[ℂ] H) (k : ℤ) (x : H) : H :=
  (((2 * Real.pi)⁻¹ : ℝ) : ℂ) • CirclePairing1416.project U k x

/-- Each normalized projection is of type `k` (1416 equivariance). -/
lemma nproj_type (U : ℝ → H →L[ℂ] H) (hc : ∀ x : H, Continuous (fun s : ℝ => U s x))
    (hper : ∀ s : ℝ, U (s + 2 * Real.pi) = U s)
    (hadd : ∀ (s t : ℝ) (x : H), U (s + t) x = U s (U t x)) (k : ℤ) (x : H) :
    ∀ t : ℝ, U t (nproj U k x) = CirclePairing1416.phase k t • nproj U k x := by
  intro t
  unfold nproj
  rw [map_smul, CirclePairing1416.project_equivariant U hc hper hadd k t x, smul_comm]

/-- The type spaces form an orthogonal family (eigen_orthogonal). -/
lemma typeSpace_orthogonal (U : ℝ → H →L[ℂ] H) (hiso : ∀ (s : ℝ) (x : H), ‖U s x‖ = ‖x‖) :
    OrthogonalFamily ℂ (fun k : ℤ => typeSpace U k) (fun k => (typeSpace U k).subtypeₗᵢ) := by
  intro j k hjk v w
  exact Input2CircleParseval542.eigen_orthogonal U hiso j k hjk v w v.2 w.2

/-- `x - ∑_{k ∈ S} x_k` is orthogonal to each `x_j`, `j ∈ S`. -/
lemma inner_sub_sum (U : ℝ → H →L[ℂ] H) (hc : ∀ x : H, Continuous (fun s : ℝ => U s x))
    (hper : ∀ s : ℝ, U (s + 2 * Real.pi) = U s)
    (hadd : ∀ (s t : ℝ) (x : H), U (s + t) x = U s (U t x))
    (hzero : U 0 = ContinuousLinearMap.id ℂ H)
    (hiso : ∀ (s : ℝ) (x : H), ‖U s x‖ = ‖x‖) (x : H) (S : Finset ℤ) (j : ℤ) (hj : j ∈ S) :
    ⟪x - ∑ k ∈ S, nproj U k x, nproj U j x⟫_ℂ = 0 := by
  rw [inner_sub_left, sum_inner, Finset.sum_eq_single j]
  · have h := Input2CircleParseval542.project_orthogonal U hc hadd hzero hiso j x
      (nproj U j x) (nproj_type U hc hper hadd j x)
    rw [inner_sub_left] at h
    exact h
  · intro k _ hkj
    exact Input2CircleParseval542.eigen_orthogonal U hiso k j hkj _ _
      (nproj_type U hc hper hadd k x) (nproj_type U hc hper hadd j x)
  · intro hjS
    exact absurd hj hjS

/-- Finite Pythagoras for the normalized projections. -/
lemma norm_sum_nproj (U : ℝ → H →L[ℂ] H) (hc : ∀ x : H, Continuous (fun s : ℝ => U s x))
    (hper : ∀ s : ℝ, U (s + 2 * Real.pi) = U s)
    (hadd : ∀ (s t : ℝ) (x : H), U (s + t) x = U s (U t x))
    (hiso : ∀ (s : ℝ) (x : H), ‖U s x‖ = ‖x‖) (x : H) (S : Finset ℤ) :
    ‖∑ k ∈ S, nproj U k x‖ ^ 2 = ∑ k ∈ S, ‖nproj U k x‖ ^ 2 :=
  (typeSpace_orthogonal U hiso).norm_sum
    (fun k => (⟨nproj U k x, nproj_type U hc hper hadd k x⟩ : typeSpace U k)) S

/-- Finite Bessel inequality. -/
lemma bessel (U : ℝ → H →L[ℂ] H) (hc : ∀ x : H, Continuous (fun s : ℝ => U s x))
    (hper : ∀ s : ℝ, U (s + 2 * Real.pi) = U s)
    (hadd : ∀ (s t : ℝ) (x : H), U (s + t) x = U s (U t x))
    (hzero : U 0 = ContinuousLinearMap.id ℂ H)
    (hiso : ∀ (s : ℝ) (x : H), ‖U s x‖ = ‖x‖) (x : H) (S : Finset ℤ) :
    ∑ k ∈ S, ‖nproj U k x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have horth : ⟪x - ∑ k ∈ S, nproj U k x, ∑ k ∈ S, nproj U k x⟫_ℂ = 0 := by
    rw [inner_sum]
    exact Finset.sum_eq_zero (fun j hj => inner_sub_sum U hc hper hadd hzero hiso x S j hj)
  have h := norm_add_sq (𝕜 := ℂ) (x - ∑ k ∈ S, nproj U k x) (∑ k ∈ S, nproj U k x)
  rw [sub_add_cancel, horth, map_zero, mul_zero, add_zero,
    norm_sum_nproj U hc hper hadd hiso x S] at h
  rw [h]
  nlinarith [sq_nonneg ‖x - ∑ k ∈ S, nproj U k x‖]

/-- `project U k` as a continuous linear map (linearity of the interval integral of the
continuous integrand; bound `norm_project_le`). -/
noncomputable def projCLM (U : ℝ → H →L[ℂ] H) (hc : ∀ x : H, Continuous (fun s : ℝ => U s x))
    (hiso : ∀ (s : ℝ) (x : H), ‖U s x‖ = ‖x‖) (k : ℤ) : H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := CirclePairing1416.project U k
      map_add' := fun a b => by
        unfold CirclePairing1416.project
        have hfun : (fun s : ℝ => CirclePairing1416.phase (-k) s • U s (a + b))
            = fun s : ℝ => CirclePairing1416.phase (-k) s • U s a
                + CirclePairing1416.phase (-k) s • U s b := by
          funext s
          rw [map_add, smul_add]
        rw [hfun]
        exact intervalIntegral.integral_add
          ((CirclePairing1416.integrand_continuous U hc k a).intervalIntegrable _ _)
          ((CirclePairing1416.integrand_continuous U hc k b).intervalIntegrable _ _)
      map_smul' := fun c a => by
        unfold CirclePairing1416.project
        have hfun : (fun s : ℝ => CirclePairing1416.phase (-k) s • U s (c • a))
            = fun s : ℝ => c • (CirclePairing1416.phase (-k) s • U s a) := by
          funext s
          rw [map_smul, smul_comm]
        rw [hfun, intervalIntegral.integral_smul]
        rfl }
    (2 * Real.pi) (fun a => Input2CircleParseval542.norm_project_le U hiso k a)

lemma projCLM_apply (U : ℝ → H →L[ℂ] H) (hc : ∀ x : H, Continuous (fun s : ℝ => U s x))
    (hiso : ∀ (s : ℝ) (x : H), ‖U s x‖ = ‖x‖) (k : ℤ) (y : H) :
    projCLM U hc hiso k y = CirclePairing1416.project U k y := rfl

/-- The `j`-th projection passes through the convergent series of normalized projections. -/
lemma project_tsum (U : ℝ → H →L[ℂ] H) (hc : ∀ x : H, Continuous (fun s : ℝ => U s x))
    (hper : ∀ s : ℝ, U (s + 2 * Real.pi) = U s)
    (hadd : ∀ (s t : ℝ) (x : H), U (s + t) x = U s (U t x))
    (hiso : ∀ (s : ℝ) (x : H), ‖U s x‖ = ‖x‖) (x : H)
    (hsum : Summable (fun k : ℤ => nproj U k x)) (j : ℤ) :
    CirclePairing1416.project U j (∑' k, nproj U k x)
      = ((2 * Real.pi : ℝ) : ℂ) • nproj U j x := by
  rw [← projCLM_apply U hc hiso, ContinuousLinearMap.map_tsum _ hsum, tsum_eq_single j]
  · rw [projCLM_apply, Input2CircleParseval542.project_of_type U j j _
      (nproj_type U hc hper hadd j x), if_pos rfl]
  · intro k hkj
    rw [projCLM_apply, Input2CircleParseval542.project_of_type U j k _
      (nproj_type U hc hper hadd k x), if_neg (Ne.symm hkj)]

end Helpers

theorem circle_parseval {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (U : ℝ → H →L[ℂ] H) (hc : ∀ x : H, Continuous (fun s : ℝ => U s x))
    (hper : ∀ s : ℝ, U (s + 2 * Real.pi) = U s)
    (hadd : ∀ (s t : ℝ) (x : H), U (s + t) x = U s (U t x))
    (hzero : U 0 = ContinuousLinearMap.id ℂ H)
    (hiso : ∀ (s : ℝ) (x : H), ‖U s x‖ = ‖x‖) (x : H) :
    HasSum (fun k : ℤ =>
      ‖(((2 * Real.pi)⁻¹ : ℝ) : ℂ) • CirclePairing1416.project U k x‖ ^ 2) (‖x‖ ^ 2) := by
  -- (ii) summability of the squared norms (Bessel) and of the orthogonal series
  have hsq : Summable (fun k : ℤ => ‖nproj U k x‖ ^ 2) :=
    summable_of_sum_le (fun k => sq_nonneg _) (bessel U hc hper hadd hzero hiso x)
  have hsum : Summable (fun k : ℤ => nproj U k x) :=
    ((typeSpace_orthogonal U hiso).summable_iff_norm_sq_summable
      (fun k => (⟨nproj U k x, nproj_type U hc hper hadd k x⟩ : typeSpace U k))).mpr hsq
  -- (iii) every coefficient of `x - ∑ x_k` vanishes
  have hcoef : ∀ k : ℤ, CirclePairing1416.project U k (x - ∑' j, nproj U j x) = 0 := by
    intro k
    rw [← projCLM_apply U hc hiso, map_sub, projCLM_apply, projCLM_apply,
      project_tsum U hc hper hadd hiso x hsum k]
    unfold nproj
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (ne_of_gt Real.two_pi_pos),
      Complex.ofReal_one, one_smul, sub_self]
  -- (iv) completeness of the circle-type decomposition (1415 orbit_complete)
  have hx0 : x - ∑' j, nproj U j x = 0 := by
    apply CircleComplete.orbit_complete U hc (fun s => hper s) hzero
    intro k
    have hfun : (fun s : ℝ => Complex.exp (-(k : ℂ) * Complex.I * (s : ℂ))
        • U s (x - ∑' j, nproj U j x))
        = fun s : ℝ => CirclePairing1416.phase (-k) s • U s (x - ∑' j, nproj U j x) := by
      funext s
      unfold CirclePairing1416.phase
      rw [show -(k : ℂ) * Complex.I * (s : ℂ) = (((-k : ℤ)) : ℂ) * (s : ℂ) * Complex.I by
        push_cast; ring]
    rw [hfun]
    exact hcoef k
  have hHS : HasSum (fun k : ℤ => nproj U k x) x := by
    have h := hsum.hasSum
    rwa [← sub_eq_zero.mp hx0] at h
  -- (v) the norm of the orthogonal sum is the sum of the squares
  exact Filter.Tendsto.congr (fun S => norm_sum_nproj U hc hper hadd hiso x S)
    ((Filter.Tendsto.norm hHS).pow 2)

end Input2CircleParsevalSum542
