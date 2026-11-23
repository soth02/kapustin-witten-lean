import Ident401
/-! Job 401, route (A) bound stage: the chart limits of `chart_limit_full` satisfy the `C0Bound` clause
(sup and scaled Hoelder halves) with a uniform constant. The limit representative in `MState k` and the
seam matching of `lift` on `Slab` are NOT addressed; `HmuQBanach` is NOT discharged. -/
noncomputable section
open scoped Classical Topology
open Filter Set
set_option linter.unusedSectionVars false

namespace KWHmu401
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWFmu370 KWFmu387 KWHmu396

theorem pair_le_c0Norm {k : ℕ} {C : ℝ} {F : Point → St} (hC : 0 ≤ C) (h : C0Bound k (1/3) C F) {p q : Point}
    (hpq : (p, q) ∈ PairS k) :
    ‖F p - F q‖ ≤ c0Norm k (1/3) F * (dist p q / rS (p 3)) ^ (1/3 : ℝ) := by
  have hr : 0 < rS (p 3) := rS_pos hpq.1.2.1 hpq.1.2.2
  rcases eq_or_ne p q with rfl | hne
  · simp only [sub_self, norm_zero]
    exact mul_nonneg (c0Norm_nonneg k (1/3) F) (Real.rpow_nonneg (div_nonneg dist_nonneg hr.le) _)
  have hpos : 0 < (dist p q / rS (p 3)) ^ (1/3 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos (dist_pos.2 hne) hr) _
  have h1 := le_ciSup (holQ_bdd hC h) (⟨(p, q), hpq⟩ : PairS k)
  have h2 : ‖F p - F q‖ / (dist p q / rS (p 3)) ^ (1/3 : ℝ) ≤ c0Norm k (1/3) F :=
    le_trans h1 (le_add_of_nonneg_left (supQ_nonneg k F))
  rwa [div_le_iff₀ hpos] at h2

theorem PhiF_pair_le {k : ℕ} {mu : ℝ} (x : HmuQ k mu) {p q : Point} (hpq : (p, q) ∈ PairS k) :
    ‖PhiF k mu x p - PhiF k mu x q‖ ≤ ‖x‖ * (dist p q / rS (p 3)) ^ (1/3 : ℝ) := by
  obtain ⟨v, rfl⟩ := mkH_surj x
  obtain ⟨C, hC, h0, -⟩ := hmu_bounds k mu (v : MState k) v.2
  have hr : 0 < rS (p 3) := rS_pos hpq.1.2.1 hpq.1.2.2
  rw [PhiF_mk, norm_mkH]
  exact (pair_le_c0Norm hC h0 hpq).trans (mul_le_mul_of_nonneg_right (c0Norm_le_hmuNorm_F k mu _)
    (Real.rpow_nonneg (div_nonneg dist_nonneg hr.le) _))

theorem PhiD_pair_le {k : ℕ} {mu : ℝ} (i : Fin 4) (x : HmuQ k mu) {p q : Point} (hpq : (p, q) ∈ PairS k) :
    ‖PhiD k mu i x p - PhiD k mu i x q‖ ≤ ‖x‖ * (dist p q / rS (p 3)) ^ (1/3 : ℝ) := by
  obtain ⟨v, rfl⟩ := mkH_surj x
  obtain ⟨C, hC, -, hi⟩ := hmu_bounds k mu (v : MState k) v.2
  have hr : 0 < rS (p 3) := rS_pos hpq.1.2.1 hpq.1.2.2
  rw [PhiD_mk, norm_mkH]
  exact (pair_le_c0Norm hC (hi i) hpq).trans (mul_le_mul_of_nonneg_right (c0Norm_le_hmuNorm_D k mu _ i)
    (Real.rpow_nonneg (div_nonneg dist_nonneg hr.le) _))

/-- Limits of families bounded (pointwise and in the scaled Hoelder sense) by `‖u n‖` satisfy `C0Bound`. -/
theorem limit_C0Bound {k : ℕ} {mu : ℝ} (Phi : HmuQ k mu → Point → St)
    (hb : ∀ x, ∀ p ∈ Q0box k, ‖Phi x p‖ ≤ ‖x‖)
    (hh : ∀ x p q, (p, q) ∈ PairS k → ‖Phi x p - Phi x q‖ ≤ ‖x‖ * (dist p q / rS (p 3)) ^ (1/3 : ℝ))
    (u : ℕ → HmuQ k mu) (hu : CauchySeq u) (G : Point → St)
    (hG : ∀ p ∈ Q0box k, Tendsto (fun n => Phi (u n) p) atTop (𝓝 (G p))) :
    ∃ C, 0 ≤ C ∧ C0Bound k (1/3) C G := by
  obtain ⟨R, hR, hRd⟩ := cauchySeq_bdd hu
  have hB : ∀ n, ‖u n‖ ≤ ‖u 0‖ + R := fun n => by
    have := hRd n 0; rw [dist_eq_norm] at this
    have := norm_le_insert' (u n) (u 0); linarith [norm_sub_rev (u n) (u 0)]
  refine ⟨‖u 0‖ + R, by positivity, fun p hp => ?_, fun p hp q hq hd => ?_⟩
  · exact le_of_tendsto' ((hG p hp).norm) fun n => (hb _ p hp).trans (hB n)
  · have hpq : (p, q) ∈ PairS k := ⟨hp, hq, hd⟩
    have hr : 0 < rS (p 3) := rS_pos hp.2.1 hp.2.2
    exact le_of_tendsto' (((hG p hp).sub (hG q hq)).norm) fun n => (hh _ p q hpq).trans
      (mul_le_mul_of_nonneg_right (hB n) (Real.rpow_nonneg (div_nonneg dist_nonneg hr.le) _))

/-- (R-A bound stage) the chart limit `F` and its scaled derivatives satisfy `C0Bound` at gamma = 1/3. -/
theorem chart_limit_bounded {k : ℕ} {mu : ℝ} (u : ℕ → HmuQ k mu) (hu : CauchySeq u) :
    ∃ F : Point → St, TendstoUniformlyOn (fun n => PhiF k mu (u n)) F atTop (Q0box k) ∧
      DifferentiableOn ℝ F (Q0box k) ∧
      (∃ C, 0 ≤ C ∧ C0Bound k (1/3) C F) ∧
      ∀ i : Fin 4, ∃ C, 0 ≤ C ∧ C0Bound k (1/3) C (fun p => rS (p 3) • fderiv ℝ F p (Pi.single i 1)) := by
  obtain ⟨F, hF, hd, hD⟩ := chart_limit_full u hu
  refine ⟨F, hF, hd, limit_C0Bound (PhiF k mu) (fun x p hp => PhiF_le x hp)
    (fun x p q h => PhiF_pair_le x h) u hu F (fun p hp => hF.tendsto_at hp), fun i => ?_⟩
  exact limit_C0Bound (PhiD k mu i) (fun x p hp => PhiD_le i x hp) (fun x p q h => PhiD_pair_le i x h) u hu _
    (fun p hp => (hD i).tendsto_at hp)

end KWHmu401
