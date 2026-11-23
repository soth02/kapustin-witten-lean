import Limit513
set_option autoImplicit false
noncomputable section
namespace KWLimit513
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 Filter
open scoped Topology ContDiff

theorem jet_eval_tendsto {v : ℕ → Point → ℝ} {phi : ℕ → ℕ} {u : Point → ℝ}
    (h : C2Limit v phi u) {p : Point} (hp : p ∈ scalarHalfSpace)
    (j : ℕ) (hj : j ≤ 2) (m : Fin j → Point) :
    Tendsto (fun k => iteratedFDeriv ℝ j (v (phi k)) p m) atTop
      (𝓝 (iteratedFDeriv ℝ j u p m)) := by
  exact (continuous_eval_const m).continuousAt.tendsto.comp
    ((h.2.2 j hj).tendsto_at hp)

theorem value_tendsto {v : ℕ → Point → ℝ} {phi : ℕ → ℕ} {u : Point → ℝ}
    (h : C2Limit v phi u) {p : Point} (hp : p ∈ scalarHalfSpace) :
    Tendsto (fun k => v (phi k) p) atTop (𝓝 (u p)) := by
  simpa only [iteratedFDeriv_zero_apply] using jet_eval_tendsto h hp 0 (by omega) (fun _ => 0)

theorem lap_tendsto {v : ℕ → Point → ℝ} {phi : ℕ → ℕ} {u : Point → ℝ}
    (h : C2Limit v phi u) {p : Point} (hp : p ∈ scalarHalfSpace) :
    Tendsto (fun k => classicalLap (v (phi k)) p) atTop (𝓝 (classicalLap u p)) := by
  have he (e : Point) := jet_eval_tendsto h hp 2 (by omega) (fun _ => e)
  simpa only [iteratedFDeriv_two_apply, classicalLap] using
    ((he (1,0,0)).add (he (0,1,0))).add (he (0,0,1))

theorem residual_tendsto {v : ℕ → Point → ℝ} {phi : ℕ → ℕ} {u : Point → ℝ}
    (h : C2Limit v phi u) {p : Point} (hp : p ∈ scalarHalfSpace) :
    Tendsto (fun k => residual (v (phi k)) p) atTop (𝓝 (residual u p)) := by
  exact (lap_tendsto h hp).add
    (tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (value_tendsto h hp))))

theorem residual_limit {v : ℕ → Point → ℝ} {phi : ℕ → ℕ} {u : Point → ℝ}
    (h : C2Limit v phi u)
    (he : ∀ p ∈ scalarHalfSpace, ∀ᶠ (n : ℕ) in atTop, residual (v n) p = 0) :
    ∀ p ∈ scalarHalfSpace, residual u p = 0 := by
  intro p hp
  apply tendsto_nhds_unique (residual_tendsto h hp)
  exact tendsto_const_nhds.congr' ((h.1.tendsto_atTop.eventually (he p hp)).mono (fun _ ht => ht.symm))

theorem order_limit {v : ℕ → Point → ℝ} {phi : ℕ → ℕ} {u lo hi : Point → ℝ}
    (h : C2Limit v phi u)
    (he : ∀ p ∈ scalarHalfSpace, ∀ᶠ (n : ℕ) in atTop,
      lo p - 1 / (n : ℝ) ≤ v n p ∧ v n p ≤ hi p + 1 / (n : ℝ)) :
    ∀ p ∈ scalarHalfSpace, lo p ≤ u p ∧ u p ≤ hi p := by
  intro p hp
  have hinv : Tendsto (fun k => 1 / (phi k : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp h.1.tendsto_atTop)
  have hb := h.1.tendsto_atTop.eventually (he p hp)
  constructor
  · have hl := le_of_tendsto_of_tendsto (tendsto_const_nhds.sub hinv)
      (value_tendsto h hp) (hb.mono (fun _ ht => ht.1))
    simpa only [sub_zero] using hl
  · have hu := le_of_tendsto_of_tendsto (value_tendsto h hp)
      (tendsto_const_nhds.add hinv) (hb.mono (fun _ ht => ht.2))
    simpa only [add_zero] using hu

theorem solution_of_extraction (hex : C2Extraction) (v : ℕ → Point → ℝ)
    (hb : LocalC2Bounds v) (lo hi : Point → ℝ)
    (he : ∀ p ∈ scalarHalfSpace, ∀ᶠ (n : ℕ) in atTop, residual (v n) p = 0)
    (ho : ∀ p ∈ scalarHalfSpace, ∀ᶠ (n : ℕ) in atTop,
      lo p - 1 / (n : ℝ) ≤ v n p ∧ v n p ≤ hi p + 1 / (n : ℝ)) :
    ∃ u : Point → ℝ, ContDiffOn ℝ 2 u scalarHalfSpace ∧
      (∀ p ∈ scalarHalfSpace, residual u p = 0) ∧
      (∀ p ∈ scalarHalfSpace, lo p ≤ u p ∧ u p ≤ hi p) := by
  obtain ⟨phi, u, h⟩ := hex v hb
  exact ⟨u, h.2.1, residual_limit h he, order_limit h ho⟩
end KWLimit513
