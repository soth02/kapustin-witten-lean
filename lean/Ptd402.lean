import Small379

/-!
# Job energy-stepc3-ptdiff-lean-402 (ENERGY-STEPC3-PTDIFF-Lean): PT392 named, PT392-allK0 and KnotSmall083 compiled

* `FBound d j δ η` is the inner clause of `F012 d` (Rows361.lean:35-39) at `(j, ε := η)` with a given `δ`
  (392 STATEMENT.md; `F012_iff_FBound` is `Iff.rfl`).
* `PT392 d` is the frozen 392 Theorem PT392 (written, accepted 392 scope (b)), stated as ONE named Prop on the
  pinned `PtDiff` (Pt379.lean:171-174).
* `P7Grad d` is the 083 P9 y-scaled derivative step (P7 at rho = 1, scaled; 392 PROOF T4) on
  `h = u - log(|c| y R_p)`, `|c| = 2a`.  It typechecks but is NOT consumed: its bridge to `PtDiff` needs the
  352 (a') identification of `(dA, dPhi)` with the `h`-form (392 PROOF T1), which has no pinned Lean object.
* `PT392_allK0`: the 392 choice of `eta`, `dp` (kernel-checked arithmetic), from `PT392 d` under the three
  guards of `KnotSmall083 d`.  `knotSmall083_of_PT392` composes it with `knotSmall083_of_ptDiff`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3PtDiff402

open KWEnergyStepC3S10Lean298 KWEnergyStepC3AK083N361 KWEnergyStepC3SeamSmall379

/-- Inner clause of `F012 d` at `(j, ε := η)` with a given radius `δ`. -/
def FBound (d : KWTargetApproximation.Data) (j : Fin 2) (δ η : ℝ) : Prop :=
  ∀ q : KWCoordinateLaplacian.Point, 0 < q.2.2 →
    zeta (KWTargetApproximation.center d j) q ≠ 0 → Rp (KWTargetApproximation.center d j) q < δ →
      |d.scalar q - Real.log ‖(zc q ^ 2 - (d.a : ℂ) ^ 2) / zeta (KWTargetApproximation.center d j) q‖
        - Real.log (q.2.2 * Rp (KWTargetApproximation.center d j) q)| ≤ η

theorem F012_iff_FBound (d : KWTargetApproximation.Data) :
    F012 d ↔ ∀ j : Fin 2, ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ FBound d j δ η :=
  Iff.rfl

theorem FBound_mono {d : KWTargetApproximation.Data} {j : Fin 2} {δ δ' η : ℝ} (h : δ' ≤ δ)
    (hF : FBound d j δ η) : FBound d j δ' η :=
  fun q hy hz hR => hF q hy hz (lt_of_lt_of_le hR h)

/-- **Named Prop PT392** (392 STATEMENT.md, Theorem PT392, written): under `0 < d.a` and `ScalarData d`, for
`0 < dp ≤ a/4`, `0 ≤ η`, `η + 2dp/a ≤ 1/2` and `FBound d j (2dp) η`, `PtDiff d j dp (41η + 187dp/(2a))`. -/
def PT392 (d : KWTargetApproximation.Data) : Prop :=
  0 < d.a → KWMinimumTarget.ScalarData d → ∀ j : Fin 2, ∀ dp η : ℝ, 0 < dp → dp ≤ d.a / 4 → 0 ≤ η →
    η + 2 * dp / d.a ≤ 1 / 2 → FBound d j (2 * dp) η → PtDiff d j dp (41 * η + 187 * dp / (2 * d.a))

/-- `h = u - m_p`, `m_p = log(|c| y R_p)`, `|c| = 2a` (392 PROOF T1, on `Point`). -/
def hKnot (d : KWTargetApproximation.Data) (j : Fin 2) (q : KWCoordinateLaplacian.Point) : ℝ :=
  d.scalar q - Real.log (2 * d.a * q.2.2 * Rp (KWTargetApproximation.center d j) q)

/-- **Named Prop P7Grad** (083 P9 = P7 at rho = 1 scaled by `y_Q/4`; 392 PROOF T4):
`y_Q |∇h(Q)| ≤ 19 (η + 2dp/a) + 10 R(Q)/|c|` on `{y > 0, R < dp}` under `FBound d j (2dp) η`. -/
def P7Grad (d : KWTargetApproximation.Data) : Prop :=
  0 < d.a → KWMinimumTarget.ScalarData d → ∀ j : Fin 2, ∀ dp η : ℝ, 0 < dp → dp ≤ d.a / 4 → 0 ≤ η →
    η + 2 * dp / d.a ≤ 1 / 2 → FBound d j (2 * dp) η →
      ∀ q : KWCoordinateLaplacian.Point, 0 < q.2.2 → Rp (KWTargetApproximation.center d j) q < dp →
        q.2.2 * ‖fderiv ℝ (hKnot d j) q‖ ≤
          19 * (η + 2 * dp / d.a) + 10 * Rp (KWTargetApproximation.center d j) q / (2 * d.a)

/-- The 392 choice `η = min(1/4, 1/(328(C+1)))`. -/
def eta392 (C : ℝ) : ℝ := min (1 / 4) (1 / (328 * (C + 1)))

/-- The 392 choice `dp = min(δ/2, a/8, 2a/(4·187·(C+1)))`. -/
def dp392 (a C δ : ℝ) : ℝ := min (δ / 2) (min (a / 8) (2 * a / (4 * 187 * (C + 1))))

theorem eta392_spec (C : ℝ) (hC : 0 ≤ C) :
    0 < eta392 C ∧ eta392 C ≤ 1 / 4 ∧ C * (41 * eta392 C) < 1 / 8 := by
  have hC1 : 0 < 328 * (C + 1) := by positivity
  have hpos : 0 < eta392 C := lt_min (by norm_num) (by positivity)
  have h2 : eta392 C * (328 * (C + 1)) ≤ 1 := (le_div_iff₀ hC1).mp (min_le_right _ _)
  refine ⟨hpos, min_le_left _ _, ?_⟩
  nlinarith

theorem dp392_spec (a C δ η : ℝ) (ha : 0 < a) (hC : 0 ≤ C) (hδ : 0 < δ) (hη0 : 0 ≤ η) (hη4 : η ≤ 1 / 4)
    (hηC : C * (41 * η) < 1 / 8) :
    0 < dp392 a C δ ∧ dp392 a C δ < a / 2 ∧ dp392 a C δ ≤ a / 4 ∧ η + 2 * dp392 a C δ / a ≤ 1 / 2 ∧
      2 * dp392 a C δ ≤ δ ∧ 0 ≤ 41 * η + 187 * dp392 a C δ / (2 * a) ∧
      C * (41 * η + 187 * dp392 a C δ / (2 * a)) < 1 / 2 := by
  have hC1 : 0 < 4 * 187 * (C + 1) := by positivity
  have hpos : 0 < dp392 a C δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hd1 : dp392 a C δ ≤ δ / 2 := min_le_left _ _
  have hd2 : dp392 a C δ ≤ a / 8 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd3 : dp392 a C δ ≤ 2 * a / (4 * 187 * (C + 1)) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hd3' : dp392 a C δ * (4 * 187 * (C + 1)) ≤ 2 * a := (le_div_iff₀ hC1).mp hd3
  have hq : 2 * dp392 a C δ / a ≤ 1 / 4 := by rw [div_le_iff₀ ha]; linarith
  have hr : C * (187 * dp392 a C δ / (2 * a)) < 1 / 4 := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  refine ⟨hpos, by linarith, by linarith, by linarith, by linarith, by positivity, ?_⟩
  rw [mul_add]; linarith

/-- **Corollary PT392-allK0** (392 STATEMENT.md), from the named `PT392 d` under the guards of `KnotSmall083 d`:
the literal binder `hP` of `knotSmall083_of_ptDiff` (Small379.lean:97-101). -/
theorem PT392_allK0 (d : KWTargetApproximation.Data) (hPT : PT392 d)
    (hV : KWTargetApproximation.ValidData d) (hS : KWMinimumTarget.ScalarData d) (hF : F012 d) :
    ∀ K0 : ℝ, 0 < K0 → ∀ j : Fin 2, ∃ dp om : ℝ, 0 < dp ∧ dp < d.a / 2 ∧ 0 ≤ om ∧
      K0 * Calg0 * om < 1 / 2 ∧ PtDiff d j dp om := by
  intro K0 hK0 j
  have ha : 0 < d.a := hV.1
  have hC : 0 ≤ K0 * Calg0 := mul_nonneg hK0.le Calg0_nonneg
  obtain ⟨hηpos, hη4, hηC⟩ := eta392_spec (K0 * Calg0) hC
  obtain ⟨δ, hδ, hFB⟩ := hF j (eta392 (K0 * Calg0)) hηpos
  obtain ⟨hdp, hdp2, hdp4, hsum, h2δ, hom, hK⟩ :=
    dp392_spec d.a (K0 * Calg0) δ (eta392 (K0 * Calg0)) ha hC hδ hηpos.le hη4 hηC
  exact ⟨_, _, hdp, hdp2, hom, hK, hPT ha hS j _ _ hdp hdp4 hηpos.le hsum (FBound_mono h2δ hFB)⟩

/-- **Composition** (392 STATEMENT.md, Lean twin): `KnotSmall083 d` from `PT392 d` and `KnotOutMeas` at both
centers; the guards `ValidData`, `ScalarData`, `F012` are the Pi binders of `KnotSmall083 d`. -/
theorem knotSmall083_of_PT392 (d : KWTargetApproximation.Data) (hPT : PT392 d)
    (hM : ∀ j : Fin 2, KnotOutMeas (KWTargetApproximation.center d j)) : KnotSmall083 d :=
  fun hV hS hF => knotSmall083_of_ptDiff d hM (PT392_allK0 d hPT hV hS hF) hV hS hF

end KWEnergyStepC3PtDiff402
