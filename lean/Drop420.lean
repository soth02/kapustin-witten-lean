import Ptd402

/-!
# Job energy-stepc3-f012-drop-lean-420 (ENERGY-STEPC3-F012-DROP-Lean): the F012 binder drop

* Quoted unchanged (imported): `F012` (Rows361.lean:35-39), `KnotSmall083` (Rows361.lean:52-54),
  `P_knot_of_rows` (Rows361.lean:82-84), `FBound` / `F012_iff_FBound` (Ptd402.lean:26-34).
* `F405 d M` is ONE named Prop transcribing Theorem F405 (405 STATEMENT.md:8-12; review 405 accepted_scope),
  written-accepted, never a Lean certificate.  `M` is a free real standing for the constant of `S2 d`
  (MinimumTarget.lean:24-26); the corollaries use only `∃ M, 0 ≤ M ∧ F405 d M`.  The line `zeta = 0` is
  excluded verbatim, as in `F012` (R-405-ZETA).
* `F012_of_F405` (card (c)): `0 < d.a → 0 ≤ M → F405 d M → F012 d` with
  `δ(ε) = d.a * min (1/2) (ε / (6 M'))`, `M' = M + (1/2) log 2`.
* `KnotSmall083'` / `P_knot_of_rows'` (card (d)): the 361 rows with `∃ M ≥ 0, F405 d M` in place of the
  `F012 d` binder, derived from the 361 originals.  `0 < d.a` is read off `ValidData d` (its first conjunct).
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3F012Drop420

open KWEnergyStepC3S10Lean298 KWEnergyStepC3S10N349 KWEnergyStepC3AK083N361 KWEnergyStepC3PtDiff402

/-- `M' = M + (1/2) log 2`. -/
def Mp (M : ℝ) : ℝ := M + 1 / 2 * Real.log 2

/-- **Named Prop F405** (405 STATEMENT.md:8-12, written): for `j = 0, 1` and every `q` with `0 < y`,
`zeta ≠ 0`, `R_p(q) ≤ a/2`: `|u - log‖P/zeta‖ - log(y R_p)| ≤ 6 M' R_p / a`, `P = z^2 - a^2`. -/
def F405 (d : KWTargetApproximation.Data) (M : ℝ) : Prop :=
  ∀ j : Fin 2, ∀ q : KWCoordinateLaplacian.Point, 0 < q.2.2 →
    zeta (KWTargetApproximation.center d j) q ≠ 0 → Rp (KWTargetApproximation.center d j) q ≤ d.a / 2 →
      |d.scalar q - Real.log ‖(zc q ^ 2 - (d.a : ℂ) ^ 2) / zeta (KWTargetApproximation.center d j) q‖
        - Real.log (q.2.2 * Rp (KWTargetApproximation.center d j) q)|
        ≤ 6 * Mp M * Rp (KWTargetApproximation.center d j) q / d.a

/-- The 405 rate `δ(ε) = a * min(1/2, ε/(6M'))`. -/
def delta405 (d : KWTargetApproximation.Data) (M ε : ℝ) : ℝ := d.a * min (1 / 2) (ε / (6 * Mp M))

theorem Mp_pos {M : ℝ} (hM : 0 ≤ M) : 0 < Mp M := by
  unfold Mp
  have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  linarith

theorem delta405_pos {d : KWTargetApproximation.Data} {M ε : ℝ} (ha : 0 < d.a) (hM : 0 ≤ M) (hε : 0 < ε) :
    0 < delta405 d M ε := by
  have := Mp_pos hM
  unfold delta405
  exact mul_pos ha (lt_min (by norm_num) (div_pos hε (by positivity)))

/-- Scalar core: `R < a * min(1/2, ε/(6M'))` gives `R ≤ a/2` and `6 M' R / a ≤ ε`. -/
theorem rate_core {a Mq ε R : ℝ} (ha : 0 < a) (hMq : 0 < Mq) (hR : R < a * min (1 / 2) (ε / (6 * Mq))) :
    R ≤ a / 2 ∧ 6 * Mq * R / a ≤ ε := by
  have h1 : a * min (1 / 2) (ε / (6 * Mq)) ≤ a * (1 / 2) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
  have h2 : a * min (1 / 2) (ε / (6 * Mq)) ≤ a * (ε / (6 * Mq)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ ha]
  have h6 : 0 < 6 * Mq := by positivity
  have h3 : 6 * Mq * R ≤ 6 * Mq * (a * (ε / (6 * Mq))) :=
    mul_le_mul_of_nonneg_left (by linarith) h6.le
  have h4 : 6 * Mq * (a * (ε / (6 * Mq))) = ε * a := by
    field_simp
    ring
  linarith

/-- F405 at radius `δ(η)` is the inner clause `FBound` of `F012` (Ptd402.lean:26-30). -/
theorem FBound_of_F405 {d : KWTargetApproximation.Data} {M : ℝ} (ha : 0 < d.a) (hM : 0 ≤ M)
    (hF : F405 d M) (j : Fin 2) (η : ℝ) : FBound d j (delta405 d M η) η := by
  intro q hy hz hR
  obtain ⟨hRa, hb⟩ := rate_core ha (Mp_pos hM) hR
  exact (hF j q hy hz hRa).trans hb

/-- **Card (c)**: `0 < d.a → 0 ≤ M → F405 d M → F012 d`, with `δ(ε) = d.a * min (1/2) (ε / (6 M'))`. -/
theorem F012_of_F405 (d : KWTargetApproximation.Data) (M : ℝ) (ha : 0 < d.a) (hM : 0 ≤ M)
    (hF : F405 d M) : F012 d :=
  (F012_iff_FBound d).2 fun j η hη => ⟨delta405 d M η, delta405_pos ha hM hη, FBound_of_F405 ha hM hF j η⟩

/-- The explicit rate, uniform in `j`: the `F012` clause holds at `δ = delta405 d M ε` itself. -/
theorem F012_rate_of_F405 (d : KWTargetApproximation.Data) (M : ℝ) (ha : 0 < d.a) (hM : 0 ≤ M)
    (hF : F405 d M) : ∀ ε : ℝ, 0 < ε → 0 < delta405 d M ε ∧ ∀ j : Fin 2, FBound d j (delta405 d M ε) ε :=
  fun _ hε => ⟨delta405_pos ha hM hε, fun j => FBound_of_F405 ha hM hF j _⟩

/-- **Card (d)**: the 083 row with `∃ M ≥ 0, F405 d M` in place of the `F012 d` binder. -/
def KnotSmall083' (d : KWTargetApproximation.Data) : Prop :=
  KWTargetApproximation.ValidData d → KWMinimumTarget.ScalarData d → (∃ M : ℝ, 0 ≤ M ∧ F405 d M) →
    ∀ K0 : ℝ, 0 < K0 → ∀ j : Fin 2, ∃ dp : ℝ, 0 < dp ∧ dp < d.a / 2 ∧ SeamSmall d j dp K0

/-- `F012 d` from `ValidData d` and `∃ M ≥ 0, F405 d M` (`0 < d.a` is ValidData's first conjunct). -/
theorem F012_of_valid_F405 (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hM : ∃ M : ℝ, 0 ≤ M ∧ F405 d M) : F012 d := by
  obtain ⟨M, hM0, hF⟩ := hM
  exact F012_of_F405 d M hd.1 hM0 hF

/-- **Card (d)**: `KnotSmall083'` from the 361 original. -/
theorem knotSmall083'_of_knotSmall083 (d : KWTargetApproximation.Data) (hK : KnotSmall083 d) :
    KnotSmall083' d :=
  fun hd hs hM => hK hd hs (F012_of_valid_F405 d hd hM)

/-- The 361 row back from the primed row (the F012 binder is unused once F405 is supplied). -/
theorem knotSmall083_of_knotSmall083' (d : KWTargetApproximation.Data) (hM : ∃ M : ℝ, 0 ≤ M ∧ F405 d M)
    (hK : KnotSmall083' d) : KnotSmall083 d :=
  fun hd hs _ => hK hd hs hM

/-- **Card (d), consumer**: `ValidData d → ScalarData d → (∃ M ≥ 0, F405 d M) → KnotSmall083' d → P_knot d`,
derived from `P_knot_of_rows` (Rows361.lean:82-84). -/
theorem P_knot_of_rows' (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) (hM : ∃ M : ℝ, 0 ≤ M ∧ F405 d M) (hK : KnotSmall083' d) : P_knot d :=
  P_knot_of_rows d hd hs (F012_of_valid_F405 d hd hM) (knotSmall083_of_knotSmall083' d hM hK)

end KWEnergyStepC3F012Drop420
