import HGradGT313
import AdmissibleDataFixture

/-! Job kernel-root-hgrad-gin-lean-337 (card KERNEL-ROOT-HGRAD-GIN-Lean).
`GInCl d` is the G-in half of `KWHGradGT313.SRC313` (HGradGT313.lean:51-58, first three conjuncts:
regularity, gradient splitting, ball bounds on `|h|` and `y^2 |Δh|`; 299 PROOF.md Steps 1-7).
`GIn d` guards it by `ValidData d`, `ScalarData d` and `ScalarEnd d` (Adapter247.lean:44-49).
`AMP d` is the other half (the `dS`, `dT` rows, 299 Step 10), a named binder owned by the sibling leaf.
`CALC337 d` is the one further named calculus Prop (299 Steps 1-3, 7 and the regularity / splitting
reading of Steps 1-2), conditional on the pointwise end bound that Step 4 extracts from `ScalarEnd`.
Proved here: 299 Steps 4-6 (ScalarEnd gives `|h| ≤ A R₀ / rad`, `A ≥ 0`, the ball of radius `y/2`
stays in `{y > 0, rad ≥ R₀}` once `rad p ≥ 2 R₀`), `GIn` from `CALC337`, and the seam into the
accepted `hgrad_of_gt_core` (HGradGT313.lean:61). -/

set_option autoImplicit false

noncomputable section

namespace KWHGradGIn337
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRootL1eAdapter247
open KWRootL1fGap254 KWRootTailDecaySat266 KWRootTailDecayHGrad289 KWHGradGT313

/-- Shorthand for the spatial radius of a point. -/
def radp (p : Point) : ℝ := KWScalarEnd124.rad (p 1) (p 2) (p 3)

/-- The G-in clauses of `SRC313` (HGradGT313.lean:52-57, first three conjuncts, verbatim). -/
def GInCl (d : Data) : Prop :=
  ∃ R₀ C0 C2 : ℝ, 4 * d.a ≤ R₀ ∧ ∀ p : Point, 0 < p 3 →
    R₀ ≤ KWScalarEnd124.rad (p 1) (p 2) (p 3) →
      ContDiffOn ℝ 2 (hdiff d) {q | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2} ∧
      (∀ j, dG d p j = KWStaticKWReconstruction.gradient (hdiff d) j p) ∧
      (∀ q, sdist2 p q ≤ (p 3 / 2) ^ 2 →
        |hdiff d q| ≤ C0 * R₀ / KWScalarEnd124.rad (p 1) (p 2) (p 3) ∧
        p 3 ^ 2 * |lap (hdiff d) q| ≤ C2 * rate d R₀ p)

/-- Card (a): `GIn d`, every binder guarded (ValidData, ScalarData, ScalarEnd; `0 < d.a` is
`ValidData`'s first conjunct, TwoStrandApproximation.lean:28). -/
def GIn (d : Data) : Prop := ValidData d → ScalarData d → ScalarEnd d → GInCl d

/-- The AMP half of `SRC313` (HGradGT313.lean:58): the sibling leaf KERNEL-ROOT-HGRAD-AMP-Lean. -/
def AMP (d : Data) : Prop :=
  ∃ R₀ CS : ℝ, 4 * d.a ≤ R₀ ∧ ∀ p : Point, 0 < p 3 →
    R₀ ≤ KWScalarEnd124.rad (p 1) (p 2) (p 3) →
      p 3 * |dS d p| ≤ CS * rate d R₀ p ∧ p 3 * |dT d p| ≤ CS * rate d R₀ p

/-- The one further named calculus Prop: under `ScalarData d` and the pointwise end bound
`|h| ≤ A R₀ / rad` on `{y > 0, rad ≥ R₀}` (the output of 299 Step 4), the regularity, gradient
splitting and weighted Laplacian ball bound hold for `rad p ≥ 2 R₀` (299 Steps 1-3, 7). -/
def CALC337 (d : Data) : Prop :=
  ScalarData d → ∀ R₀ A : ℝ, 4 * d.a ≤ R₀ → 0 ≤ A →
    (∀ q : Point, 0 < q 3 → R₀ ≤ radp q → |hdiff d q| ≤ A * R₀ / radp q) →
    ∃ C2 : ℝ, ∀ p : Point, 0 < p 3 → 2 * R₀ ≤ radp p →
      ContDiffOn ℝ 2 (hdiff d) {q | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2} ∧
      (∀ j, dG d p j = KWStaticKWReconstruction.gradient (hdiff d) j p) ∧
      ∀ q, sdist2 p q ≤ (p 3 / 2) ^ 2 → p 3 ^ 2 * |lap (hdiff d) q| ≤ C2 * rate d (2 * R₀) p

/-! 299 Step 4: `ScalarEnd` gives the pointwise bound. -/

theorem U_eq_U3 (d : Data) (q : Point) : U d q = U3 d (q 1) (q 2) (q 3) := rfl

theorem hdiff_eq (d : Data) (q : Point) :
    hdiff d q = U3 d (q 1) (q 2) (q 3) - KWScalarEnd124.u2 (q 1) (q 2) (q 3) := rfl

/-- Step 4 (with the load-bearing `BddAbove` clause). -/
theorem pointwise_of_scalarEnd (d : Data) (R₀ A : ℝ)
    (hB : ∀ R : ℝ, R₀ ≤ R → BddAbove (Set.range fun p : KWScalarEnd124.endRegion R =>
      |U3 d p.1.1 p.1.2.1 p.1.2.2 - KWScalarEnd124.u2 p.1.1 p.1.2.1 p.1.2.2|))
    (hE : ∀ R : ℝ, R₀ ≤ R → KWScalarEnd124.eta0 (U3 d) R ≤ A * R₀ / R)
    (q : Point) (hy : 0 < q 3) (hr : R₀ ≤ radp q) :
    |hdiff d q| ≤ A * R₀ / radp q := by
  have hmem : ((q 1, q 2, q 3) : ℝ × ℝ × ℝ) ∈ KWScalarEnd124.endRegion (radp q) :=
    ⟨le_refl _, hy⟩
  have h1 := le_ciSup (hB (radp q) hr) ⟨_, hmem⟩
  rw [hdiff_eq]
  exact le_trans h1 (hE (radp q) hr)

/-! 299 Step 5: ball geometry. -/

theorem radp_sq (p : Point) : radp p ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
  unfold radp KWScalarEnd124.rad; rw [Real.sq_sqrt (by positivity)]

theorem radp_nonneg (p : Point) : 0 ≤ radp p := Real.sqrt_nonneg _

theorem y_le_radp (p : Point) (hy : 0 < p 3) : p 3 ≤ radp p := by
  have h := radp_sq p
  nlinarith [radp_nonneg p, sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3 - radp p)]

/-- On the closed ball of radius `y/2` about `p`: `y(q) ≥ y/2` and `rad q ≥ rad p / 2`. -/
theorem ball_geom (p q : Point) (hy : 0 < p 3) (hq : sdist2 p q ≤ (p 3 / 2) ^ 2) :
    p 3 / 2 ≤ q 3 ∧ radp p / 2 ≤ radp q := by
  unfold sdist2 at hq
  have h3 : (q 3 - p 3) ^ 2 ≤ (p 3 / 2) ^ 2 := by
    nlinarith [sq_nonneg (q 1 - p 1), sq_nonneg (q 2 - p 2)]
  have h3' : |q 3 - p 3| ≤ p 3 / 2 := by
    have := sq_le_sq.1 h3; rwa [abs_of_pos (by positivity : (0:ℝ) < p 3 / 2)] at this
  refine ⟨by linarith [neg_abs_le (q 3 - p 3)], ?_⟩
  have hP := radp_sq p
  have hQ := radp_sq q
  have hyr := y_le_radp p hy
  -- 4|q|² - |p|² = |p|² - 4|q-p|² + 2|2q - p|² ≥ 0 since |q-p|² ≤ y²/4 ≤ |p|²/4.
  have key : (radp p / 2) ^ 2 ≤ radp q ^ 2 := by
    nlinarith [sq_nonneg (2 * q 1 - p 1), sq_nonneg (2 * q 2 - p 2), sq_nonneg (2 * q 3 - p 3),
      mul_le_mul hyr hyr hy.le (radp_nonneg p)]
  nlinarith [radp_nonneg p, radp_nonneg q]

/-! 299 Step 6 and assembly: `GIn` from `CALC337`. -/

/-- Card (b), modulo the one named calculus Prop `CALC337 d`. -/
theorem gin_of_calc (d : Data) (hC : CALC337 d) : GIn d := by
  intro hV hSD hSE
  obtain ⟨R₀, A, h4, hB, hE, _⟩ := hSE
  have hR0 : 0 < R₀ := by linarith [hV.1]
  have hpt := pointwise_of_scalarEnd d R₀ A hB hE
  -- A ≥ 0 (Step 4, at q₀ = (0,0,0,R₀)).
  have hA : 0 ≤ A := by
    have hq0 : radp (![0, 0, 0, R₀] : Point) = R₀ := by
      show Real.sqrt ((0:ℝ) ^ 2 + 0 ^ 2 + R₀ ^ 2) = R₀
      rw [show (0:ℝ) ^ 2 + 0 ^ 2 + R₀ ^ 2 = R₀ ^ 2 by ring, Real.sqrt_sq hR0.le]
    have h := hpt ![0, 0, 0, R₀] (by simpa using hR0) (by rw [hq0])
    rw [hq0, mul_div_assoc, div_self hR0.ne', mul_one] at h
    exact le_trans (abs_nonneg _) h
  obtain ⟨C2, hC2⟩ := hC hSD R₀ A h4 hA hpt
  refine ⟨2 * R₀, A, C2, by linarith, fun p hy hr => ?_⟩
  obtain ⟨hreg, hsplit, hlap⟩ := hC2 p hy hr
  refine ⟨hreg, hsplit, fun q hq => ⟨?_, hlap q hq⟩⟩
  obtain ⟨hqy, hqr⟩ := ball_geom p q hy hq
  have hr' : 2 * R₀ ≤ radp p := hr
  have hrp : 0 < radp p := by linarith
  have hqR : R₀ ≤ radp q := by linarith
  have hqpos : 0 < radp q := by linarith
  have h1 := hpt q (by linarith) hqR
  change |hdiff d q| ≤ A * (2 * R₀) / radp p
  calc |hdiff d q| ≤ A * R₀ / radp q := h1
    _ ≤ A * R₀ / (radp p / 2) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hqr
    _ = A * (2 * R₀) / radp p := by field_simp; ring

/-! Card (c): the seam into the accepted `hgrad_of_gt_core`. -/

theorem rate_mono (d : Data) (R R' : ℝ) (p : Point) (hR : R ≤ R') (hr : 0 < radp p) :
    rate d R p ≤ rate d R' p := by
  unfold rate
  have : R / radp p ≤ R' / radp p := div_le_div_of_nonneg_right hR hr.le
  change R / radp p + d.a ^ 2 / radp p ^ 2 ≤ R' / radp p + d.a ^ 2 / radp p ^ 2
  linarith

theorem rate_nonneg (d : Data) (R : ℝ) (p : Point) (hR : 0 ≤ R) : 0 ≤ rate d R p := by
  unfold rate; exact add_nonneg (div_nonneg hR (Real.sqrt_nonneg _)) (by positivity)

/-- `GInCl d` and `AMP d` give `SRC313 d` (common radius `max R₁ R₂`). -/
theorem src313_of_gin_amp (d : Data) (ha : 0 < d.a) (hG : GInCl d) (hM : AMP d) : SRC313 d := by
  obtain ⟨R₁, C0, C2, h1, hg⟩ := hG
  obtain ⟨R₂, CS, h2, hm⟩ := hM
  refine ⟨max R₁ R₂, |C0|, |C2|, |CS|, le_trans h1 (le_max_left _ _), fun p hy hr => ?_⟩
  have hr1 : R₁ ≤ radp p := le_trans (le_max_left _ _) hr
  have hr2 : R₂ ≤ radp p := le_trans (le_max_right _ _) hr
  have hR1 : 0 ≤ R₁ := by linarith
  have hR2 : 0 ≤ R₂ := by linarith
  have hrp : 0 < radp p := by linarith
  have hmono1 := rate_mono d R₁ (max R₁ R₂) p (le_max_left _ _) hrp
  have hmono2 := rate_mono d R₂ (max R₁ R₂) p (le_max_right _ _) hrp
  have hn1 := rate_nonneg d R₁ p hR1
  have hn2 := rate_nonneg d R₂ p hR2
  obtain ⟨hreg, hsplit, hball⟩ := hg p hy hr1
  obtain ⟨hS, hT⟩ := hm p hy hr2
  have habs : ∀ (C x y : ℝ), 0 ≤ x → x ≤ y → C * x ≤ |C| * y := fun C x y hx hxy =>
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self C) hx)
      (mul_le_mul_of_nonneg_left hxy (abs_nonneg C))
  refine ⟨hreg, hsplit, fun q hq => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h := (hball q hq).1
    have e1 : C0 * R₁ / radp p = C0 * (R₁ / radp p) := by ring
    have e2 : |C0| * max R₁ R₂ / radp p = |C0| * (max R₁ R₂ / radp p) := by ring
    change |hdiff d q| ≤ |C0| * max R₁ R₂ / radp p
    change |hdiff d q| ≤ C0 * R₁ / radp p at h
    rw [e2]; rw [e1] at h
    exact le_trans h (habs C0 _ _ (by positivity) (div_le_div_of_nonneg_right (le_max_left _ _) hrp.le))
  · exact le_trans (hball q hq).2 (habs C2 _ _ hn1 hmono1)
  · exact le_trans hS (habs CS _ _ hn2 hmono2)
  · exact le_trans hT (habs CS _ _ hn2 hmono2)

/-- Card (c): `hgrad_of_gt_core` applied to `GIn` and the `AMP` binder yields `HGRAD d`. -/
theorem hgrad_of_gin (d : Data) (hV : ValidData d) (hSD : ScalarData d) (hSE : ScalarEnd d)
    (hGT : GT231) (hGIn : GIn d) (hAMP : AMP d) : HGRAD d :=
  hgrad_of_gt_core d hV.1 hGT (src313_of_gin_amp d hV.1 (hGIn hV hSD hSE) hAMP)

/-- Card (b)+(c): `HGRAD d` from the guards, `GT231`, `CALC337 d` and `AMP d`. -/
theorem hgrad_of_calc (d : Data) (hV : ValidData d) (hSD : ScalarData d) (hSE : ScalarEnd d)
    (hGT : GT231) (hC : CALC337 d) (hAMP : AMP d) : HGRAD d :=
  hgrad_of_gin d hV hSD hSE hGT (gin_of_calc d hC) hAMP

/-- Consumer: `tailDecay_of_hgrad_core` (HGrad289.lean:183). -/
theorem tailDecay_of_calc (d : Data) (hV : ValidData d) (hSD : ScalarData d) (hSE : ScalarEnd d)
    (hGT : GT231) (hC : CALC337 d) (hAMP : AMP d) : TailDecay d :=
  tailDecay_of_hgrad_core d (hgrad_of_calc d hV hSD hSE hGT hC hAMP)

/-! First test: the pinned ValidData witness satisfies the guards (AdmissibleDataFixture.lean:77). -/

theorem fixture_guard : ValidData KWTargetAdmissibleDataFixture.data ∧ 0 < KWTargetAdmissibleDataFixture.data.a :=
  ⟨KWTargetAdmissibleDataFixture.valid_data, KWTargetAdmissibleDataFixture.valid_data.1⟩

end KWHGradGIn337
