import HGradGT313
import Controls289

/-! Job kernel-root-hgrad-amp-lean-338 (card KERNEL-ROOT-HGRAD-AMP-Lean).
`AMP d` is the pair of amplitude rows of `HGrad289.HGRAD` (the `dS`, `dT` clauses, HGrad289.lean:25-33)
in the y-weighted form of 299 PROOF.md Step 10, with the rate `KWHGradGT313.rate`.
`amp_of_scalarEnd` proves `AMP d` from `ScalarEnd d` (Adapter247.lean:44-49) and `0 < d.a`, with no GT input:
`|U d - u2| ≤ A R0 / r` is read off the `eta0` sup (ScalarEnd124.lean:35) through the `BddAbove` clause,
and Step 10 is the closed form `e^{-U} Pr - e^{-u2} Pr2 = e^{-u2}((e^{-h}-1) Pr2 - e^{-h} a^2)`
(`Pr d = Pr2 - a^2`, `Pi d = Pi2` for every datum, from `roots d`).
`GIn d` names the remaining (non-amplitude) clauses of `SRC313` (299 Steps 1-7); `src313_of_amp_gin`
joins the two halves into `SRC313 d`, the input of `hgrad_of_gt_core` (HGradGT313.lean:59). -/

set_option autoImplicit false

noncomputable section

namespace KWHGradAmp338
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRootJoin234 KWRootL6Adapter237
open KWRootL1eAdapter247 KWRootWTyping259
open KWRootL1fGap254 KWRootTailDecaySat266 KWRootTailDecayHGrad289 KWHGradGT313

/-- Card (a): the two y-weighted amplitude rows of `HGRAD` (299 Step 10). -/
def AMP (d : Data) : Prop :=
  ∃ R₀ CS : ℝ, 4 * d.a ≤ R₀ ∧ ∀ p : Point, 0 < p 3 →
    R₀ ≤ KWScalarEnd124.rad (p 1) (p 2) (p 3) →
      p 3 * |dS d p| ≤ CS * rate d R₀ p ∧ p 3 * |dT d p| ≤ CS * rate d R₀ p

/-! Identity rows (generic in `d`: `roots d` depends only on `d.a`). -/

theorem Pr_eq (d : Data) (p : KWStaticKWDerivatives.Point) :
    KWTargetApproximation.Pr d p = Pr2 p - d.a ^ 2 := by
  rw [Pr2_eq]
  simp [KWTargetApproximation.Pr, roots, KWScalarCoordinateBridge.polyRe,
    KWComplexRootPotential.polynomial, KWComplexRootPotential.factor, Complex.mul_re]
  ring

theorem Pi_eq (d : Data) (p : KWStaticKWDerivatives.Point) :
    KWTargetApproximation.Pi d p = Pi2 p := by
  rw [Pi2_eq]
  simp [KWTargetApproximation.Pi, roots, KWScalarCoordinateBridge.polyIm,
    KWComplexRootPotential.polynomial, KWComplexRootPotential.factor, Complex.mul_im]
  ring

theorem abs_Pr2_le (p : Point) : |Pr2 p| ≤ p 1 ^ 2 + p 2 ^ 2 := by
  rw [Pr2_eq, abs_le]; constructor <;> nlinarith [sq_nonneg (p 1), sq_nonneg (p 2)]

theorem abs_Pi2_le (p : Point) : |Pi2 p| ≤ p 1 ^ 2 + p 2 ^ 2 := by
  rw [Pi2_eq, abs_le]; constructor <;> nlinarith [sq_nonneg (p 1 - p 2), sq_nonneg (p 1 + p 2)]

/-- `y e^{-u2} |z|^2 ≤ 1` (299 Step 10, from `f - y|z|^2 = 4y^3/3 ≥ 0`). -/
theorem y_exp_z2_le (p : Point) (hy : 0 < p 3) :
    p 3 * Real.exp (-u2pt p) * (p 1 ^ 2 + p 2 ^ 2) ≤ 1 := by
  have hs : 0 < p 3 * (p 1 ^ 2 + p 2 ^ 2) + 4 * p 3 ^ 3 / 3 := by positivity
  have hu : Real.exp (-u2pt p) = (p 3 * (p 1 ^ 2 + p 2 ^ 2) + 4 * p 3 ^ 3 / 3)⁻¹ := by
    simp only [u2pt, KWScalarEnd124.u2]; rw [Real.exp_neg, Real.exp_log hs]
  rw [hu]
  have he : p 3 * (p 3 * (p 1 ^ 2 + p 2 ^ 2) + 4 * p 3 ^ 3 / 3)⁻¹ * (p 1 ^ 2 + p 2 ^ 2)
      = (p 3 * (p 1 ^ 2 + p 2 ^ 2)) / (p 3 * (p 1 ^ 2 + p 2 ^ 2) + 4 * p 3 ^ 3 / 3) := by ring
  rw [he, div_le_one hs]; nlinarith [pow_pos hy 3]

/-- `|e^{-h} - 1| ≤ |h| e^{|h|}`. -/
theorem abs_exp_neg_sub_one_le (h : ℝ) : |Real.exp (-h) - 1| ≤ |h| * Real.exp |h| := by
  have e1 := Real.add_one_le_exp (-h)
  have e2 := Real.add_one_le_exp h
  have hpos := Real.exp_pos (-h)
  have hmul : Real.exp (-h) * Real.exp h = 1 := by rw [← Real.exp_add]; simp
  have hle : Real.exp (-h) ≤ Real.exp |h| := Real.exp_le_exp.2 (neg_le_abs h)
  have hexp1 : 1 ≤ Real.exp |h| := Real.one_le_exp (abs_nonneg h)
  have hk : |h| * 1 ≤ |h| * Real.exp |h| := mul_le_mul_of_nonneg_left hexp1 (abs_nonneg h)
  rw [abs_le]; constructor
  · linarith [le_abs_self h]
  · have hsplit : Real.exp (-h) - 1 = Real.exp (-h) * (1 - Real.exp h) := by
      rw [mul_sub, mul_one, hmul]
    rw [hsplit]
    have h3 : 1 - Real.exp h ≤ |h| := by linarith [neg_le_abs h]
    calc Real.exp (-h) * (1 - Real.exp h) ≤ Real.exp (-h) * |h| :=
          mul_le_mul_of_nonneg_left h3 hpos.le
      _ ≤ Real.exp |h| * |h| := mul_le_mul_of_nonneg_right hle (abs_nonneg h)
      _ = |h| * Real.exp |h| := mul_comm _ _

/-- The ScalarEnd pointwise read-off: `|U d p - u2(p)| ≤ eta0 (U3 d) r ≤ A R0 / r`. -/
theorem h_bound (d : Data) (R₀ A : ℝ)
    (hbdd : ∀ R : ℝ, R₀ ≤ R → BddAbove (Set.range fun p : KWScalarEnd124.endRegion R =>
      |U3 d p.1.1 p.1.2.1 p.1.2.2 - KWScalarEnd124.u2 p.1.1 p.1.2.1 p.1.2.2|))
    (heta : ∀ R : ℝ, R₀ ≤ R → KWScalarEnd124.eta0 (U3 d) R ≤ A * R₀ / R)
    (p : Point) (hy : 0 < p 3) (hr : R₀ ≤ KWScalarEnd124.rad (p 1) (p 2) (p 3)) :
    |U d p - u2pt p| ≤ A * R₀ / KWScalarEnd124.rad (p 1) (p 2) (p 3) := by
  have hmem : ((p 1, p 2, p 3) : ℝ × ℝ × ℝ) ∈
      KWScalarEnd124.endRegion (KWScalarEnd124.rad (p 1) (p 2) (p 3)) := ⟨le_refl _, hy⟩
  have h1 := le_ciSup (hbdd _ hr)
    (⟨(p 1, p 2, p 3), hmem⟩ : KWScalarEnd124.endRegion (KWScalarEnd124.rad (p 1) (p 2) (p 3)))
  exact le_trans h1 (heta _ hr)

/-- Card (b), core: `ScalarEnd d` and `0 < d.a` give `AMP d` (299 Step 10), constant `e^A (A + 1)`. -/
theorem amp_of_scalarEnd_core (d : Data) (ha : 0 < d.a) (hE : ScalarEnd d) : AMP d := by
  obtain ⟨R₀, A, h4, hbdd, heta, -⟩ := hE
  refine ⟨R₀, Real.exp A * (A + 1), h4, fun p hy hr => ?_⟩
  have hR0 : 0 < R₀ := by linarith
  have hh := h_bound d R₀ A hbdd heta p hy hr
  set r := KWScalarEnd124.rad (p 1) (p 2) (p 3) with hrdef
  have hrp : 0 < r := lt_of_lt_of_le hR0 hr
  have hrate : rate d R₀ p = R₀ / r + d.a ^ 2 / r ^ 2 := rfl
  obtain ⟨h, hhdef⟩ : ∃ h : ℝ, h = U d p - u2pt p := ⟨_, rfl⟩
  rw [← hhdef] at hh
  have hUp : U d p = u2pt p + h := by rw [hhdef]; ring
  have hA0 : 0 ≤ A := by
    have h0 : 0 ≤ A * R₀ / r := le_trans (abs_nonneg _) hh
    have h1 : 0 ≤ A * R₀ := by
      have := mul_nonneg h0 hrp.le; rwa [div_mul_cancel₀ _ hrp.ne'] at this
    nlinarith
  have hq : R₀ / r ≤ 1 := (div_le_one hrp).2 hr
  have hhA : |h| ≤ A := by
    calc |h| ≤ A * R₀ / r := hh
      _ = A * (R₀ / r) := mul_div_assoc _ _ _
      _ ≤ A * 1 := mul_le_mul_of_nonneg_left hq hA0
      _ = A := mul_one A
  have hE0 : 0 < Real.exp (-u2pt p) := Real.exp_pos _
  have hZ := y_exp_z2_le p hy
  have hY : p 3 * Real.exp (-u2pt p) ≤ 1 / r ^ 2 := y_exp_le p hy
  have hb0 : 0 ≤ A * R₀ / r * Real.exp A :=
    mul_nonneg (div_nonneg (mul_nonneg hA0 hR0.le) hrp.le) (Real.exp_pos _).le
  have hm1 : |Real.exp (-h) - 1| ≤ A * R₀ / r * Real.exp A :=
    (abs_exp_neg_sub_one_le h).trans
      (mul_le_mul hh (Real.exp_le_exp.2 hhA) (Real.exp_pos _).le
        (div_nonneg (mul_nonneg hA0 hR0.le) hrp.le))
  have hexph : Real.exp (-h) ≤ Real.exp A := Real.exp_le_exp.2 (le_trans (neg_le_abs h) hhA)
  have hyE : 0 ≤ p 3 * Real.exp (-u2pt p) := (mul_pos hy hE0).le
  have hyEZ : 0 ≤ p 3 * Real.exp (-u2pt p) * (p 1 ^ 2 + p 2 ^ 2) := mul_nonneg hyE (by positivity)
  have hfin : Real.exp A * (A * (R₀ / r) + d.a ^ 2 / r ^ 2)
      ≤ Real.exp A * (A + 1) * rate d R₀ p := by
    rw [hrate, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have q1 : 0 ≤ R₀ / r := div_nonneg hR0.le hrp.le
    have q2 : 0 ≤ d.a ^ 2 / r ^ 2 := by positivity
    nlinarith [mul_nonneg hA0 q2]
  have hfin' : A * R₀ / r * Real.exp A ≤ Real.exp A * (A + 1) * rate d R₀ p := by
    refine le_trans ?_ hfin
    have q2 : 0 ≤ d.a ^ 2 / r ^ 2 := by positivity
    have : A * R₀ / r * Real.exp A = Real.exp A * (A * (R₀ / r)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  constructor
  · -- Step 10 closed form (row FT7) and the two geometric bounds.
    have hdS : dS d p = Real.exp (-u2pt p) * ((Real.exp (-h) - 1) * Pr2 p - Real.exp (-h) * d.a ^ 2) := by
      rw [show dS d p = Real.exp (-U d p) * KWTargetApproximation.Pr d p - Real.exp (-u2pt p) * Pr2 p
        from rfl, Pr_eq, hUp, neg_add, Real.exp_add]
      ring
    have htri : |(Real.exp (-h) - 1) * Pr2 p - Real.exp (-h) * d.a ^ 2|
        ≤ |Real.exp (-h) - 1| * (p 1 ^ 2 + p 2 ^ 2) + Real.exp A * d.a ^ 2 := by
      calc _ ≤ |(Real.exp (-h) - 1) * Pr2 p| + |Real.exp (-h) * d.a ^ 2| := abs_sub _ _
        _ = |Real.exp (-h) - 1| * |Pr2 p| + Real.exp (-h) * d.a ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg d.a)]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (abs_Pr2_le p) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hexph (sq_nonneg _))
    rw [hdS, abs_mul, abs_of_pos hE0, ← mul_assoc]
    calc p 3 * Real.exp (-u2pt p) * |(Real.exp (-h) - 1) * Pr2 p - Real.exp (-h) * d.a ^ 2|
        ≤ p 3 * Real.exp (-u2pt p) * (|Real.exp (-h) - 1| * (p 1 ^ 2 + p 2 ^ 2) + Real.exp A * d.a ^ 2) :=
          mul_le_mul_of_nonneg_left htri hyE
      _ = |Real.exp (-h) - 1| * (p 3 * Real.exp (-u2pt p) * (p 1 ^ 2 + p 2 ^ 2))
          + Real.exp A * d.a ^ 2 * (p 3 * Real.exp (-u2pt p)) := by ring
      _ ≤ A * R₀ / r * Real.exp A * 1 + Real.exp A * d.a ^ 2 * (1 / r ^ 2) :=
          add_le_add (mul_le_mul hm1 hZ hyEZ hb0)
            (mul_le_mul_of_nonneg_left hY (by positivity))
      _ = Real.exp A * (A * (R₀ / r) + d.a ^ 2 / r ^ 2) := by ring
      _ ≤ _ := hfin
  · have hdT : dT d p = Real.exp (-u2pt p) * ((Real.exp (-h) - 1) * Pi2 p) := by
      rw [show dT d p = Real.exp (-U d p) * KWTargetApproximation.Pi d p - Real.exp (-u2pt p) * Pi2 p
        from rfl, Pi_eq, hUp, neg_add, Real.exp_add]
      ring
    rw [hdT, abs_mul, abs_of_pos hE0, abs_mul, ← mul_assoc]
    calc p 3 * Real.exp (-u2pt p) * (|Real.exp (-h) - 1| * |Pi2 p|)
        ≤ p 3 * Real.exp (-u2pt p) * (|Real.exp (-h) - 1| * (p 1 ^ 2 + p 2 ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_Pi2_le p) (abs_nonneg _)) hyE
      _ = |Real.exp (-h) - 1| * (p 3 * Real.exp (-u2pt p) * (p 1 ^ 2 + p 2 ^ 2)) := by ring
      _ ≤ A * R₀ / r * Real.exp A * 1 := mul_le_mul hm1 hZ hyEZ hb0
      _ = A * R₀ / r * Real.exp A := mul_one _
      _ ≤ _ := hfin'

/-- Card (b), guarded form: `ValidData d → ScalarData d → ScalarEnd d → AMP d`
(`0 < d.a` is the first `ValidData` conjunct; `ScalarData d` is carried, not used). -/
theorem amp_of_scalarEnd (d : Data) (hV : ValidData d) (_hSD : ScalarData d) (hE : ScalarEnd d) :
    AMP d :=
  amp_of_scalarEnd_core d hV.1 hE

/-- The non-amplitude clauses of `SRC313` (HGradGT313.lean:48-55): 299 Steps 1-7 (the GIn half). -/
def GIn (d : Data) : Prop :=
  ∃ R₀ C0 C2 : ℝ, 4 * d.a ≤ R₀ ∧ ∀ p : Point, 0 < p 3 →
    R₀ ≤ KWScalarEnd124.rad (p 1) (p 2) (p 3) →
      ContDiffOn ℝ 2 (hdiff d) {q | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2} ∧
      (∀ j, dG d p j = KWStaticKWReconstruction.gradient (hdiff d) j p) ∧
      (∀ q, sdist2 p q ≤ (p 3 / 2) ^ 2 →
        |hdiff d q| ≤ C0 * R₀ / KWScalarEnd124.rad (p 1) (p 2) (p 3) ∧
        p 3 ^ 2 * |lap (hdiff d) q| ≤ C2 * rate d R₀ p)

theorem rate_mono (d : Data) (R₁ R : ℝ) (p : Point) (hR : R₁ ≤ R) (hr : 0 < KWScalarEnd124.rad (p 1) (p 2) (p 3)) :
    rate d R₁ p ≤ rate d R p := by
  unfold rate; gcongr

theorem le_abs_mul_rate (d : Data) (c R₁ R : ℝ) (p : Point) (h0 : 0 ≤ rate d R₁ p)
    (hm : rate d R₁ p ≤ rate d R p) : c * rate d R₁ p ≤ |c| * rate d R p :=
  le_trans (mul_le_mul_of_nonneg_right (le_abs_self c) h0) (mul_le_mul_of_nonneg_left hm (abs_nonneg c))

/-- Card (c): `AMP d` is the amplitude input of `SRC313` (joined with the named `GIn d` at `max` radius). -/
theorem src313_of_amp_gin (d : Data) (ha : 0 < d.a) (hA : AMP d) (hG : GIn d) : SRC313 d := by
  obtain ⟨R₂, CS, h42, hA⟩ := hA
  obtain ⟨R₁, C0, C2, h41, hG⟩ := hG
  refine ⟨max R₁ R₂, |C0|, |C2|, |CS|, le_trans h41 (le_max_left _ _), fun p hy hr => ?_⟩
  have hr1 : R₁ ≤ KWScalarEnd124.rad (p 1) (p 2) (p 3) := le_trans (le_max_left _ _) hr
  have hr2 : R₂ ≤ KWScalarEnd124.rad (p 1) (p 2) (p 3) := le_trans (le_max_right _ _) hr
  have hrp : 0 < KWScalarEnd124.rad (p 1) (p 2) (p 3) := lt_of_lt_of_le (by linarith) hr1
  have hnn : ∀ R, 0 ≤ R → 0 ≤ rate d R p := fun R hR => by unfold rate; positivity
  have hR1 : 0 ≤ R₁ := by linarith
  have hR2 : 0 ≤ R₂ := by linarith
  obtain ⟨hC, hsplit, hball⟩ := hG p hy hr1
  obtain ⟨hS, hT⟩ := hA p hy hr2
  refine ⟨hC, hsplit, fun q hq => ⟨?_, ?_⟩, ?_, ?_⟩
  · refine le_trans (hball q hq).1 ?_
    rw [mul_div_assoc, mul_div_assoc]
    exact le_trans (mul_le_mul_of_nonneg_right (le_abs_self C0) (div_nonneg hR1 hrp.le))
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_max_left _ _) hrp.le) (abs_nonneg _))
  · exact le_trans (hball q hq).2 (le_abs_mul_rate d C2 R₁ _ p (hnn _ hR1)
      (rate_mono d _ _ p (le_max_left _ _) hrp))
  · exact le_trans hS (le_abs_mul_rate d CS R₂ _ p (hnn _ hR2) (rate_mono d _ _ p (le_max_right _ _) hrp))
  · exact le_trans hT (le_abs_mul_rate d CS R₂ _ p (hnn _ hR2) (rate_mono d _ _ p (le_max_right _ _) hrp))

/-- Card (c), consumer row: `hgrad_of_gt_core` (HGradGT313.lean:59) with its `SRC313` input built from
`AMP d` (discharged here from `ScalarEnd d`) and the named `GIn d` binder; `GT231` remains. -/
theorem hgrad_of_scalarEnd_gin (d : Data) (hV : ValidData d) (hSD : ScalarData d) (hE : ScalarEnd d)
    (hGT : GT231) (hG : GIn d) : HGRAD d :=
  hgrad_of_gt_core d hV.1 hGT (src313_of_amp_gin d hV.1 (amp_of_scalarEnd d hV hSD hE) hG)

/-- Zeroth-order row (first test): `AMP (dA a)` for `0 < a` via the 313 witness `src313_dA`. -/
theorem amp_dA (a : ℝ) (ha : 0 < a) : AMP (dA a) := by
  obtain ⟨R₀, _, _, CS, h4, h⟩ := src313_dA a ha
  exact ⟨R₀, CS, h4, fun p hy hr => ⟨(h p hy hr).2.2.2.1, (h p hy hr).2.2.2.2⟩⟩

end KWHGradAmp338
