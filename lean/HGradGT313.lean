import HGrad289
import Consumer289

/-! Job kernel-root-hgrad-lean-313 (card KERNEL-ROOT-HGRAD-Lean).
`GT231` is the Gilbarg-Trudinger (2.31) per-component interior gradient estimate for the Poisson
equation in `R^3` (299 PROOF.md Step 8, IMP-GT), stated for the static `gradient` of
StaticKWReconstruction.lean:20 on spatial balls (coordinates 1..3 of `Point = Fin 4 -> R`).
`SRC313 d` is the one further named calculus Prop: the 299 Steps 1-7 and 10 conclusions for
`h = U d - u2pt` (regularity, gradient splitting, ball bounds for `h` and its Laplacian, and the two
y-weighted amplitude rows). `hgrad_of_gt` proves `HGrad289.HGRAD d` (imported, never restated)
from them (299 Step 9 arithmetic). `hROOT_of_gt` is the 289 review probe RP3 with its `hG` binder
discharged by `GT231` and a guarded `SRC313` binder. -/

set_option autoImplicit false

noncomputable section

namespace KWHGradGT313
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRootJoin234 KWRootL6Adapter237
open KWRootL1eAdapter247 KWRootWTyping259
open KWRootL1fGap254 KWRootTailDecaySat266 KWRootTailDecayHGrad289

/-- Squared spatial distance (coordinates 1, 2, 3). -/
def sdist2 (p q : Point) : ℝ := (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 + (q 3 - p 3) ^ 2

/-- Spatial Laplacian built from the static `gradient` (StaticKWReconstruction.lean:20). -/
def lap (h : Point → ℝ) (p : Point) : ℝ :=
  ∑ j : Fin 3, KWStaticKWReconstruction.gradient (KWStaticKWReconstruction.gradient h j) j p

/-- GT (2.31), per-component form (299 PROOF.md Step 8): for `h` that is `C^2` near the closed
spatial ball of radius `ρ` about `p`, `|∂_j h(p)| ≤ (3/ρ) sup |h| + (ρ/2) sup |Δh|` (sup over the
closed ball, which dominates the boundary sup of the literature statement). -/
def GT231 : Prop :=
  ∀ (h : Point → ℝ) (p : Point) (ρ M0 M2 : ℝ), 0 < ρ →
    ContDiffOn ℝ 2 h {q | sdist2 p q < (3 * ρ / 2) ^ 2} →
    (∀ q, sdist2 p q ≤ ρ ^ 2 → |h q| ≤ M0) →
    (∀ q, sdist2 p q ≤ ρ ^ 2 → |lap h q| ≤ M2) →
    ∀ j : Fin 3, |KWStaticKWReconstruction.gradient h j p| ≤ 3 / ρ * M0 + ρ / 2 * M2

/-- The scalar difference `h = U d - u₂`. -/
def hdiff (d : Data) (q : Point) : ℝ := U d q - u2pt q

/-- The rate `R₀/r + a²/r²` of `HGRAD` (HGrad289.lean:33). -/
def rate (d : Data) (R₀ : ℝ) (p : Point) : ℝ :=
  R₀ / KWScalarEnd124.rad (p 1) (p 2) (p 3) + d.a ^ 2 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2

/-- The further named calculus Prop (299 Steps 1-7, 10 at the ball of radius `y/2`). -/
def SRC313 (d : Data) : Prop :=
  ∃ R₀ C0 C2 CS : ℝ, 4 * d.a ≤ R₀ ∧ ∀ p : Point, 0 < p 3 →
    R₀ ≤ KWScalarEnd124.rad (p 1) (p 2) (p 3) →
      ContDiffOn ℝ 2 (hdiff d) {q | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2} ∧
      (∀ j, dG d p j = KWStaticKWReconstruction.gradient (hdiff d) j p) ∧
      (∀ q, sdist2 p q ≤ (p 3 / 2) ^ 2 →
        |hdiff d q| ≤ C0 * R₀ / KWScalarEnd124.rad (p 1) (p 2) (p 3) ∧
        p 3 ^ 2 * |lap (hdiff d) q| ≤ C2 * rate d R₀ p) ∧
      p 3 * |dS d p| ≤ CS * rate d R₀ p ∧ p 3 * |dT d p| ≤ CS * rate d R₀ p

/-- 299 Step 9: `GT231` and `SRC313 d` give `HGRAD d`, under the `0 < d.a` guard. -/
theorem hgrad_of_gt_core (d : Data) (ha : 0 < d.a) (hGT : GT231) (hS : SRC313 d) : HGRAD d := by
  obtain ⟨R₀, C0, C2, CS, hR, h⟩ := hS
  refine ⟨6 * |C0| + |C2| / 4 + |CS|, R₀, hR, fun p hy hr => ?_⟩
  obtain ⟨hC, hsplit, hball, hdS, hdT⟩ := h p hy hr
  have hR0 : 0 < R₀ := by linarith
  have hrp : 0 < KWScalarEnd124.rad (p 1) (p 2) (p 3) := lt_of_lt_of_le hR0 hr
  set r := KWScalarEnd124.rad (p 1) (p 2) (p 3) with hrdef
  have hq1 : 0 ≤ R₀ / r := by positivity
  have hq2 : 0 ≤ d.a ^ 2 / r ^ 2 := by positivity
  have hrate : rate d R₀ p = R₀ / r + d.a ^ 2 / r ^ 2 := rfl
  have hS0 : 0 ≤ rate d R₀ p := by rw [hrate]; positivity
  have hK0 : 0 ≤ 6 * |C0| + |C2| / 4 := by positivity
  have hρ : 0 < p 3 / 2 := by positivity
  -- GT231 at radius y/2 with M0 = C0 R₀ / r and M2 = C2 rate / y².
  have hG := hGT (hdiff d) p (p 3 / 2) (C0 * R₀ / r) (C2 * rate d R₀ p / p 3 ^ 2) hρ hC
    (fun q hq => (hball q hq).1)
    (fun q hq => by
      rw [le_div_iff₀ (by positivity)]; linarith [(hball q hq).2, mul_comm (p 3 ^ 2) |lap (hdiff d) q|])
  have hcomp : ∀ j, p 3 * |dG d p j| ≤ (6 * |C0| + |C2| / 4) * rate d R₀ p := by
    intro j
    rw [hsplit j]
    have hj := mul_le_mul_of_nonneg_left (hG j) hy.le
    have he : p 3 * (3 / (p 3 / 2) * (C0 * R₀ / r) + p 3 / 2 / 2 * (C2 * rate d R₀ p / p 3 ^ 2))
        = 6 * (C0 * (R₀ / r)) + C2 / 4 * rate d R₀ p := by
      field_simp; ring
    rw [he] at hj
    have h1 : C0 * (R₀ / r) ≤ |C0| * rate d R₀ p := by
      calc C0 * (R₀ / r) ≤ |C0| * (R₀ / r) := mul_le_mul_of_nonneg_right (le_abs_self C0) hq1
        _ ≤ |C0| * rate d R₀ p := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg C0); rw [hrate]; linarith
    have h2 : C2 / 4 * rate d R₀ p ≤ |C2| / 4 * rate d R₀ p :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self C2]) hS0
    nlinarith
  have hnorm : p 3 * ‖dG d p‖ ≤ (6 * |C0| + |C2| / 4) * rate d R₀ p := by
    have hb : ‖dG d p‖ ≤ (6 * |C0| + |C2| / 4) * rate d R₀ p / p 3 := by
      apply (pi_norm_le_iff_of_nonneg (by positivity)).2
      intro j
      rw [Real.norm_eq_abs, le_div_iff₀ hy]; linarith [hcomp j, mul_comm (p 3) |dG d p j|]
    calc p 3 * ‖dG d p‖ ≤ p 3 * ((6 * |C0| + |C2| / 4) * rate d R₀ p / p 3) :=
          mul_le_mul_of_nonneg_left hb hy.le
      _ = (6 * |C0| + |C2| / 4) * rate d R₀ p := by field_simp; ring
  have hCS : CS * rate d R₀ p ≤ (6 * |C0| + |C2| / 4 + |CS|) * rate d R₀ p :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self CS]) hS0
  have hK : (6 * |C0| + |C2| / 4) * rate d R₀ p ≤ (6 * |C0| + |C2| / 4 + |CS|) * rate d R₀ p :=
    mul_le_mul_of_nonneg_right (by linarith [abs_nonneg CS]) hS0
  exact ⟨le_trans hnorm hK, le_trans hdS hCS, le_trans hdT hCS⟩

/-- Card (b), guarded form: `ValidData d → ScalarData d → 0 < d.a → GT231 → HGRAD d`, with the
one further named Prop `SRC313 d`. `ScalarData d` is carried (it is what 299 uses to prove `SRC313`). -/
theorem hgrad_of_gt (d : Data) (_hV : ValidData d) (_hSD : ScalarData d) (ha : 0 < d.a)
    (hGT : GT231) (hS : SRC313 d) : HGRAD d :=
  hgrad_of_gt_core d ha hGT hS

/-- Card (c), first half: composition with `tailDecay_of_hgrad_core` (HGrad289.lean:183). -/
theorem tailDecay_of_gt (d : Data) (hV : ValidData d) (hSD : ScalarData d)
    (hGT : GT231) (hS : SRC313 d) : TailDecay d :=
  tailDecay_of_hgrad_core d (hgrad_of_gt d hV hSD hV.1 hGT hS)

/-- Card (c), second half: the 289 review probe `RP3_hROOT_of_hgrad` (ReviewProbe289.lean) with its
`hG` binder discharged by `GT231` and the guarded `SRC313` binder. -/
theorem hROOT_of_gt (d : Data)
    (Q : ∀ (_hd : ValidData d) (_hs : ScalarData d) (C : ℝ) (_hB : KWE3HExt146.BoundOn (KWE3HExt146.Hpt d) C),
      LeafPreds KWE3JetCarrier121.E3)
    (hBar : ValidData d → ScalarData d → HBar d)
    (hGT : GT231)
    (hSRC : ValidData d → ScalarData d → SRC313 d)
    (hBaseRest : ∀ hd hs C hB, BaseRest (bindL1f d (Q hd hs C hB)))
    (hEdgesRest : ∀ hd hs C hB,
      EdgesRest3 ((KWCoreLowerBoundTyped161.Hact d C hB : KWE3JetCarrier121.E3 →L[ℝ] KWE3HExt146.OutL2) :
        KWE3JetCarrier121.E3 →ₗ[ℝ] KWE3HExt146.OutL2) (bindL1f d (Q hd hs C hB)))
    (hREAL : ∀ hd hs C hB (X : KWE3JetCarrier121.E3), KWCoreLowerBoundTyped161.Hact d C hB X = 0 →
      (Q hd hs C hB).kernel_element_zero X → KWRootJoin234.RealizedZero X)
    (hInj : ∀ X : KWE3JetCarrier121.E3, KWRootJoin234.RealizedZero X → X = 0) :
    KWRootJoin234.HROOT d :=
  hROOT_of_leaves_L6_L1e_L1f d Q hBar (KWRootFrame281.FRAME281 d) (fun _ _ => KWRootFrame281.frame281 d)
    (fun hd hs C hB => KWRootTailDecayHGrad289Consumer.h093_of_hgrad d (Q hd hs C hB)
      (hgrad_of_gt d hd hs hd.1 hGT (hSRC hd hs)))
    hBaseRest hEdgesRest hREAL hInj

/-! First test: zeroth-order case (`U = u₂`, datum `dA a`, HGrad289 / Sat266). -/

theorem hdiff_dA (a : ℝ) : hdiff (dA a) = fun _ => 0 := by
  funext q; show u2pt q - u2pt q = 0; exact sub_self _

theorem gradient_zero (j : Fin 3) (p : Point) :
    KWStaticKWReconstruction.gradient (fun _ : Point => (0 : ℝ)) j p = 0 := by
  show deriv (fun _ : ℝ => (0 : ℝ)) (p j.succ) = 0
  exact deriv_const _ _

theorem lap_zero (p : Point) : lap (fun _ : Point => (0 : ℝ)) p = 0 := by
  have h : ∀ j : Fin 3, KWStaticKWReconstruction.gradient (fun _ : Point => (0 : ℝ)) j = fun _ => 0 :=
    fun j => funext fun q => gradient_zero j q
  simp only [lap, h, gradient_zero, Finset.sum_const_zero]

/-- `SRC313 (dA a)` for `0 < a` (zeroth-order case; satisfiability witness of `SRC313`). -/
theorem src313_dA (a : ℝ) (ha : 0 < a) : SRC313 (dA a) := by
  refine ⟨4 * a, 0, 0, 1, le_refl _, fun p hy hr => ?_⟩
  have hA : (dA a).a = a := rfl
  have hr0 : 0 ≤ KWScalarEnd124.rad (p 1) (p 2) (p 3) := Real.sqrt_nonneg _
  have hrate : 0 ≤ rate (dA a) (4 * a) p := by unfold rate; rw [hA]; positivity
  rw [hdiff_dA]
  refine ⟨contDiffOn_const, fun j => by rw [dG_dA, gradient_zero]; rfl, fun q _ => ?_, ?_, ?_⟩
  · rw [lap_zero]; simp
  · rw [dS_dA, abs_neg, abs_of_nonneg (by positivity)]
    have hE := y_exp_le p hy
    calc p 3 * (Real.exp (-u2pt p) * a ^ 2) = (p 3 * Real.exp (-u2pt p)) * a ^ 2 := by ring
      _ ≤ (1 / KWScalarEnd124.rad (p 1) (p 2) (p 3) ^ 2) * a ^ 2 := by gcongr
      _ ≤ 1 * rate (dA a) (4 * a) p := by
        unfold rate; rw [hA, one_div_mul_eq_div]
        have : 0 ≤ 4 * a / KWScalarEnd124.rad (p 1) (p 2) (p 3) := by positivity
        linarith
  · rw [dT_dA, abs_zero, mul_zero]; linarith

/-- Zeroth-order case of (b): `HGRAD (dA a)` through `GT231` and `SRC313`. -/
theorem hgrad_dA_of_gt (a : ℝ) (ha : 0 < a) (hGT : GT231) : HGRAD (dA a) :=
  hgrad_of_gt_core (dA a) ha hGT (src313_dA a ha)

/-! GT231 instance witnesses: the hypotheses are jointly satisfiable and the conclusion holds. -/

/-- `h = 0`. -/
theorem gt231_instance_zero (p : Point) (ρ : ℝ) (_hρ : 0 < ρ) :
    ContDiffOn ℝ 2 (fun _ : Point => (0 : ℝ)) {q | sdist2 p q < (3 * ρ / 2) ^ 2} ∧
    (∀ q, sdist2 p q ≤ ρ ^ 2 → |(fun _ : Point => (0 : ℝ)) q| ≤ 0) ∧
    (∀ q, sdist2 p q ≤ ρ ^ 2 → |lap (fun _ : Point => (0 : ℝ)) q| ≤ 0) ∧
    ∀ j : Fin 3, |KWStaticKWReconstruction.gradient (fun _ : Point => (0 : ℝ)) j p|
      ≤ 3 / ρ * 0 + ρ / 2 * 0 :=
  ⟨contDiffOn_const, fun _ _ => by simp, fun q _ => by rw [lap_zero]; simp,
    fun j => by rw [gradient_zero]; simp⟩

theorem gradient_coord1 (p : Point) :
    KWStaticKWReconstruction.gradient (fun q : Point => q 1) 0 p = 1 := by
  have h : KWStaticKWDerivatives.slice (fun q : Point => q 1) p 1 = id := by
    funext s; simp [KWStaticKWDerivatives.slice]
  show KWStaticKWDerivatives.coordDeriv (fun q : Point => q 1) p 1 = 1
  rw [KWStaticKWDerivatives.coordDeriv, h, deriv_id]

/-- `h = x` (coordinate 1): `M0 = |p 1| + ρ`, `M2 = 0`; conclusion `1 ≤ 3 (|p 1| + ρ) / ρ`. -/
theorem gt231_instance_x (p : Point) (ρ : ℝ) (hρ : 0 < ρ) :
    (∀ q, sdist2 p q ≤ ρ ^ 2 → |(fun q : Point => q 1) q| ≤ |p 1| + ρ) ∧
    |KWStaticKWReconstruction.gradient (fun q : Point => q 1) 0 p| ≤ 3 / ρ * (|p 1| + ρ) + ρ / 2 * 0 := by
  refine ⟨fun q hq => ?_, ?_⟩
  · have h1 : (q 1 - p 1) ^ 2 ≤ ρ ^ 2 := by
      unfold sdist2 at hq; nlinarith [sq_nonneg (q 2 - p 2), sq_nonneg (q 3 - p 3)]
    have h2 : |q 1 - p 1| ≤ ρ := by
      have := sq_le_sq.1 h1; rwa [abs_of_pos hρ] at this
    calc |q 1| = |p 1 + (q 1 - p 1)| := by congr 1; ring
      _ ≤ |p 1| + |q 1 - p 1| := abs_add _ _
      _ ≤ |p 1| + ρ := by linarith
  · rw [gradient_coord1, abs_one, mul_zero, add_zero, mul_add, div_mul_cancel₀ _ hρ.ne']
    have : 0 ≤ 3 / ρ * |p 1| := by positivity
    linarith

end KWHGradGT313
