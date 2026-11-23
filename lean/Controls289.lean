import HGrad289

/-! Controls for job kernel-root-taildecay-hgrad-lean-289.
C1 (predeclared, review 277 D5 datum): `scalar := u₂ + c`, `c ≠ 0`, roots `±0`. The connection is
unchanged (`dG = 0`, compiled), but the Higgs amplitude difference is `(e^{-c} - 1) e^{-u₂} Pr2`,
which is `O(1)` in `y|·|` along `w = 0`, `y = 1`, `x → ∞`; so `HGRAD` fails (compiled negation).
This is also the load-bearing-estimate mutant: every upstream clause (`a`, roots, connection) is kept
and only the `dS` row of `HGRAD` is violated.
C2 (predeclared): drop of `ScalarEnd` — the unguarded implication compiles (guard inert). -/

set_option autoImplicit false

noncomputable section

namespace KWRootTailDecayHGrad289Controls
open KWTargetApproximation KWRootL1fGap254 KWRootWTyping259 KWRootTailDecaySat266
open KWRootTailDecayHGrad289

/-- The 277 D5 cheap datum: roots `±0`, scalar `u₂ + c`. -/
noncomputable def dC (c : ℝ) : Data := { dA 0 with scalar := fun q => u2scalar q + c }

theorem gradient_add_const (f : KWStaticKWDerivatives.Point → ℝ) (c : ℝ) :
    KWStaticKWReconstruction.gradient (fun q => f q + c) = KWStaticKWReconstruction.gradient f := by
  funext j p
  show deriv (fun s => KWStaticKWDerivatives.slice f p j.succ s + c) (p j.succ)
    = deriv (KWStaticKWDerivatives.slice f p j.succ) (p j.succ)
  exact deriv_add_const c

/-- The connection is unchanged at `dC c`. -/
theorem dG_dC (c : ℝ) (p : KWTargetPerturbation.Point) : dG (dC c) p = 0 := by
  funext j
  show KWStaticKWReconstruction.gradient (fun q => u2pt q + c) j p - KWStaticKWReconstruction.gradient u2pt j p = 0
  rw [gradient_add_const, sub_self]

theorem dS_dC (c : ℝ) (p : KWTargetPerturbation.Point) :
    dS (dC c) p = (Real.exp (-c) - 1) * (Real.exp (-u2pt p) * Pr2 p) := by
  have hU : U (dC c) p = u2pt p + c := rfl
  have hP : KWTargetApproximation.Pr (dC c) p = Pr2 p := by
    show KWTargetApproximation.Pr (dA 0) p = Pr2 p
    rw [Pr_dA]; ring
  simp only [dS, hU, hP, neg_add, Real.exp_add]; ring

/-- Evaluation point `(t, x, w, y) = (0, X, 0, 1)`. -/
noncomputable def pX (X : ℝ) : KWTargetPerturbation.Point := ![0, X, 0, 1]

theorem pX1 (X : ℝ) : pX X 1 = X := rfl
theorem pX2 (X : ℝ) : pX X 2 = 0 := rfl
theorem pX3 (X : ℝ) : pX X 3 = 1 := rfl

theorem exp_u2_pX (X : ℝ) : Real.exp (-u2pt (pX X)) = (X ^ 2 + 4 / 3)⁻¹ := by
  have hs : 0 < pX X 3 * (pX X 1 ^ 2 + pX X 2 ^ 2) + 4 * pX X 3 ^ 3 / 3 := by
    rw [pX1, pX2, pX3]; positivity
  simp only [u2pt, KWScalarEnd124.u2]
  rw [Real.exp_neg, Real.exp_log hs, pX1, pX2, pX3]; norm_num

/-- C1 (compiled negation, non-universality of `HGRAD`): `¬ HGRAD (dC c)` for every `c ≠ 0`. -/
theorem C1_not_hgrad (c : ℝ) (hc : c ≠ 0) : ¬ HGRAD (dC c) := by
  rintro ⟨K, R₀, -, h⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = |Real.exp (-c) - 1| := ⟨_, rfl⟩
  have hδp : 0 < δ := by
    rw [hδ]; apply abs_pos.mpr
    intro h0
    apply hc
    have h1 : Real.exp (-c) = 1 := by linarith
    have h2 := Real.exp_eq_one_iff (-c) |>.mp h1
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 + |R₀| + 2 * |K * R₀| / δ := ⟨_, rfl⟩
  have hq0 : 0 ≤ 2 * |K * R₀| / δ := by positivity
  have hX2 : 2 ≤ X := by rw [hX]; linarith [abs_nonneg R₀]
  have hr : KWScalarEnd124.rad (pX X 1) (pX X 2) (pX X 3) = Real.sqrt (X ^ 2 + 1) := by
    simp only [KWScalarEnd124.rad, pX1, pX2, pX3]; congr 1; ring
  have hXr : X ≤ Real.sqrt (X ^ 2 + 1) := by
    calc X = Real.sqrt (X ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (X ^ 2 + 1) := Real.sqrt_le_sqrt (by linarith)
  have hRr : R₀ ≤ KWScalarEnd124.rad (pX X 1) (pX X 2) (pX X 3) := by
    rw [hr]; have : |R₀| ≤ X := by rw [hX]; linarith
    linarith [le_abs_self R₀]
  obtain ⟨-, hS, -⟩ := h (pX X) (by rw [pX3]; norm_num) hRr
  have ha : (dC c).a = 0 := rfl
  have hP : Pr2 (pX X) = X ^ 2 := by rw [Pr2_eq, pX1, pX2]; ring
  rw [dS_dC, ha, hr, pX3, exp_u2_pX, hP, abs_mul, ← hδ,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (X ^ 2 + 4 / 3)⁻¹ * X ^ 2)] at hS
  have hq : 3 / 4 ≤ (X ^ 2 + 4 / 3)⁻¹ * X ^ 2 := by
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; nlinarith
  have hs0 : 0 < Real.sqrt (X ^ 2 + 1) := lt_of_lt_of_le (by linarith) hXr
  have h1 : K * (R₀ / Real.sqrt (X ^ 2 + 1) + 0 ^ 2 / Real.sqrt (X ^ 2 + 1) ^ 2) ≤ |K * R₀| / X := by
    rw [show K * (R₀ / Real.sqrt (X ^ 2 + 1) + 0 ^ 2 / Real.sqrt (X ^ 2 + 1) ^ 2)
      = K * R₀ / Real.sqrt (X ^ 2 + 1) by ring]
    calc K * R₀ / Real.sqrt (X ^ 2 + 1) ≤ |K * R₀| / Real.sqrt (X ^ 2 + 1) :=
          div_le_div_of_nonneg_right (le_abs_self _) hs0.le
      _ ≤ |K * R₀| / X := div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hXr
  have key : δ * (3 / 4) ≤ |K * R₀| / X := by
    have : δ * (3 / 4) ≤ δ * ((X ^ 2 + 4 / 3)⁻¹ * X ^ 2) := by gcongr
    linarith
  rw [le_div_iff₀ (by linarith)] at key
  have hXd : δ * X = δ * (2 + |R₀|) + 2 * |K * R₀| := by
    rw [hX]; field_simp; ring
  nlinarith [abs_nonneg R₀, abs_nonneg (K * R₀)]

/-- C2 (drop of `ScalarEnd`, compiled positive: guard inert). -/
theorem C2_scalarEnd_drop (d : Data) (hG : HGRAD d) : TailDecay d := tailDecay_of_hgrad_core d hG

end KWRootTailDecayHGrad289Controls
