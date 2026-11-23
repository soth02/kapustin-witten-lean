/-
Packet 068, parent module 3: the scalar/projector estimate that turns the lane A weighted
derivative bound, the lane B value bounds and the lane C residual bound into the single
pole-side hypothesis `PoleBound068` consumed by `D1ImproperEnergy068`.

The two AND joins of the plan are visible here:
  * lane A AND lane B bound the projected squares `S061` (the weight `p053 = s^2` turns every
    projected square into `(s * P_k wd - (s * alpha_k) * P_k w)^2`, and the singular part of
    `s * alpha_k` is exactly absorbed by the lane B rate `|P_k w| <= C * s` for `k = 1, 2`);
  * lane B AND lane C bound the complete residual form.

No new mathematical definition is introduced.  The residual bound is taken as an explicit
hypothesis of the same literal shape lane C was asked to deliver.
-/
import D1Derivative068
import D1ValueBounds068
import ShiftedIntegrability068

set_option autoImplicit false

namespace KWGlobal068

open KWGlobal067 KWPole066 KWCompact061 KWProjector054 KWDensity055 KWPicone053
open MeasureTheory intervalIntegral Filter Set

/-! ### Elementary slot and projector estimates. -/

/-- A weighted bound on both coordinate blocks bounds the weighted concatenated 48-vector. -/
theorem cat055_mul_abs_le068 (c : ℝ) (u v : Fin 24 → ℝ) (B : ℝ)
    (hu : ∀ i : Fin 24, |c * u i| ≤ B) (hv : ∀ i : Fin 24, |c * v i| ≤ B) (j : Fin 48) :
    |c * cat055 u v j| ≤ B := by
  fin_cases j
  exacts [hu 0, hu 1, hu 2, hu 3, hu 4, hu 5, hu 6, hu 7, hu 8, hu 9, hu 10, hu 11, hu 12, hu 13, hu 14, hu 15, hu 16, hu 17, hu 18, hu 19, hu 20, hu 21, hu 22, hu 23, hv 0, hv 1, hv 2, hv 3, hv 4, hv 5, hv 6, hv 7, hv 8, hv 9, hv 10, hv 11, hv 12, hv 13, hv 14, hv 15, hv 16, hv 17, hv 18, hv 19, hv 20, hv 21, hv 22, hv 23]

/-- An unweighted bound on both coordinate blocks bounds the concatenated 48-vector. -/
theorem cat055_abs_le068 (u v : Fin 24 → ℝ) (B : ℝ)
    (hu : ∀ i : Fin 24, |u i| ≤ B) (hv : ∀ i : Fin 24, |v i| ≤ B) (j : Fin 48) :
    |cat055 u v j| ≤ B := by
  have h := cat055_mul_abs_le068 1 u v B (by simpa using hu) (by simpa using hv) j
  simpa using h

/-- Every accepted projector is real-linear in the scalar multiplier. -/
theorem project054_mul068 (k : Fin 3) (c : ℝ) (x : Fin 48 → ℝ) (i : Fin 48) :
    project054 k (fun j => c * x j) i = c * project054 k x i := by
  simp only [project054]
  split_ifs <;> ring

/-- Every accepted projector is a sup-norm contraction slotwise: each output slot is `0`,
an input slot, or a half-sum of an input slot and its partner with a unit sign. -/
theorem abs_project_le068 (k : Fin 3) (x : Fin 48 → ℝ) (i : Fin 48) (B : ℝ)
    (h : ∀ j : Fin 48, |x j| ≤ B) : |project054 k x i| ≤ B := by
  have h1 := abs_le.1 (h i)
  have h2 := abs_le.1 (h (partner054 i))
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (h i)
  simp only [project054, sgn054]
  split_ifs <;> rw [abs_le] <;> constructor <;> linarith

/-! ### The weighted shift `s * alpha_k` on the pole side. -/

/-- The exact cancellation identity: the accepted shift multiplied by the vanishing weight is
a single quotient whose numerator is bounded on the interior. -/
theorem s_alpha_eq068 {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (kk : ℝ) :
    sCurve061 t * alpha053 kk t
      = (sCurve061 t ^ 2 - kk * t ^ 2) / (t * sCurve061 t) := by
  have hs : 0 < sCurve061 t := sCurve061_pos h0 h1
  have hs2 : sCurve061 t ^ 2 = 1 - t ^ 2 := sCurve061_sq h0 h1
  rw [alpha053, ← hs2]
  field_simp
  ring

/-- Pole-side bound on the `k = 0` weighted shift: the vanishing weight beats `1/t`. -/
theorem shift_bound_zero068 {t : ℝ} (ht2 : 1/2 < t) (h1 : t < 1) (P D : ℝ) (hD : 0 ≤ D)
    (hP : |P| ≤ D) : |(sCurve061 t * alpha053 0 t) * P| ≤ 8 * D := by
  have h0 : (0:ℝ) < t := by linarith
  have hs : 0 < sCurve061 t := sCurve061_pos h0 h1
  have hsle : sCurve061 t ≤ 1 := sCurve061_le_one_b068 t
  have hden : 0 < t * sCurve061 t := by positivity
  rw [s_alpha_eq068 h0 h1, div_mul_eq_mul_div, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have habs : |(sCurve061 t ^ 2 - 0 * t ^ 2) * P| = sCurve061 t ^ 2 * |P| := by
    rw [abs_mul, zero_mul, sub_zero, abs_of_nonneg (by positivity : (0:ℝ) ≤ sCurve061 t ^ 2)]
  rw [habs]
  have e1 : sCurve061 t ^ 2 * |P| ≤ sCurve061 t ^ 2 * D :=
    mul_le_mul_of_nonneg_left hP (sq_nonneg _)
  nlinarith [mul_nonneg (mul_nonneg hs.le hD) (by linarith : (0:ℝ) ≤ 8 * t - sCurve061 t)]

/-- Pole-side bound on the `k = 1, 2` weighted shift: the lane B rate `|P_k w| <= D * s`
exactly absorbs the singular `-k*t/s` part of `s * alpha_k`. -/
theorem shift_bound_pos068 {t : ℝ} (ht2 : 1/2 < t) (h1 : t < 1) (kk : ℝ) (hk0 : 0 ≤ kk)
    (hk2 : kk ≤ 2) (P D : ℝ) (hD : 0 ≤ D) (hP : |P| ≤ D * sCurve061 t) :
    |(sCurve061 t * alpha053 kk t) * P| ≤ 8 * D := by
  have h0 : (0:ℝ) < t := by linarith
  have hs : 0 < sCurve061 t := sCurve061_pos h0 h1
  have hs2 : sCurve061 t ^ 2 = 1 - t ^ 2 := sCurve061_sq h0 h1
  have hsle : sCurve061 t ≤ 1 := sCurve061_le_one_b068 t
  have hden : 0 < t * sCurve061 t := by positivity
  rw [s_alpha_eq068 h0 h1, div_mul_eq_mul_div, abs_div, abs_of_pos hden, div_le_iff₀ hden]
  have hnum : |sCurve061 t ^ 2 - kk * t ^ 2| ≤ 3 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg t, sq_nonneg (sCurve061 t)]
  have hstep : |(sCurve061 t ^ 2 - kk * t ^ 2) * P| ≤ 3 * (D * sCurve061 t) := by
    rw [abs_mul]
    exact mul_le_mul hnum hP (abs_nonneg _) (by norm_num)
  nlinarith [mul_nonneg (mul_nonneg hD hs.le) (by linarith : (0:ℝ) ≤ 8 * t - 3)]

/-- The three accepted projector indices. -/
theorem fin3_cases068 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide

/-! ### The two AND joins. -/

/-- LANE A AND LANE B.  Every projected square of the accepted integrand is bounded on the
pole side.  `p053 = s^2` turns the square into `(s * P_k wd - (s * alpha_k) * P_k w)^2`. -/
theorem term_le068 {t : ℝ} (ht2 : 1/2 < t) (h1 : t < 1)
    (w wd : Fin 48 → ℝ) (CA CB : ℝ) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hwd : ∀ j : Fin 48, |sCurve061 t * wd j| ≤ CA)
    (hw : ∀ j : Fin 48, |w j| ≤ CB)
    (hPw : ∀ k : Fin 3, (k = 1 ∨ k = 2) → ∀ j : Fin 48,
      |project054 k w j| ≤ CB * sCurve061 t)
    (k : Fin 3) (i : Fin 48) :
    p053 t * (project054 k wd i - alpha053 ((k : ℕ) : ℝ) t * project054 k w i) ^ 2
      ≤ (CA + 8 * CB) ^ 2 := by
  have h0 : (0:ℝ) < t := by linarith
  have hs2 : sCurve061 t ^ 2 = 1 - t ^ 2 := sCurve061_sq h0 h1
  have hp : p053 t = sCurve061 t ^ 2 := by rw [hs2, p053]
  have hX : |sCurve061 t * project054 k wd i| ≤ CA := by
    rw [← project054_mul068]
    exact abs_project_le068 k _ i CA hwd
  have hY : |(sCurve061 t * alpha053 ((k : ℕ) : ℝ) t) * project054 k w i| ≤ 8 * CB := by
    rcases fin3_cases068 k with rfl | rfl | rfl
    · have h := shift_bound_zero068 ht2 h1 (project054 0 w i) CB hCB
        (abs_project_le068 0 w i CB hw)
      simpa using h
    · have h := shift_bound_pos068 ht2 h1 1 (by norm_num) (by norm_num)
        (project054 1 w i) CB hCB (hPw 1 (Or.inl rfl) i)
      simpa using h
    · have h := shift_bound_pos068 ht2 h1 2 (by norm_num) (by norm_num)
        (project054 2 w i) CB hCB (hPw 2 (Or.inr rfl) i)
      simpa using h
  have hXl := abs_le.1 hX
  have hYl := abs_le.1 hY
  have hrw : p053 t * (project054 k wd i - alpha053 ((k : ℕ) : ℝ) t * project054 k w i) ^ 2
      = (sCurve061 t * project054 k wd i
          - sCurve061 t * alpha053 ((k : ℕ) : ℝ) t * project054 k w i) ^ 2 := by
    rw [hp]; ring
  rw [hrw]
  nlinarith [hXl.1, hXl.2, hYl.1, hYl.2, hCA, hCB]

/-- The full projected-squares sum is bounded on the pole side. -/
theorem S061_le068 {ζ : ℝ → Fin 24 → ℂ} {t : ℝ} (ht2 : 1/2 < t) (h1 : t < 1)
    (CA CB : ℝ) (hCA : 0 ≤ CA) (hCB : 0 ≤ CB)
    (hA : ∀ i : Fin 24, |sCurve061 t * ud067 ζ t i| ≤ CA ∧ |sCurve061 t * vd067 ζ t i| ≤ CA)
    (hB1 : ∀ i : Fin 48, |w067 ζ t i| ≤ CB)
    (hB2 : ∀ k : Fin 3, (k = 1 ∨ k = 2) → ∀ i : Fin 48,
      |project054 k (w067 ζ t) i| ≤ CB * sCurve061 t) :
    S061 (u067 ζ) (v067 ζ) (ud067 ζ) (vd067 ζ) t ≤ 144 * (CA + 8 * CB) ^ 2 := by
  have hwd : ∀ j : Fin 48, |sCurve061 t * wd067 ζ t j| ≤ CA := fun j =>
    cat055_mul_abs_le068 (sCurve061 t) (ud067 ζ t) (vd067 ζ t) CA
      (fun i => (hA i).1) (fun i => (hA i).2) j
  have hbound : ∀ k : Fin 3, ∀ i : Fin 48,
      p053 t * (project054 k (wd067 ζ t) i
        - alpha053 ((k : ℕ) : ℝ) t * project054 k (w067 ζ t) i) ^ 2 ≤ (CA + 8 * CB) ^ 2 :=
    fun k i => term_le068 ht2 h1 (w067 ζ t) (wd067 ζ t) CA CB hCA hCB hwd hB1 hB2 k i
  have hsum : S061 (u067 ζ) (v067 ζ) (ud067 ζ) (vd067 ζ) t
      ≤ ∑ _k : Fin 3, ∑ _i : Fin 48, (CA + 8 * CB) ^ 2 := by
    refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => hbound k i
  have hconst : ∑ _k : Fin 3, ∑ _i : Fin 48, (CA + 8 * CB) ^ 2 = 144 * (CA + 8 * CB) ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ]
    ring
  linarith [hsum, hconst.le, hconst.ge]

/-- A slotwise bound gives a Euclidean square-norm bound. -/
theorem sqNorm_le068 (x : Fin 48 → ℝ) (B : ℝ) (h : ∀ j : Fin 48, |x j| ≤ B) :
    sqNorm054 x ≤ 48 * B ^ 2 := by
  have hstep : ∀ i : Fin 48, x i ^ 2 ≤ B ^ 2 := by
    intro i
    have := abs_le.1 (h i)
    nlinarith [this.1, this.2]
  have hsum : sqNorm054 x ≤ ∑ _i : Fin 48, B ^ 2 :=
    Finset.sum_le_sum fun i _ => hstep i
  have hconst : ∑ _i : Fin 48, B ^ 2 = 48 * B ^ 2 := by
    simp [Finset.sum_const, Finset.card_univ]
  linarith [hsum, hconst.le, hconst.ge]

/-- PARENT TARGET 2 (plan 068).  LANE A AND LANE B AND LANE C give the single pole-side
bound consumed by the improper-energy assembly.  The residual bound is taken as an explicit
hypothesis of exactly the shape lane C was commissioned to deliver. -/
theorem poleBound068 (ζ : ℝ → Fin 24 → ℂ) (hζ : D1Spec066 ζ)
    (hres : ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 1/2 < h → h < 1 → ∀ x : Fin 48 → ℝ,
      |residualForm061 h x| ≤ C * sqNorm054 x) :
    PoleBound068 ζ := by
  obtain ⟨CA, hCA, hAev⟩ := weighted_deriv_bound068 ζ hζ
  obtain ⟨CB, hCB, hBev⟩ := value_bounds068 ζ hζ
  obtain ⟨CC, hCC, hCall⟩ := hres
  refine ⟨144 * (CA + 8 * CB) ^ 2 + CC * (48 * CB ^ 2), ?_⟩
  have hhalf : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), 1/2 < t ∧ t < 1 := by
    filter_upwards [inter_mem_nhdsWithin (Set.Iio (1 : ℝ))
      (Ioi_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with t ht
    exact ⟨ht.2, ht.1⟩
  filter_upwards [hAev, hBev, hhalf] with t hA hB ht
  have h0 : (0:ℝ) < t := by linarith [ht.1]
  have hS := S061_le068 ht.1 ht.2 CA CB hCA hCB hA hB.1 hB.2
  have hSnn : 0 ≤ S061 (u067 ζ) (v067 ζ) (ud067 ζ) (vd067 ζ) t :=
    KWBoundary064.S061_nonneg064 h0 ht.2
  have hRnn : 0 ≤ residualForm061 t (w067 ζ t) :=
    KWResidual063.residual_nonneg063 t h0 ht.2 (w067 ζ t)
  have hsq := sqNorm_le068 (w067 ζ t) CB hB.1
  have hR := hCall t ht.1 ht.2 (w067 ζ t)
  have hR2 : residualForm061 t (w067 ζ t) ≤ CC * (48 * CB ^ 2) := by
    have h1 := le_trans (le_abs_self _) hR
    nlinarith [hsq, hCC]
  have habs : |shifted067 ζ t| = shifted067 ζ t := abs_of_nonneg (add_nonneg hSnn hRnn)
  rw [habs]
  exact add_le_add hS hR2

end KWGlobal068

#print axioms KWGlobal068.term_le068
#print axioms KWGlobal068.poleBound068
