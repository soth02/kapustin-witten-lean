/-
Branch actual-compact-join-010, B4 compact join.

Literal local aliases of the frozen obligation card, plus the signed pointwise
identity `f = D + Vraw + deriv J` on the ORIGINAL domain hypotheses.

No structural, coefficient, regularity or integrability premise is supplied:
B symmetry / X skewness are consumed inside accepted `KWCurrent009`, and the
Z transpose is collapsed here by accepted `KWStruct009.actual_Z_skew009`.
-/
import ActualJet009
import Current009

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section

namespace KWCompact010

open Finset
open KWPhysK2096 KWProfileData090 KWData086 KWInteger084
open KWJet009 KWCurrent009

/-! ### The frozen literal aliases -/

/-- `D(h) = P * (∑ ud² + ∑ vd²)`, the derivative energy density. -/
noncomputable def D010 (q : Pair084) (r h : ℝ) : ℝ :=
  p096 h * ((∑ i : Fin 24, (du086 q r h) i ^ 2) + (∑ i : Fin 24, (dv086 q r h) i ^ 2))

/-- `Ru(h) = Q(u, R096 h, u)`. -/
noncomputable def Ru010 (q : Pair084) (r h : ℝ) : ℝ :=
  Qf009 (uMer086 q r h) (R096 h) (uMer086 q r h)

/-- `Rv(h) = Q(v, R096 h, v)`. -/
noncomputable def Rv010 (q : Pair084) (r h : ℝ) : ℝ :=
  Qf009 (vMer086 q r h) (R096 h) (vMer086 q r h)

/-- `M(h) = n²/P * (∑ u² + ∑ v²)`, the raw mass-over-p term. -/
noncomputable def M010 (n : ℤ) (q : Pair084) (r h : ℝ) : ℝ :=
  (n : ℝ) ^ 2 / p096 h
    * ((∑ i : Fin 24, (uMer086 q r h) i ^ 2) + (∑ i : Fin 24, (vMer086 q r h) i ^ 2))

/-- `Sterm(h) = 2 n Q(v, S096 h, u)`, the coupling term. -/
noncomputable def Sterm010 (n : ℤ) (q : Pair084) (r h : ℝ) : ℝ :=
  2 * (n : ℝ) * Qf009 (vMer086 q r h) (S096 h) (uMer086 q r h)

/-- `Vraw = Ru + Rv + M + Sterm`.  RAW: Picone's `+2*mass` is NOT included. -/
noncomputable def Vraw010 (n : ℤ) (q : Pair084) (r h : ℝ) : ℝ :=
  Ru010 q r h + Rv010 q r h + M010 n q r h + Sterm010 n q r h

/-- `f(h)`, the accepted actual profile density. -/
noncomputable def f010 (n : ℤ) (q : Pair084) (r h : ℝ) : ℝ := profileDensity090 n q r h

/-- `J(h)`, the accepted actual boundary current. -/
noncomputable def J010 (n : ℤ) (q : Pair084) (r h : ℝ) : ℝ := current009 n q r h

/-! ### The two pairings agree definitionally -/

/-- `Q009` and `Qf009` are the same finite double sum in the same index order. -/
theorem Q009_eq_Qf009 (x : Fin 24 → ℝ) (M : Fin 24 → Fin 24 → ℝ) (y : Fin 24 → ℝ) :
    Q009 x M y = Qf009 x M y := rfl

/-! ### Entrywise linearity of the pairing -/

theorem Qf_sub010 (x y : Fin 24 → ℝ) (M N : Fin 24 → Fin 24 → ℝ) :
    Qf009 x (fun i j => M i j - N i j) y = Qf009 x M y - Qf009 x N y := by
  simp only [Qf009, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem Qf_add3_010 (x y : Fin 24 → ℝ) (M N K : Fin 24 → Fin 24 → ℝ) :
    Qf009 x (fun i j => M i j + N i j + K i j) y
      = Qf009 x M y + Qf009 x N y + Qf009 x K y := by
  simp only [Qf009, mul_add, add_mul, Finset.sum_add_distrib]

/-! ### The two derivative-carrying blocks, expanded -/

/-- `R = H - B'` with `B'` the LITERAL accepted actual derivative `Bp009`. -/
theorem R096_eq010 (h : ℝ) : R096 h = fun i j => H096 h i j - Bp009 h i j := rfl

/-- `S = -X' + (Y - Yᵀ) + Z` with `X'` the LITERAL accepted actual derivative. -/
theorem S096_eq010 (h : ℝ) :
    S096 h = fun i j => -Xp009 h i j + Y096 h i j - Y096 h j i + Z096 h i j := rfl

theorem Qf_add4_010 (x y : Fin 24 → ℝ) (M N K L : Fin 24 → Fin 24 → ℝ) :
    Qf009 x (fun i j => M i j + N i j - K i j + L i j) y
      = Qf009 x M y + Qf009 x N y - Qf009 x K y + Qf009 x L y := by
  simp only [Qf009, mul_add, add_mul, mul_sub, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem Qf_subm010 (x y : Fin 24 → ℝ) (M N : Fin 24 → Fin 24 → ℝ) :
    Qf009 x (subm009 M N) y = Qf009 x M y - Qf009 x N y := Qf_sub010 x y M N

theorem Qf_R010 (x y : Fin 24 → ℝ) (h : ℝ) :
    Qf009 x (R096 h) y = Qf009 x (H096 h) y - Qf009 x (Bp009 h) y := by
  rw [R096_eq010]; exact Qf_sub010 x y (H096 h) (Bp009 h)

theorem Qf_S010 (x y : Fin 24 → ℝ) (h : ℝ) :
    Qf009 x (S096 h) y
      = Qf009 x (fun i j => -Xp009 h i j) y + Qf009 x (Y096 h) y
        - Qf009 x (tr009 (Y096 h)) y + Qf009 x (Z096 h) y := by
  rw [S096_eq010]
  exact Qf_add4_010 x y (fun i j => -Xp009 h i j) (Y096 h) (tr009 (Y096 h)) (Z096 h)

theorem Qf_neg010 (x y : Fin 24 → ℝ) (M : Fin 24 → Fin 24 → ℝ) :
    Qf009 x (fun i j => -M i j) y = -Qf009 x M y := by
  simp only [Qf009, mul_neg, neg_mul, Finset.sum_neg_distrib]

/-- Accepted `Z` skewness collapses `Z - Zᵀ` to `2Z`.  This is the ONLY place a
structural law is used in this module. -/
theorem Qf_trZ010 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (x y : Fin 24 → ℝ) :
    Qf009 x (tr009 (Z096 h)) y = -Qf009 x (Z096 h) y := by
  have hT : tr009 (Z096 h) = fun i j => -Z096 h i j := by
    funext i j
    show Z096 h j i = -Z096 h i j
    exact KWStruct009.actual_Z_skew009 h0 h1 j i
  rw [hT]
  exact Qf_neg010 x y (Z096 h)

theorem Qf_Zskew010 {h : ℝ} (h0 : 0 < h) (h1 : h < 1) (x y : Fin 24 → ℝ) :
    Qf009 x (subm009 (Z096 h) (tr009 (Z096 h))) y = 2 * Qf009 x (Z096 h) y := by
  rw [Qf_subm010, Qf_trZ010 h0 h1]; ring

/-! ### The literal signed pointwise join -/

/-- **B4 pointwise join, derivative form.**  The accepted actual current has a
genuine derivative at every interior height, and that derivative is exactly
`f - D - Vraw`. -/
theorem current_derivative010 (n : ℤ) (q : Pair084) (r h : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hn : 2 ≤ n) (hmode : Mode084 n q r)
    (h0 : 0 < h) (h1 : h < 1) :
    HasDerivAt (fun t : ℝ => J010 n q r t)
      (f010 n q r h - D010 q r h - Vraw010 n q r h) h := by
  have H := actual_current_hasDeriv009 n q r h hq hr hn hmode h0 h1
  have hval :
      f010 n q r h - D010 q r h - Vraw010 n q r h
        = 2 * Qf009 (du086 q r h) (B096 h) (uMer086 q r h)
          + 2 * Qf009 (dv086 q r h) (B096 h) (vMer086 q r h)
          + 2 * (n : ℝ) * (Qf009 (dv086 q r h) (X096 h) (uMer086 q r h)
              - Qf009 (du086 q r h) (X096 h) (vMer086 q r h))
          + Qf009 (uMer086 q r h) (Bp009 h) (uMer086 q r h)
          + Qf009 (vMer086 q r h) (Bp009 h) (vMer086 q r h)
          + 2 * (n : ℝ) * Qf009 (vMer086 q r h) (Xp009 h) (uMer086 q r h) := by
    simp only [f010, D010, Vraw010, Ru010, Rv010, M010, Sterm010,
      actual_profile_jet009 n q r h h0 h1, Q009_eq_Qf009, mass009,
      Qf_R010, Qf_S010, Qf_neg010, Qf_subm010, Qf_trZ010 h0 h1]
    ring
  rw [hval]
  exact H

/-- **B4 pointwise join, literal form.**  For every interior height,
`f(h) = D(h) + Vraw(h) + deriv J h`, with `deriv` the genuine derivative. -/
theorem density_current010 (n : ℤ) (q : Pair084) (r h : ℝ)
    (hq : PairCore084 q) (hr : 0 < r) (hn : 2 ≤ n) (hmode : Mode084 n q r)
    (h0 : 0 < h) (h1 : h < 1) :
    f010 n q r h
      = D010 q r h + Vraw010 n q r h + deriv (fun t : ℝ => J010 n q r t) h := by
  rw [(current_derivative010 n q r h hq hr hn hmode h0 h1).deriv]
  ring

end KWCompact010
