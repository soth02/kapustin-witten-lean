import Imports499
set_option autoImplicit false
noncomputable section
namespace KWEHead511
open KWCoordinateLaplacian KWMinimumTarget KWRLap453 KWEJoin467 KWE2499
open scoped ContDiff ENNReal
noncomputable def eBall (a : Point) (r : ℝ) : Set Point := {p | sqDist p a < r^2}
noncomputable def eSphere (a : Point) (r : ℝ) : Set Point := {p | sqDist p a = r^2}
/-- E12-1 Sattinger 2.1 smooth bounded specialization. Recalled 452 PROOF:38-42:
"Conclusion: a solution v" with equation, boundary value and sandwich.
Named literature assumption. Coefficient is the fixed 467 coefficient. 
Verbatim recalled project formulation (452 PROOF.md; not a newly audited book quote):
**E1 (bounded-domain sub/super-solution theorem).** Sattinger, *Monotone methods in nonlinear elliptic and parabolic boundary value
problems*, Indiana Univ. Math. J. 21 (1972) 979-1000, Theorem 2.1 (monotone iteration; see also Amann, SIAM Review 18 (1976) 620-709).
Hypotheses: Ω' ⊂ ℝⁿ bounded with C^{2,α} boundary; f(x,v) Hölder in x and C¹ in v on Ω̄'×[min φ, max ψ] (only the order interval is used by the iteration); boundary data g ∈ C^{2,α};
φ, ψ ∈ C^{2,α}(Ω̄') with φ ≤ ψ, -Δφ ≤ f(x,φ), -Δψ ≥ f(x,ψ) in Ω', φ ≤ g ≤ ψ on ∂Ω'. Conclusion: a solution v ∈ C^{2,α}(Ω̄') of
-Δv = f(x,v), v = g on ∂Ω', with φ ≤ v ≤ ψ.
-/
noncomputable def E1Bdd480 : Prop :=
  ∀ a : Point, ∀ r : ℝ, 0 < r → eClosedBall a r ⊆ scalarHalfSpace →
  ∀ lo hi g : Point → ℝ, CH 2 lo (eClosedBall a r) → CH 2 hi (eClosedBall a r) →
  ContDiff ℝ (∞ : WithTop ℕ∞) g →
  (∀ p ∈ eClosedBall a r, lo p ≤ hi p) →
  (∀ p ∈ eBall a r, 0 ≤ residual lo p) →
  (∀ p ∈ eBall a r, residual hi p ≤ 0) →
  (∀ p ∈ eSphere a r, lo p ≤ g p ∧ g p ≤ hi p) →
  ∃ u : Point → ℝ, CH 2 u (eClosedBall a r) ∧
    (∀ p ∈ eBall a r, residual u p = 0) ∧
    (∀ p ∈ eSphere a r, u p = g p) ∧
    (∀ p ∈ eClosedBall a r, lo p ≤ u p ∧ u p ≤ hi p)
noncomputable def lp4 {F : Type*} [NormedAddCommGroup F]
    (f : Point → F) (s : Set Point) : ℝ≥0∞ :=
  MeasureTheory.eLpNorm f 4 (MeasureTheory.volume.restrict s)
noncomputable def w24 (u : Point → ℝ) (s : Set Point) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range 3, lp4 (iteratedFDeriv ℝ j u) s
noncomputable def supNorm {F : Type*} [NormedAddCommGroup F]
    (f : Point → F) (s : Set Point) : ℝ≥0∞ := ⨆ p ∈ s, ENNReal.ofReal ‖f p‖
noncomputable def holderSemi (j : ℕ) (u : Point → ℝ) (s : Set Point) : ℝ≥0∞ :=
  ⨆ p ∈ s, ⨆ q ∈ s, ENNReal.ofReal
    (‖iteratedFDeriv ℝ j u p - iteratedFDeriv ℝ j u q‖ /
      (Real.sqrt (sqDist p q)) ^ (1/4 : ℝ))
noncomputable def chNorm (k : ℕ) (u : Point → ℝ) (s : Set Point) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range (k+1), (supNorm (iteratedFDeriv ℝ j u) s + holderSemi j u s)
/-- E12-4 source match (OCR), GT 9.11. 452 PROOF:45:
"interior W^{2,p} estimate, 1 < p < infinity". p=4; product opnorms only change C. 
Verbatim recalled project formulation (452 PROOF.md; not a newly audited book quote):
- E2a: Thm 9.11 (interior W^{2,p} estimate, 1 < p < ∞): ‖v‖_{W^{2,p}(Ω'')} ≤ C(‖v‖_{L^p(Ω')} + ‖Δv‖_{L^p(Ω')}), Ω'' ⊂⊂ Ω'.
-/
noncomputable def E2a480 : Prop :=
  ∀ a : Point, ∀ r R : ℝ, 0 < r → r < R → ∃ C : ℝ, 0 < C ∧
  ∀ u : Point → ℝ, ContDiffOn ℝ 2 u (eBall a R) →
    w24 u (eBall a r) ≤ ENNReal.ofReal C *
      (lp4 u (eBall a R) + lp4 (classicalLap u) (eBall a R))
/-- E12-3 source match (OCR), GT 7.26(ii). 452 PROOF:46:
"Sobolev/Morrey embedding". Classical specialization p=4, gamma=1/4. 
Verbatim recalled project formulation (452 PROOF.md; not a newly audited book quote):
- E2b: Thm 7.26 (Sobolev/Morrey embedding): W^{2,p} ↪ C^{1,γ}, γ = 1 - n/p, for p > n on balls.
-/
noncomputable def E2b480 : Prop :=
  ∀ a : Point, ∀ r R : ℝ, 0 < r → r < R → ∃ C : ℝ, 0 < C ∧
  ∀ u : Point → ℝ, ContDiffOn ℝ 2 u (eBall a R) → w24 u (eBall a R) < ⊤ →
    CH 1 u (eClosedBall a r) ∧
    chNorm 1 u (eClosedBall a r) ≤ ENNReal.ofReal C * w24 u (eBall a R)
/-- E12-2 source match (OCR), GT 4.6 with 4.8/(4.19). 452 PROOF:47:
"interior C^{2,alpha} estimate". C depends only on a,r,R, not u or n.
Qualitative KWE2499.E2c491 does NOT suffice for W480 S5. 
Verbatim recalled project formulation (452 PROOF.md; not a newly audited book quote):
- E2c (Schauder, used **only after** Δv is Hölder): Thm 4.6, interior C^{2,α} estimate for Δv = f ∈ C^α on concentric balls.
-/
noncomputable def E2c480 : Prop :=
  ∀ a : Point, ∀ r R : ℝ, 0 < r → r < R → ∃ C : ℝ, 0 < C ∧
  ∀ u : Point → ℝ, ContDiffOn ℝ 2 u (eBall a R) →
    CH 0 (classicalLap u) (eBall a R) → supNorm u (eBall a R) < ⊤ →
    chNorm 0 (classicalLap u) (eBall a R) < ⊤ →
    CH 2 u (eClosedBall a r) ∧ chNorm 2 u (eClosedBall a r) ≤
      ENNReal.ofReal C * (supNorm u (eBall a R) + chNorm 0 (classicalLap u) (eBall a R))
noncomputable def E1TwinProp : Prop := E1Bdd480 → E2a480 → E2b480 → E2c480 → E1Lean
noncomputable def radius (n : ℕ) : ℝ := (n:ℝ) - 1 / (n:ℝ)
noncomputable def center (n : ℕ) : Point := (0,0,(n:ℝ))
theorem radius_step (n : ℕ) (hn : 2 ≤ n) : 1 < radius (n+1) - radius n := by
  have h : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hi : 1 / ((n:ℝ)+1) < 1 / (n:ℝ) := one_div_lt_one_div_of_lt h (by linarith)
  simp only [radius, Nat.cast_add, Nat.cast_one]
  linarith
end KWEHead511
