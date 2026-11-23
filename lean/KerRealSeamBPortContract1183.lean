import KerRealPlanarDbarAssembly1179
import KerRealEvenSixRawRows1174

/-!
# J10 seam (b) Lean-port contract (1183): compiled statement skeleton

Statements only. Every unit `Uxx : Uxx_stmt` is `:= by sorry`; this module is NOT a supplier.
Port target: accepted Written 1174 PROOF sections 0-4 (kerreal-j10section-1174-80e74f, sha256 94be659a...).

* Literal carriers: `KWJoinObjects796.phi`, `co 2 k`, `pair`, `decode (proj 2 f)`, `KWE3HExt146.Hpt`,
  `spatialH`, `spatialMeasure`, `spatialCoordDeriv`, and the 1174 Lean raw rows 15/18
  (`KerRealEvenSixRawRows1174.residualsEven6 d f z 9` / `10`, verbatim in `Rows1518`).
* The new definitions below are plain spellings (abbreviations) of 1174 PROOF objects; none carries a premise.
* Seam (a) facts enter only as the NAMED hypothesis Props `Bound1172i`, `Fibre1172ii`, `Hardy1172`.
* `seamB_composition1183` derives the 1174 (i) section clause and (ii) `PairSmooth (phi f)` from the unit
  statements (as binders) and the accepted `dbar_weak_solution_contDiff1179`; it has no sorry of its own.
* `bound1172i_zero`, `fibre1172ii_zero`, `hardy1172_zero`: kernel witnesses that the named hypotheses are
  satisfiable (at the zero field), so they are not contradictory premises.
-/

set_option autoImplicit false

namespace KerRealSeamBPort1183

open MeasureTheory Set
open KWSequential713 KWJoinObjects796 KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure
open KWE3HExt146 KWTargetApproximation

/-! ## Plain spellings of the 1174 PROOF objects (no premise) -/

/-- 1174 PROOF (0.2): `R(q,y) = ∫_0^y D(q,s) ds`, `D = co 2 3 f`; Mathlib's totalized interval integral. -/
noncomputable def primR (f : Field) (y : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, co 2 3 f (![q 0, q 1, s] : SpatialPoint)

/-- 1174 PROOF (0.2): `I(q,y) = ∫_0^y Cc(q,s) ds`, `Cc = co 2 2 f`. -/
noncomputable def primI (f : Field) (y : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..y, co 2 2 f (![q 0, q 1, s] : SpatialPoint)

/-- 1174 PROOF Step 1: `R_ε(q,y) = ∫_ε^y D(q,s) ds`. -/
noncomputable def truncR (f : Field) (ε y : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  ∫ s in ε..y, co 2 3 f (![q 0, q 1, s] : SpatialPoint)

/-- 1174 PROOF Step 1: `I_ε(q,y) = ∫_ε^y Cc(q,s) ds`. -/
noncomputable def truncI (f : Field) (ε y : ℝ) (q : Fin 2 → ℝ) : ℝ :=
  ∫ s in ε..y, co 2 2 f (![q 0, q 1, s] : SpatialPoint)

/-- `∂_x φ` on `ℝ² = Fin 2 → ℝ` (q = (x, w)). -/
noncomputable def dX (φ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℝ := fderiv ℝ φ q (Pi.single 0 1)

/-- `∂_w φ` on `ℝ² = Fin 2 → ℝ`. -/
noncomputable def dW (φ : (Fin 2 → ℝ) → ℝ) (q : Fin 2 → ℝ) : ℝ := fderiv ℝ φ q (Pi.single 1 1)

/-- The `ℝ² = ℂ` identification `ζ = x + i w ↦ ![x, w]`. -/
noncomputable def toR2 (w : ℂ) : Fin 2 → ℝ := ![w.re, w.im]

/-- 1174 PROOF §3: `U = I − i R`, transported to `ℂ` (abstract in `P = R`, `Q = I`). -/
noncomputable def cplxU (P Q : (Fin 2 → ℝ) → ℝ) (w : ℂ) : ℂ :=
  (Q (toR2 w) : ℂ) - Complex.I * (P (toR2 w) : ℂ)

/-- 1174 PROOF §3: `g1 = (A + i B)/2`, transported to `ℂ` (abstract in `a = A(·,y1)`, `b = B(·,y1)`). -/
noncomputable def cplxG (a b : (Fin 2 → ℝ) → ℝ) (w : ℂ) : ℂ :=
  ((a (toR2 w) : ℂ) + Complex.I * (b (toR2 w) : ℂ)) / 2

/-- Rows 15 and 18 at `z`, verbatim the `r15`, `r18` lets of `KerRealEvenSixRawRows1174.residualsEven6`
(entries 9 and 10): `−B_y + Cc_w − D_x = 0` and `A_y − Cc_x − D_w = 0`, totalized `spatialCoordDeriv`. -/
def Rows1518 (f : Field) (z : SpatialPoint) : Prop :=
  (-spatialCoordDeriv (co 2 1 f) z 2 + spatialCoordDeriv (co 2 2 f) z 1 -
      spatialCoordDeriv (co 2 3 f) z 0 = 0) ∧
  (spatialCoordDeriv (co 2 0 f) z 2 - spatialCoordDeriv (co 2 2 f) z 0 -
      spatialCoordDeriv (co 2 3 f) z 1 = 0)

/-- 1174 PROOF (2.1) against one real test `φ`, abstract in `(P, Q, a, b) = (R, I, A, B)(·, y)`:
`∫ P ∂_wφ + Q ∂_xφ = −∫ a φ` and `∫ Q ∂_wφ − P ∂_xφ = −∫ b φ` (volume on `Fin 2 → ℝ`). -/
def WeakAt (P Q a b φ : (Fin 2 → ℝ) → ℝ) : Prop :=
  (∫ q, (P q * dW φ q + Q q * dX φ q)) = -∫ q, a q * φ q ∧
  (∫ q, (Q q * dW φ q - P q * dX φ q)) = -∫ q, b q * φ q

/-! ## Named seam (a) hypotheses (hypothesis-first; future suppliers in CONTRACT.md) -/

/-- Pointwise weakening of accepted Written 1172 (i): `K = C*(d,hs) · Hd(f)` and `|co 2 k f| ≤ ‖v‖`. -/
def Bound1172i (f : Field) : Prop :=
  ∃ K : ℝ, ∀ z : SpatialPoint, 0 < z 2 → ∀ k : ℕ, k < 6 → |co 2 k f z| ≤ K / Real.sqrt (z 2)

/-- The integrability clause of accepted Written 1172 (ii), verbatim (the bound clause is not used). -/
def Fibre1172ii (f : Field) : Prop :=
  ∀ q : Fin 2 → ℝ, ∀ y : ℝ, 0 < y →
    IntervalIntegrable
      (fun s => pair (co 2 3 f (![q 0, q 1, s] : SpatialPoint)) (co 2 2 f (![q 0, q 1, s] : SpatialPoint)))
      volume 0 y

/-- The `Hd(f) < ∞` clause of accepted Written 1172 (i): `∫_H Σ_{k<6} (co 2 k f)² / (z 2)² < ∞`. -/
def Hardy1172 (f : Field) : Prop :=
  Integrable (fun z : SpatialPoint => (∑ k ∈ Finset.range 6, (co 2 k f z) ^ 2) / (z 2) ^ 2) spatialMeasure

/-! ## Unit statements -/

/-- U0 (1174 PROOF (0.2)): the literal section is `pair R I`. -/
def U0_stmt : Prop :=
  ∀ f : Field, Fibre1172ii f → ∀ (q : Fin 2 → ℝ) (y : ℝ), 0 < y →
    phi f (![q 0, q 1, y] : SpatialPoint) = pair (primR f y q) (primI f y q)

/-- U1a (1174 PROOF (0.1) in Lean): `hker` gives rows 15/18 on `H` (via `hpt_eq_zero_iff_residualsEven6`). -/
def U1a_stmt : Prop :=
  ∀ (d : Data) (f : Field), (∀ z ∈ spatialH, Hpt d (decode (proj 2 f)) z = 0) →
    ∀ z ∈ spatialH, Rows1518 f z

/-- U1b (Prop 2 Step 1): truncated primitives are C^∞ in `q`, derivative under the integral. -/
def U1b_stmt : Prop :=
  ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → ∀ ε y : ℝ, 0 < ε → ε ≤ y →
    ContDiff ℝ (↑(⊤ : ℕ∞)) (truncR f ε y) ∧ ContDiff ℝ (↑(⊤ : ℕ∞)) (truncI f ε y) ∧
    ∀ (q : Fin 2 → ℝ) (j : Fin 2),
      fderiv ℝ (truncR f ε y) q (Pi.single j 1) =
          ∫ s in ε..y, spatialCoordDeriv (co 2 3 f) (![q 0, q 1, s] : SpatialPoint) (Fin.castSucc j) ∧
      fderiv ℝ (truncI f ε y) q (Pi.single j 1) =
          ∫ s in ε..y, spatialCoordDeriv (co 2 2 f) (![q 0, q 1, s] : SpatialPoint) (Fin.castSucc j)

/-- U1c (Prop 2 Step 2): the pointwise identities (2.2). -/
def U1c_stmt : Prop :=
  ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → (∀ z ∈ spatialH, Rows1518 f z) →
    ∀ ε y : ℝ, 0 < ε → ε ≤ y → ∀ q : Fin 2 → ℝ,
      dW (truncR f ε y) q + dX (truncI f ε y) q =
          co 2 0 f (![q 0, q 1, y] : SpatialPoint) - co 2 0 f (![q 0, q 1, ε] : SpatialPoint) ∧
      dW (truncI f ε y) q - dX (truncR f ε y) q =
          co 2 1 f (![q 0, q 1, y] : SpatialPoint) - co 2 1 f (![q 0, q 1, ε] : SpatialPoint)

/-- U1d (Prop 2 Step 3, the epsilon form): weak form of (2.2) at fixed `ε`, real tests on `ℝ²`. -/
def U1d_stmt : Prop :=
  ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → (∀ z ∈ spatialH, Rows1518 f z) →
    ∀ ε y : ℝ, 0 < ε → ε ≤ y → ∀ φ : (Fin 2 → ℝ) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      WeakAt (truncR f ε y) (truncI f ε y)
        (fun q => co 2 0 f (![q 0, q 1, y] : SpatialPoint) - co 2 0 f (![q 0, q 1, ε] : SpatialPoint))
        (fun q => co 2 1 f (![q 0, q 1, y] : SpatialPoint) - co 2 1 f (![q 0, q 1, ε] : SpatialPoint)) φ

/-- U1e (Prop 2 Step 4, `ε → 0`): (2.1) at every `y > 0`, from the epsilon form and the seam (a) hypotheses. -/
def U1e_stmt : Prop :=
  ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → Bound1172i f → Fibre1172ii f → Hardy1172 f →
    (∀ ε y : ℝ, 0 < ε → ε ≤ y → ∀ φ : (Fin 2 → ℝ) → ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      WeakAt (truncR f ε y) (truncI f ε y)
        (fun q => co 2 0 f (![q 0, q 1, y] : SpatialPoint) - co 2 0 f (![q 0, q 1, ε] : SpatialPoint))
        (fun q => co 2 1 f (![q 0, q 1, y] : SpatialPoint) - co 2 1 f (![q 0, q 1, ε] : SpatialPoint)) φ) →
    ∀ y : ℝ, 0 < y → ∀ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      WeakAt (primR f y) (primI f y)
        (fun q => co 2 0 f (![q 0, q 1, y] : SpatialPoint))
        (fun q => co 2 1 f (![q 0, q 1, y] : SpatialPoint)) φ

/-- U2 (Lemma 3): continuity of the literal section components. -/
def U2_stmt : Prop :=
  ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → Bound1172i f → Fibre1172ii f →
    ∀ y : ℝ, 0 < y → Continuous (primR f y) ∧ Continuous (primI f y)

/-- U3 (real-to-complex test step, `ℝ² = ℂ`): (2.1) for all real tests gives continuity of `U` and the
complex-test hypothesis `hweak` of `dbar_weak_solution_contDiff1179`, verbatim. Pure analysis. -/
def U3_stmt : Prop :=
  ∀ P Q a b : (Fin 2 → ℝ) → ℝ, Continuous P → Continuous Q → Continuous a → Continuous b →
    (∀ φ : (Fin 2 → ℝ) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ → WeakAt P Q a b φ) →
    Continuous (cplxU P Q) ∧
    ∀ φ : ℂ → ℂ, ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
      ∫ w : ℂ, cplxU P Q w * ((fderiv ℝ φ w 1 + Complex.I * fderiv ℝ φ w Complex.I) / 2) =
        -∫ w : ℂ, cplxG a b w * φ w

/-- U4a (`hg` of the instantiation): the height-`y` slice data are C^∞ on `ℝ²`, and so is `g1`. -/
def U4a_stmt : Prop :=
  ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → ∀ y : ℝ, 0 < y →
    (∀ k : ℕ, ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q : Fin 2 → ℝ => co 2 k f (![q 0, q 1, y] : SpatialPoint))) ∧
    ContDiff ℝ (↑(⊤ : ℕ∞))
      (cplxG (fun q => co 2 0 f (![q 0, q 1, y] : SpatialPoint))
        (fun q => co 2 1 f (![q 0, q 1, y] : SpatialPoint)))

/-- U4b (back-transfer `ℂ → ℝ²`): smoothness of `U = Q − iP` on `ℂ` gives smoothness of `q ↦ pair (P q) (Q q)`. -/
def U4b_stmt : Prop :=
  ∀ P Q : (Fin 2 → ℝ) → ℝ, ContDiff ℝ (↑(⊤ : ℕ∞)) (cplxU P Q) →
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q : Fin 2 → ℝ => pair (P q) (Q q))

/-- U5 (Lemma 1, direction ⇐): a C^∞ section at one height `y1 > 0` gives `PairSmooth (phi f)`. -/
def U5_stmt : Prop :=
  ∀ f : Field, ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH → Fibre1172ii f → ∀ y1 : ℝ, 0 < y1 →
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q : Fin 2 → ℝ => phi f (![q 0, q 1, y1] : SpatialPoint)) →
    PairSmooth (phi f)

/-! ## The unit statements, compiled (`sorry`: these are the contract's open leaves) -/

theorem U0 : U0_stmt := by sorry
theorem U1a : U1a_stmt := by sorry
theorem U1b : U1b_stmt := by sorry
theorem U1c : U1c_stmt := by sorry
theorem U1d : U1d_stmt := by sorry
theorem U1e : U1e_stmt := by sorry
theorem U2 : U2_stmt := by sorry
theorem U3 : U3_stmt := by sorry
theorem U4a : U4a_stmt := by sorry
theorem U4b : U4b_stmt := by sorry
theorem U5 : U5_stmt := by sorry

/-! ## Composition check (hypothesis-first; no sorry) -/

/-- The 1174 Written theorem's clauses (i) (section smoothness at every `y1 > 0`; the sup bound is not ported
here) and (ii) `PairSmooth (phi f)`, from the units, the named seam (a) hypotheses and the accepted Lean
Proposition 5. `hd`, `hs`, `hE` of the 1174 telescope enter only through the seam (a) suppliers. -/
theorem seamB_composition1183
    (u0 : U0_stmt) (u1a : U1a_stmt) (u1d : U1d_stmt) (u1e : U1e_stmt) (u2 : U2_stmt)
    (u3 : U3_stmt) (u4a : U4a_stmt) (u4b : U4b_stmt) (u5 : U5_stmt)
    (d : Data) (f : Field) (hf : ContDiffOn ℝ (↑(⊤ : ℕ∞)) f spatialH)
    (hker : ∀ z ∈ spatialH, Hpt d (decode (proj 2 f)) z = 0)
    (hB : Bound1172i f) (hF : Fibre1172ii f) (hH : Hardy1172 f) :
    (∀ y1 : ℝ, 0 < y1 →
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q : Fin 2 → ℝ => phi f (![q 0, q 1, y1] : SpatialPoint))) ∧
    PairSmooth (phi f) := by
  have hsec : ∀ y1 : ℝ, 0 < y1 →
      ContDiff ℝ (↑(⊤ : ℕ∞)) (fun q : Fin 2 → ℝ => phi f (![q 0, q 1, y1] : SpatialPoint)) := by
    intro y1 hy1
    have hrows := u1a d f hker
    have hweps := u1d f hf hrows
    have hweak := u1e f hf hB hF hH hweps y1 hy1
    obtain ⟨hcR, hcI⟩ := u2 f hf hB hF y1 hy1
    obtain ⟨hco, hg⟩ := u4a f hf y1 hy1
    obtain ⟨hUc, hUw⟩ :=
      u3 (primR f y1) (primI f y1) (fun q => co 2 0 f (![q 0, q 1, y1] : SpatialPoint))
        (fun q => co 2 1 f (![q 0, q 1, y1] : SpatialPoint)) hcR hcI (hco 0).continuous
        (hco 1).continuous hweak
    have hU := KerRealPlanarDbarAssembly1179.dbar_weak_solution_contDiff1179 _ _ hUc hg hUw
    have hpair := u4b _ _ hU
    have heq : (fun q : Fin 2 → ℝ => phi f (![q 0, q 1, y1] : SpatialPoint)) =
        fun q => pair (primR f y1 q) (primI f y1 q) := funext fun q => u0 f hF q y1 hy1
    rw [heq]
    exact hpair
  exact ⟨hsec, u5 f hf hF 1 one_pos (hsec 1 one_pos)⟩

/-! ## Satisfiability of the named hypotheses (kernel; zero field) -/

theorem co_zero (k : ℕ) (z : SpatialPoint) : co 2 k (0 : Field) z = 0 := by
  simp [co]

theorem bound1172i_zero : Bound1172i (0 : Field) :=
  ⟨0, fun z _ k _ => by simp [co_zero]⟩

theorem fibre1172ii_zero : Fibre1172ii (0 : Field) := by
  intro q y _
  simp only [co_zero]
  exact intervalIntegrable_const

theorem hardy1172_zero : Hardy1172 (0 : Field) := by
  simp [Hardy1172, co_zero]

end KerRealSeamBPort1183
