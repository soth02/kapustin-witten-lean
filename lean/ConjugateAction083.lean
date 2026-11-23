/-
Packet 083, lane A -- THE CONJUGATE ACTION.

Three statements, no added hypothesis, no `sorry`, no new axiom:

1. `conj_action083` : conjugating the accepted positive reconstruction `Xi066 θ` by the
   fibre conjugation `C083` produces exactly the frozen literal opposite action
   `XiMinus083 θ` -- the SAME physical finite rotation `Uc066 θ`, with the scalar phase
   reversed.  It is NOT `Xi066 (-θ)`.
2. `complexAt_tau083` : reversing the imaginary slice correction (`tau083`) conjugates the
   complexified actual trace at EVERY spatial point.  No core hypothesis is used: the only
   input is real-linearity of `sliceCoefficient` in the correction.
3. `modeMinus_iff_tau_modeOne083` : the frozen opposite-winding mode law for `p` at radius
   `r` is EQUIVALENT to the accepted positive mode law for `tau083 p` at the SAME radius `r`,
   over the same set of directions (all upper-sphere directions, pole included; no support
   restriction is added on either side).

Mathematical content.  `Uc066 θ` is the complexification of the REAL rotation `U065 θ`, so it
commutes with conjugation (`re066 (C083 X) = re066 X`, `im066 (C083 X) = -im066 X`, and
`U065 θ` is real-linear, in particular odd).  The phase conjugates to the opposite phase,
`star (Phase066 θ) = Phase066 (-θ)`.  Hence
  `C083 (Xi066 θ (C083 X)) i = star (Uc066 θ (C083 X) i) * star (Phase066 θ)
                             = Uc066 θ X i * Phase066 (-θ) = XiMinus083 θ X i`.
`ExpU066` is rewritten to `Uc066` FIRST, through the accepted `Xi066_eq_finite066`
(`ExpComparison066`); no power series is touched here.

DISCRIMINATING CONTROL (predicted BEFORE the first build, proved below as
`control_xiMinus_slot0_083` / `control_xi_neg_slot0_083`).  On the accepted 081 basis fixture
`e21` (slot 21 -- an ACTIVE row of the literal generator, row 0 reads column 21 with sign +1),
at `θ = π/2` and slot `0`:
  * intended `XiMinus083 (π/2) e21 0 = -Complex.I`   (sin(π/2) = 1, phase e^{-iπ/2} = -I)
  * WRONG alternative `Xi066 (-(π/2)) e21 0 = +Complex.I` (sin(-π/2) = -1, phase -I)
so the two candidate "opposite" actions are distinguished on this vector.  These two are
finite-fibre CONTROLS on a single explicit vector, not admitted-field theorems.
-/
import OppositeData083
import ExpComparison066
import CoreFixedRadiusLinear

set_option autoImplicit false

noncomputable section
set_option maxHeartbeats 1600000

namespace KWConjAction083

open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070
open scoped ContDiff

/-! ## 0. The accepted real generator and rotation are odd. -/

/-- The literal sparse generator is odd (one of the 24 rows at a time; every inactive row is
the trivial `0 = -0`). -/
theorem J065_neg083 (x : Fin 24 → ℝ) :
    KWPole065.J065 (fun j => -(x j)) = fun j => -(KWPole065.J065 x j) := by
  funext i
  fin_cases i <;> first | rfl | exact neg_zero.symm

/-- The accepted FINITE rotation `U065 φ` is odd -- the Rodrigues combination of an odd map. -/
theorem U065_neg083 (φ : ℝ) (x : Fin 24 → ℝ) :
    KWPole065.U065 φ (fun j => -(x j)) = fun j => -(KWPole065.U065 φ x j) := by
  funext i
  simp only [KWPole065.U065, J065_neg083]
  ring

/-! ## 1. Fibre conjugation. -/

theorem C083_C083 (Y : Fin 24 → ℂ) : KWOpposite083.C083 (KWOpposite083.C083 Y) = Y := by
  funext i
  simp [KWOpposite083.C083]

theorem C083_inj083 {Y Z : Fin 24 → ℂ}
    (h : KWOpposite083.C083 Y = KWOpposite083.C083 Z) : Y = Z := by
  rw [← C083_C083 Y, h, C083_C083]

theorem re066_C083 (X : Fin 24 → ℂ) :
    KWPole066.re066 (KWOpposite083.C083 X) = KWPole066.re066 X := by
  funext i
  simp [KWPole066.re066, KWOpposite083.C083]

theorem im066_C083 (X : Fin 24 → ℂ) :
    KWPole066.im066 (KWOpposite083.C083 X) = fun i => -(KWPole066.im066 X i) := by
  funext i
  simp [KWPole066.im066, KWOpposite083.C083]

/-- **The complexified finite rotation commutes with conjugation**, because it is the
complexification of a REAL matrix. -/
theorem C083_Uc066_C083 (θ : ℝ) (X : Fin 24 → ℂ) :
    KWOpposite083.C083 (KWPole066.Uc066 θ (KWOpposite083.C083 X)) = KWPole066.Uc066 θ X := by
  have h : KWPole066.Uc066 θ (KWOpposite083.C083 X)
      = KWPole066.complexify066 (KWPole065.U065 θ (KWPole066.re066 X))
          (fun k => -(KWPole065.U065 θ (KWPole066.im066 X) k)) := by
    simp only [KWPole066.Uc066, re066_C083, im066_C083, U065_neg083]
  funext i
  rw [h]
  simp only [KWOpposite083.C083, KWPole066.Uc066, KWPole066.complexify066]
  apply Complex.ext <;> simp

/-- The scalar phase conjugates to the OPPOSITE phase. -/
theorem star_Phase066_083 (θ : ℝ) :
    star (KWPole066.Phase066 θ) = KWPole066.Phase066 (-θ) := by
  rw [KWPole066.Phase066_eq066 θ, KWPole066.Phase066_eq066 (-θ)]
  apply Complex.ext <;> simp

/-! ## 2. Required statement 1: the conjugate action. -/

/-- **REQUIRED 1.**  Conjugating the accepted positive reconstruction gives the frozen literal
opposite action: the same finite rotation `Uc066 θ`, the reversed phase. -/
theorem conj_action083 (θ : ℝ) (X : Fin 24 → ℂ) :
    KWOpposite083.C083 (KWPole066.Xi066 θ (KWOpposite083.C083 X))
      = KWOpposite083.XiMinus083 θ X := by
  have hU := C083_Uc066_C083 θ X
  have key : ∀ i : Fin 24, star (KWPole066.Xi066 θ (KWOpposite083.C083 X) i)
      = KWPole066.Uc066 θ X i * KWPole066.Phase066 (-θ) := by
    intro i
    rw [KWPole066.Xi066_eq_finite066]
    show star (KWPole066.Uc066 θ (KWOpposite083.C083 X) i * KWPole066.Phase066 θ) = _
    have hUi : star (KWPole066.Uc066 θ (KWOpposite083.C083 X) i) = KWPole066.Uc066 θ X i :=
      congrFun hU i
    rw [star_mul', hUi, star_Phase066_083]
  funext i
  exact key i

/-- The transported form of statement 1 used by the mode equivalence. -/
theorem Xi066_C083_083 (θ : ℝ) (X : Fin 24 → ℂ) :
    KWPole066.Xi066 θ (KWOpposite083.C083 X) = KWOpposite083.C083 (KWOpposite083.XiMinus083 θ X) := by
  rw [← conj_action083 θ X, C083_C083]

/-! ## 3. Required statement 2: `tau083` conjugates the complexified trace. -/

theorem sliceCoefficient_neg083 (v : SliceCorrection) (q : SpatialPoint) (s : Slot) :
    sliceCoefficient (-v) q s = -sliceCoefficient v q s := by
  have h := KWAngularCoreLinear.sliceCoefficient_smul (-1 : ℝ) v q s
  rw [neg_one_smul] at h
  rw [h, neg_one_mul]

/-- **REQUIRED 2.**  At EVERY spatial point (no core, support or mode hypothesis), reversing
the imaginary slice correction conjugates the complexified actual trace. -/
theorem complexAt_tau083 (p : KWOpposite083.Pair083) (z : SpatialPoint) :
    KWActual070.complexAt070 (KWOpposite083.tau083 p).1 (KWOpposite083.tau083 p).2 z
      = KWOpposite083.C083 (KWActual070.complexAt070 p.1 p.2 z) := by
  have h1 : (KWOpposite083.tau083 p).1 = p.1 := rfl
  have h2 : (KWOpposite083.tau083 p).2 = -p.2 := rfl
  rw [h1, h2]
  funext j
  simp only [KWActual070.complexAt070, KWOpposite083.C083, sliceCoefficient_neg083]
  apply Complex.ext <;> simp

/-- The same statement on the fixed-radius angular trace. -/
theorem X070_tau083 (p : KWOpposite083.Pair083) (r : ℝ) (n : SpatialPoint) :
    KWActual070.X070 (KWOpposite083.tau083 p).1 (KWOpposite083.tau083 p).2 r n
      = KWOpposite083.C083 (KWActual070.X070 p.1 p.2 r n) :=
  complexAt_tau083 p (fun i => r * n i)

/-! ## 4. Required statement 3: the mode equivalence at the SAME radius. -/

/-- **REQUIRED 3.**  The frozen opposite-winding mode law for `p` at radius `r` is exactly the
accepted positive mode law for `tau083 p` at the SAME radius `r`.  Both sides quantify over the
identical set of directions (every unit vector with positive height, pole included). -/
theorem modeMinus_iff_tau_modeOne083 (p : KWOpposite083.Pair083) (r : ℝ) :
    KWOpposite083.ModeMinus083 p r
      ↔ KWActual070.ModeOneTrace070 (KWOpposite083.tau083 p).1 (KWOpposite083.tau083 p).2 r := by
  constructor
  · intro h n hn hpos θ
    rw [X070_tau083, X070_tau083, h n hn hpos θ, Xi066_C083_083]
  · intro h n hn hpos θ
    have hh := h n hn hpos θ
    rw [X070_tau083, X070_tau083, Xi066_C083_083] at hh
    exact C083_inj083 hh

/-! ## 5. Finite-fibre CONTROLS (single explicit vector; not admitted-field theorems).

`e21083` is the accepted 081 fixture: the basis vector at slot 21, which row 0 of the literal
generator reads with sign `+1`.  The two controls below realise the predicted values stated in
the header comment and separate `XiMinus083 θ` from `Xi066 (-θ)`. -/

/-- The basis vector at the ACTIVE slot 21 (accepted 081 fixture `e21081`). -/
noncomputable def e21083 : Fin 24 → ℂ := fun i => if i = 21 then 1 else 0

theorem jc_e21_row0_083 : KWPole066.Jc066 e21083 0 = 1 := by
  simp [KWPole066.Jc066_row066, KWPole066.jcSign066, KWPole066.jcIdx066, e21083]

theorem jcjc_e21_row0_083 : KWPole066.Jc066 (KWPole066.Jc066 e21083) 0 = 0 := by
  simp [KWPole066.Jc066_row066, KWPole066.jcSign066, KWPole066.jcIdx066, e21083]

theorem e21_slot0_083 : e21083 0 = 0 := by
  simp [e21083]

theorem uc_e21_row0_083 (φ : ℝ) : KWPole066.Uc066 φ e21083 0 = (Real.sin φ : ℂ) := by
  rw [KWProjectionAction081.uc_row081, jc_e21_row0_083, jcjc_e21_row0_083, e21_slot0_083]
  ring

/-- CONTROL (predicted before the build): the intended literal opposite action sends `e21` to a
vector whose slot-0 component is `-I`. -/
theorem control_xiMinus_slot0_083 :
    KWOpposite083.XiMinus083 (Real.pi / 2) e21083 0 = -Complex.I := by
  show KWPole066.Uc066 (Real.pi / 2) e21083 0 * KWPole066.Phase066 (-(Real.pi / 2)) = -Complex.I
  rw [uc_e21_row0_083, KWPole066.Phase066_eq066]
  simp [Real.sin_pi_div_two, Real.cos_pi_div_two]

/-- CONTROL (predicted before the build): the WRONG candidate `Xi066 (-θ)` gives `+I` on the same
vector at the same angle, so the two actions are genuinely different. -/
theorem control_xi_neg_slot0_083 :
    KWPole066.Xi066 (-(Real.pi / 2)) e21083 0 = Complex.I := by
  rw [KWPole066.Xi066_eq_finite066]
  show KWPole066.Uc066 (-(Real.pi / 2)) e21083 0 * KWPole066.Phase066 (-(Real.pi / 2)) = Complex.I
  rw [uc_e21_row0_083, KWPole066.Phase066_eq066]
  simp [Real.sin_pi_div_two, Real.cos_pi_div_two]

theorem control_actions_differ_083 :
    KWOpposite083.XiMinus083 (Real.pi / 2) e21083 ≠ KWPole066.Xi066 (-(Real.pi / 2)) e21083 := by
  intro hcon
  have h0 := congrFun hcon 0
  rw [control_xiMinus_slot0_083, control_xi_neg_slot0_083] at h0
  have : (2 : ℂ) * Complex.I = 0 := by linear_combination -h0
  simp at this

end KWConjAction083

#print axioms KWConjAction083.conj_action083
#print axioms KWConjAction083.complexAt_tau083
#print axioms KWConjAction083.modeMinus_iff_tau_modeOne083
#print axioms KWConjAction083.control_xiMinus_slot0_083
#print axioms KWConjAction083.control_xi_neg_slot0_083
#print axioms KWConjAction083.control_actions_differ_083
