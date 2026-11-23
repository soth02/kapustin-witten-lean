import MWLitLprimePhysicalLinearMap772
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
/-! Job mwlit-spmodefix-784-3b9402 (MW-LIT-D23-SPMODE-CORRECTED-CONTRACT-784-Written).
Statement-only elaboration of the corrected SP-MODE contract (units M2-M7, I5) at
corrected665 (k, mu, gamma) = (0, 0, 1/3), period 6, rho = y, TraceBC at y = 4.
Every `def` below is literal and sorry-free; every `theorem` is `:= by sorry`.
Nothing here is certified: this file only checks that the contracted types elaborate. -/
noncomputable section
set_option linter.unusedSectionVars false

namespace MWLitSpModeContract784
open Set Filter MeasureTheory
open scoped Topology
open KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545

/-! ## 0. M1 literal matrices (verbatim copies of 779 CONTRACT M1 defs, in this namespace;
the module name `MWLitSpModeMatrix779` is left free for the carded M1 build). -/

def Jcoord (j : Fin 3) : Matrix (Fin 24) (Fin 24) ℚ :=
  (KWXprimeU0.M 3).transpose * KWXprimeU0.M j.castSucc
def AbsAcoord : Matrix (Fin 24) (Fin 24) ℚ := KWXprimeU0.Scoord * KWXprimeU0.Acoord
def E1coord : Matrix (Fin 24) (Fin 24) ℚ :=
  (1 / 6 : ℚ) • ((4 - KWXprimeU0.A2lit) * (1 + KWXprimeU0.Alit))
def Em1coord : Matrix (Fin 24) (Fin 24) ℚ :=
  (1 / 6 : ℚ) • ((4 - KWXprimeU0.A2lit) * (1 - KWXprimeU0.Alit))
def E2coord : Matrix (Fin 24) (Fin 24) ℚ :=
  (1 / 12 : ℚ) • ((KWXprimeU0.A2lit - 1) * (2 + KWXprimeU0.Alit))
def Em2coord : Matrix (Fin 24) (Fin 24) ℚ :=
  (1 / 12 : ℚ) • ((KWXprimeU0.A2lit - 1) * (2 - KWXprimeU0.Alit))

/-- Real cast of a rational 24×24 matrix. -/
def cast24 (B : Matrix (Fin 24) (Fin 24) ℚ) : Matrix (Fin 24) (Fin 24) ℝ :=
  B.map (Rat.cast : ℚ → ℝ)

/-! ## 1. M2 MODE-ODE: uniform carrier (R2), operators, embedding, profile Hölder bound -/

/-- R2 fix: one carrier for every mode. Slot 0 = cosine coefficient, slot 1 = sine coefficient.
At n = 0 the sine slot is forced to zero by `ModeAdmissible`, not by the type. -/
abbrev ModeState : Type := Fin 2 → Fin 24 → ℝ

def xi (n : Fin 3 → ℤ) (j : Fin 3) : ℝ := (Real.pi / 3) * (n j : ℝ)
def xiL1 (n : Fin 3 → ℤ) : ℝ := ∑ j : Fin 3, |xi n j|
/-- accepted 779 item (a), unchanged. -/
def modeKernel (n : Fin 3 → ℤ) (s : Fin 3 → ℝ) : ℝ :=
  if n = 0 then 1 else 2 * Real.cos (∑ j : Fin 3, xi n j * s j)
/-- tangential phase ξ_n · x of a point (x = first three coordinates). -/
def phase (n : Fin 3 → ℤ) (p : Point) : ℝ := ∑ j : Fin 3, xi n j * p j.castSucc
/-- R4(iii): profile-lift factor, re-derived from `ModeProfileRhoBound` (CONTRACT §3.M2), not F1. -/
def modeLiftFactor (n : Fin 3 → ℤ) : ℝ := if n = 0 then 1 else 2 * (1 + 4 * xiL1 n)

def ModeAdmissible (n : Fin 3 → ℤ) (w : ℝ → ModeState) : Prop := n = 0 → ∀ y, w y 1 = 0

def slotLin (B : Matrix (Fin 24) (Fin 24) ℝ) : ModeState →ₗ[ℝ] ModeState :=
  LinearMap.pi (fun s : Fin 2 => Matrix.toLin' B ∘ₗ LinearMap.proj s)
def slotMat (B : Matrix (Fin 24) (Fin 24) ℝ) : ModeState →L[ℝ] ModeState :=
  LinearMap.toContinuousLinearMap (slotLin B)

/-- K = Σ_j ξ_j J_j (779 item (b)). -/
def Kmat (n : Fin 3 → ℤ) : Matrix (Fin 24) (Fin 24) ℝ := ∑ j : Fin 3, xi n j • cast24 (Jcoord j)
def Amode : ModeState →L[ℝ] ModeState := slotMat (cast24 KWXprimeU0.Acoord)
/-- H_pair(ξ) = [[0, -K], [K, 0]] (779 item (b)). -/
def Hmode (n : Fin 3 → ℤ) : ModeState →L[ℝ] ModeState :=
  LinearMap.toContinuousLinearMap
    (LinearMap.pi ![-(Matrix.toLin' (Kmat n) ∘ₗ LinearMap.proj 1),
      Matrix.toLin' (Kmat n) ∘ₗ LinearMap.proj 0])
def M3Tmode : ModeState →L[ℝ] ModeState := slotMat (cast24 (KWXprimeU0.M 3).transpose)
def Smode : ModeState →L[ℝ] ModeState := slotMat (cast24 KWXprimeU0.Scoord)
def AbsAmode : ModeState →L[ℝ] ModeState := slotMat (cast24 AbsAcoord)
/-- Π₊ slotwise; the sine slot is sent to 0 at n = 0 (F2 zero-mode branch). -/
def PiPlusMode (n : Fin 3 → ℤ) : ModeState →L[ℝ] ModeState :=
  LinearMap.toContinuousLinearMap
    (LinearMap.pi ![Matrix.toLin' (cast24 KWXprimeU0.PiCoord) ∘ₗ LinearMap.proj 0,
      if n = 0 then 0 else Matrix.toLin' (cast24 KWXprimeU0.PiCoord) ∘ₗ LinearMap.proj 1])
def EPlusSpace (n : Fin 3 → ℤ) : Submodule ℝ ModeState :=
  LinearMap.range (PiPlusMode n : ModeState →ₗ[ℝ] ModeState)

/-- Real paired-mode embedding U(x, y) = cos(ξ·x) w_c(y) + sin(ξ·x) w_s(y), in the input packing. -/
def embedModeProfile (n : Fin 3 → ℤ) (w : ℝ → ModeState) (p : Point) : KWFmu370.St :=
  KWXprimeU0.flat.symm (Real.cos (phase n p) • w (p 3) 0 + Real.sin (phase n p) • w (p 3) 1)

/-- 1-D profile analogue of `KWFprime255.RhoBound` (FprimeCore255.lean:15-19) on (0, 4). -/
def ModeProfileRhoBound (C : ℝ) (w : ℝ → ModeState) : Prop :=
  (∀ y ∈ Ioo (0 : ℝ) 4, ‖w y‖ ≤ C) ∧
  (∀ y ∈ Ioo (0 : ℝ) 4, ∀ y' ∈ Ioo (0 : ℝ) 4, |y - y'| ≤ y / 2 →
    ‖w y - w y'‖ ≤ C * (|y - y'| / y) ^ (1 / 3 : ℝ))

theorem mode_lift_rhoBound (n : Fin 3 → ℤ) (w : ℝ → ModeState) (C : ℝ) (hC : 0 ≤ C)
    (hw : ModeProfileRhoBound C w) :
    KWFprime255.RhoBound (modeLiftFactor n * C) (embedModeProfile n w) := by sorry

/-- R5(i): the right-hand side carries `Jop` literally (772:54, `lphysSlab` 772:299);
`Jop_apply` (772:63, J = 1 at 772:39) makes J⁻¹ the identity, so the forcing slot is `g`. -/
theorem mode_ode_iff_lphys_slab (n : Fin 3 → ℤ) (w g : ℝ → ModeState)
    (hwa : ModeAdmissible n w) (hga : ModeAdmissible n g)
    (hw : ∀ y ∈ Ioo (0 : ℝ) 4, DifferentiableAt ℝ w y) :
    (∀ y ∈ Ioo (0 : ℝ) 4, deriv w y = (y⁻¹ • Amode + Hmode n) (w y) + M3Tmode (g y)) ↔
    (∀ p ∈ KWMW268.Q0box 0,
      MWLitLprimePhysicalLinearMap772.lphysSlab (embedModeProfile n w) p =
        MWLitLprimePhysicalLinearMap772.Jop (embedModeProfile n g p)) := by sorry

/-! ## 2. M3 MODE-CONT: half-line integral equation in t = -log y (no sorry'd def) -/

def expNegAPlus (tau : ℝ) : Matrix (Fin 24) (Fin 24) ℝ :=
  Real.exp (-tau) • cast24 E1coord + Real.exp (-2 * tau) • cast24 E2coord
def expNegAMinus (tau : ℝ) : Matrix (Fin 24) (Fin 24) ℝ :=
  Real.exp tau • cast24 Em1coord + Real.exp (2 * tau) • cast24 Em2coord

/-- forcing of u_t = -A u - e^{-t} H u - g(t) (665 PROOF (2)) without the -A u term. -/
def halfLineRHS (n : Fin 3 → ℤ) (g u : ℝ → ModeState) (s : ℝ) : ModeState :=
  -(Real.exp (-s) • Hmode n (u s) + g s)

def IsHalfLineSolution (n : Fin 3 → ℤ) (T : ℝ) (g u : ℝ → ModeState) (a : ModeState) : Prop :=
  ∀ t ∈ Ici T, u t = slotMat (expNegAPlus (t - T)) a
    + (∫ s in Ioc T t, slotMat (expNegAPlus (t - s)) (halfLineRHS n g u s))
    - (∫ s in Ioi t, slotMat (expNegAMinus (t - s)) (halfLineRHS n g u s))

/-- extension by zero of a bounded continuous function on [T, ∞). -/
def extendIci (T : ℝ) (u : BoundedContinuousFunction (Ici T) ModeState) (t : ℝ) : ModeState :=
  if h : t ∈ Ici T then u ⟨t, h⟩ else 0

/-- sup-norm repair: `ModeState` carries Mathlib's Pi sup norm, where the slotwise kernels obey
‖e^{-A±τ}Π±‖ ≤ √24 e^{-|τ|}; 2√24 < 10 replaces 779's Euclidean constant 2. -/
theorem halfLine_existsUnique (n : Fin 3 → ℤ) (T : ℝ) (hT : -Real.log 4 < T)
    (hSmall : 10 * Real.exp (-T) * ‖Hmode n‖ < (1 / 2 : ℝ))
    (g : ℝ → ModeState) (hga : ModeAdmissible n g) (hg : ContinuousOn g (Ici T))
    (hgb : ∃ B : ℝ, ∀ t ∈ Ici T, ‖g t‖ ≤ B) (a : ModeState) (ha : a ∈ EPlusSpace n) :
    ∃! u : BoundedContinuousFunction (Ici T) ModeState,
      IsHalfLineSolution n T g (extendIci T u) a := by sorry

/-! ## 3. M4 MODE-GERM: domain-fixed germ space (R3) -/

/-- R3 fix: zero off (0, 4], continuous within (0, 4] at the face y = 4 (pins w 4),
homogeneous ODE on (0, 4), bounded; sine slot zero at n = 0. -/
def IsHomogeneousModeSolution (n : Fin 3 → ℤ) (w : ℝ → ModeState) : Prop :=
  ModeAdmissible n w ∧ EqOn w 0 (Ioc (0 : ℝ) 4)ᶜ ∧ ContinuousWithinAt w (Ioc (0 : ℝ) 4) 4 ∧
  (∀ y ∈ Ioo (0 : ℝ) 4, HasDerivAt w ((y⁻¹ • Amode + Hmode n) (w y)) y) ∧
  ∃ B : ℝ, ∀ y ∈ Ioo (0 : ℝ) 4, ‖w y‖ ≤ B

def GermSpace (n : Fin 3 → ℤ) : Submodule ℝ (ℝ → ModeState) :=
  Submodule.span ℝ {w | IsHomogeneousModeSolution n w}

theorem mem_germSpace_iff (n : Fin 3 → ℤ) (w : ℝ → ModeState) :
    w ∈ GermSpace n ↔ IsHomogeneousModeSolution n w := by sorry
theorem germSpace_finiteDimensional (n : Fin 3 → ℤ) : FiniteDimensional ℝ (GermSpace n) := by sorry
theorem finrank_ePlusSpace_zero : Module.finrank ℝ (EPlusSpace 0) = 12 := by sorry
theorem finrank_ePlusSpace_nonzero (n : Fin 3 → ℤ) (hn : n ≠ 0) :
    Module.finrank ℝ (EPlusSpace n) = 24 := by sorry
theorem finrank_germSpace (n : Fin 3 → ℤ) :
    Module.finrank ℝ (GermSpace n) = Module.finrank ℝ (EPlusSpace n) := by sorry
theorem finrank_germSpace_zero : Module.finrank ℝ (GermSpace 0) = 12 := by sorry
theorem finrank_germSpace_nonzero (n : Fin 3 → ℤ) (hn : n ≠ 0) :
    Module.finrank ℝ (GermSpace n) = 24 := by sorry
theorem germ_tendsto_zero_at_zero (n : Fin 3 → ℤ) (u : GermSpace n) :
    Tendsto u.1 (𝓝[Ioo (0 : ℝ) 4] 0) (𝓝 0) := by sorry

/-- flat coordinates of vplusSt (XprimeU0:401). -/
def vplusR : Fin 24 → ℝ := fun k => (KWXprimeU0.vplusQ k : ℝ)
/-- R4(i) member: (y/4)² · vplus in the cosine slot, since A vplus = 2 vplus. -/
def vplusGerm (y : ℝ) : ModeState :=
  if y ∈ Ioc (0 : ℝ) 4 then ![((y / 4) ^ 2) • vplusR, 0] else 0
/-- R4(i) false 779 test: (y/4) · vplus. -/
def vplusLinear (y : ℝ) : ModeState :=
  if y ∈ Ioc (0 : ℝ) 4 then ![(y / 4) • vplusR, 0] else 0
/-- sine-slot test at n = 0 (solves the decoupled ODE but is excluded by `ModeAdmissible`). -/
def vplusSineGerm (y : ℝ) : ModeState :=
  if y ∈ Ioc (0 : ℝ) 4 then ![0, ((y / 4) ^ 2) • vplusR] else 0

theorem vplusGerm_mem : IsHomogeneousModeSolution 0 vplusGerm := by sorry
theorem vplusLinear_not_mem : ¬ IsHomogeneousModeSolution 0 vplusLinear := by sorry
theorem vplusSineGerm_not_mem : ¬ IsHomogeneousModeSolution 0 vplusSineGerm := by sorry

/-! ## 4. M5 MODE-REG: particular solution with profile bounds; Xprime realisation -/

/-- R4(ii) fix: no `∃ C, factor * C`; the factor lives only in the ∀ C statement M2. -/
theorem extend_to_slab_and_holder (n : Fin 3 → ℤ) (g : ℝ → ModeState) (hga : ModeAdmissible n g)
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ModeProfileRhoBound C (fun y => y • g y)) :
    ∃ w : ℝ → ModeState, ModeAdmissible n w ∧
      (∀ y ∈ Ioo (0 : ℝ) 4, HasDerivAt w ((y⁻¹ • Amode + Hmode n) (w y) + M3Tmode (g y)) y) ∧
      ContinuousWithinAt w (Ioc (0 : ℝ) 4) 4 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ModeProfileRhoBound C w ∧ ModeProfileRhoBound C (fun y => y • deriv w y) := by
  sorry

theorem xprime_of_mode_profile (n : Fin 3 → ℤ) (w : ℝ → ModeState) (hwa : ModeAdmissible n w)
    (hdiff : ∀ y ∈ Ioo (0 : ℝ) 4, DifferentiableAt ℝ w y)
    (h4 : ContinuousWithinAt w (Ioc (0 : ℝ) 4) 4) (htr : PiPlusMode n (w 4) = 0)
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ModeProfileRhoBound C w ∧ ModeProfileRhoBound C (fun y => y • deriv w y)) :
    ∃ u : KWXprimeU1.Xprime,
      EqOn (KWHmu396.Tq 0 0 u.val) (embedModeProfile n w) (KWMW268.Q0box 0) := by sorry

/-! ## 5. M6 MODE-ENERGY -/

def innerMode (v w : ModeState) : ℝ := ∑ s : Fin 2, ∑ k : Fin 24, v s k * w s k
def normSqMode (v : ModeState) : ℝ := innerMode v v
def modeEnergy (v : ModeState) : ℝ := innerMode v (Smode v)

theorem hasDerivAt_modeEnergy_homogeneous (n : Fin 3 → ℤ) (w : ℝ → ModeState)
    (hw : IsHomogeneousModeSolution n w) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 4) :
    HasDerivAt (fun z => modeEnergy (w z)) ((2 / y) * innerMode (w y) (AbsAmode (w y))) y := by
  sorry
theorem modeEnergy_deriv_ge_norm_sq (v : ModeState) {y : ℝ} (hy : 0 < y) :
    (2 / y) * normSqMode v ≤ (2 / y) * innerMode v (AbsAmode v) := by sorry
theorem homogeneous_mode_unique_of_trace (n : Fin 3 → ℤ) (u : GermSpace n)
    (htrace : PiPlusMode n (u.1 4) = 0) : u = 0 := by sorry
/-- R4(i) M6 non-member: a genuine germ (inside the domain) whose trace fails. -/
theorem vplusGerm_trace_ne_zero : PiPlusMode 0 (vplusGerm 4) ≠ 0 := by sorry

/-! ## 6. M7 MODE-EVAL -/

def evalAt4 (n : Fin 3 → ℤ) : GermSpace n →ₗ[ℝ] ModeState :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : ℝ => ModeState) (4 : ℝ)) ∘ₗ (GermSpace n).subtype
def boundaryEval (n : Fin 3 → ℤ) : GermSpace n →ₗ[ℝ] EPlusSpace n :=
  LinearMap.codRestrict (EPlusSpace n)
    ((PiPlusMode n : ModeState →ₗ[ℝ] ModeState) ∘ₗ evalAt4 n)
    (fun _u => LinearMap.mem_range_self _ _)

theorem boundaryEval_injective (n : Fin 3 → ℤ) : Function.Injective (boundaryEval n) := by sorry
theorem boundaryEval_bijective (n : Fin 3 → ℤ) : Function.Bijective (boundaryEval n) := by sorry
/-- per-mode existence with TraceBC (inhomogeneous solution minus germ). -/
theorem mode_solvable (n : Fin 3 → ℤ) (g : ℝ → ModeState) (hga : ModeAdmissible n g)
    (hg : ∃ C : ℝ, 0 ≤ C ∧ ModeProfileRhoBound C (fun y => y • g y)) :
    ∃ w : ℝ → ModeState, ModeAdmissible n w ∧
      (∀ y ∈ Ioo (0 : ℝ) 4, HasDerivAt w ((y⁻¹ • Amode + Hmode n) (w y) + M3Tmode (g y)) y) ∧
      ContinuousWithinAt w (Ioc (0 : ℝ) 4) 4 ∧ PiPlusMode n (w 4) = 0 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ModeProfileRhoBound C w ∧ ModeProfileRhoBound C (fun y => y • deriv w y) := by
  sorry
/-- per-mode uniqueness at LphysPer: a mode-n Xprime element in the kernel vanishes. -/
theorem mode_injective_lphysPer (n : Fin 3 → ℤ) (w : ℝ → ModeState) (hwa : ModeAdmissible n w)
    (u : KWXprimeU1.Xprime) (hu : EqOn (KWHmu396.Tq 0 0 u.val) (embedModeProfile n w) (KWMW268.Q0box 0))
    (hker : MWLitLprimePhysicalLinearMap772.LphysPer u = 0) : u = 0 := by sorry

/-! ## 7. I5 MODE-BIJ: 775 interfaces as binders; Fprime-level bridge (R5(ii)) -/

/-- tangential cell point (s, y). -/
def cellPoint (s : Fin 3 → ℝ) (y : ℝ) : Point := fun i => if h : (i : ℕ) < 3 then s ⟨i, h⟩ else y
/-- Π_[n] on chart functions: (1/6³) ∫_{(-3,3)³} modeKernel n (x - s) h(s, y) ds (779 item (a)). -/
def modeProjFun (n : Fin 3 → ℤ) (h : Point → KWFmu370.St) (p : Point) : KWFmu370.St :=
  (1 / 216 : ℝ) • ∫ s in Set.pi Set.univ (fun _ : Fin 3 => Ioo (-3 : ℝ) 3),
    modeKernel n (fun j => p j.castSucc - s j) • h (cellPoint s (p 3))

/-- 775 I4 (775 CONTRACT:73), verbatim chart-level identity at U1a `LphysPer`. -/
def PiCommChart (PiX : (Fin 3 → ℤ) → KWXprimeU1.Xprime →ₗ[ℝ] KWXprimeU1.Xprime) : Prop :=
  ∀ n u, ∀ p ∈ KWMW268.Q0box 0,
    KWFmu387.TVq 0 KWFmu370.St (1 / 3) 0 (MWLitLprimePhysicalLinearMap772.LphysPer (PiX n u)).val p =
      modeProjFun n (KWFmu387.TVq 0 KWFmu370.St (1 / 3) 0 (MWLitLprimePhysicalLinearMap772.LphysPer u).val) p
/-- 775 I3 (775 CONTRACT:67) chart law of PiF. -/
def PiFChart (PiF : (Fin 3 → ℤ) → KWFprime255.Fprime →ₗ[ℝ] KWFprime255.Fprime) : Prop :=
  ∀ n f, ∀ p ∈ KWMW268.Q0box 0,
    KWFmu387.TVq 0 KWFmu370.St (1 / 3) 0 (PiF n f).val.val p =
      modeProjFun n (KWFmu387.TVq 0 KWFmu370.St (1 / 3) 0 f.val.val) p

/-- R5(ii) bridge: Fprime-level commutation from lprime_val, PiFChart, PiCommChart and
`FmuQ_eq_of_chart` (772:423). -/
theorem pi_comm_fprime
    (Lprime : KWXprimeU1.Xprime →ₗ[ℝ] KWFprime255.Fprime)
    (lprime_val : ∀ x, (Lprime x).val = MWLitLprimePhysicalLinearMap772.LphysPer x)
    (PiX : (Fin 3 → ℤ) → KWXprimeU1.Xprime →ₗ[ℝ] KWXprimeU1.Xprime)
    (PiF : (Fin 3 → ℤ) → KWFprime255.Fprime →ₗ[ℝ] KWFprime255.Fprime)
    (hI3 : PiFChart PiF) (hI4 : PiCommChart PiX) :
    ∀ n u, Lprime (PiX n u) = PiF n (Lprime u) := by sorry

/-- Lprime restricted to the mode-n subspaces, given the commutation. -/
def LprimeMode (Lprime : KWXprimeU1.Xprime →ₗ[ℝ] KWFprime255.Fprime)
    (PiX : (Fin 3 → ℤ) → KWXprimeU1.Xprime →ₗ[ℝ] KWXprimeU1.Xprime)
    (PiF : (Fin 3 → ℤ) → KWFprime255.Fprime →ₗ[ℝ] KWFprime255.Fprime)
    (hcomm : ∀ n u, Lprime (PiX n u) = PiF n (Lprime u)) (n : Fin 3 → ℤ) :
    LinearMap.range (PiX n) →ₗ[ℝ] LinearMap.range (PiF n) :=
  Lprime.restrict (p := LinearMap.range (PiX n)) (q := LinearMap.range (PiF n)) (fun x hx => by
    obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hx
    exact LinearMap.mem_range.mpr ⟨Lprime y, by rw [← hy, hcomm n y]⟩)

theorem hMODE (Lprime : KWXprimeU1.Xprime →ₗ[ℝ] KWFprime255.Fprime)
    (lprime_val : ∀ x, (Lprime x).val = MWLitLprimePhysicalLinearMap772.LphysPer x)
    (PiX : (Fin 3 → ℤ) → KWXprimeU1.Xprime →ₗ[ℝ] KWXprimeU1.Xprime)
    (PiF : (Fin 3 → ℤ) → KWFprime255.Fprime →ₗ[ℝ] KWFprime255.Fprime)
    (hI2 : ∀ n u, EqOn (KWHmu396.Tq 0 0 (PiX n u).val) (modeProjFun n (KWHmu396.Tq 0 0 u.val))
      (KWMW268.Q0box 0))
    (hI3 : PiFChart PiF) (hI4 : PiCommChart PiX)
    (hcomm : ∀ n u, Lprime (PiX n u) = PiF n (Lprime u)) (n : Fin 3 → ℤ) :
    Function.Bijective (LprimeMode Lprime PiX PiF hcomm n) := by sorry

end MWLitSpModeContract784
