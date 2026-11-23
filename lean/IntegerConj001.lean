/-
Branch job `integer-conjugation-001` (scout-2), independent of the mainline packet.

ALL-INTEGER CONJUGATION ON THE ACTUAL CORE.

Everything here is proved from the literal accepted definitions
`KWInteger084.Xi084 / P084 / pairProj084 / Mode084`, `KWOpposite083.tau083 / C083`
and `KWEnergy085.E085`.  The only parameters are `m : ℤ`, the original actual pair
`p`, its original core proof `hp`, the positive radius `r`, `hr` and (for the
conditional projector clause) an explicit orbit-integrability hypothesis.

NOT claimed: positivity of any energy, an inverse, KW existence, or any statement
about a profile sum.  This module transports SIGNS between `m` and `-m`; it does
not produce one.
-/
import IntegerFinal084
import ConjugateEnergy083
import EnergyData085

set_option autoImplicit false

namespace KWIntConj001

open MeasureTheory
open KWA3StaticSlices KWA3SliceCore KWCSliceJets KWRegularityImports KWStaticKWAlgebra
open KWActual070 KWInteger084
open scoped ContDiff

/-! ## 0. The general action conjugation at EVERY integer winding.

The accepted 083 statement `conj_action083` is the `m = 1` case: the finite frame
rotation `Uc066 θ` keeps the SAME angle and only the scalar phase changes sign.
-/

/-- **CLAUSE 0 (general action conjugation).**  For every integer `m`, every real
angle and all 24 slots. -/
theorem xi084_conj001 (m : ℤ) (θ : ℝ) (X : Fin 24 → ℂ) :
    Xi084 m θ (KWOpposite083.C083 X) = KWOpposite083.C083 (Xi084 (-m) θ X) := by
  have hU : ∀ i : Fin 24, KWPole066.Uc066 θ (KWOpposite083.C083 X) i
      = star (KWPole066.Uc066 θ X i) := by
    intro i
    have h : star (KWPole066.Uc066 θ (KWOpposite083.C083 X) i)
        = KWPole066.Uc066 θ X i := congrFun (KWConjAction083.C083_Uc066_C083 θ X) i
    rw [← h, star_star]
  have hcast : (((-m : ℤ) : ℝ) * θ) = -((m : ℝ) * θ) := by push_cast; ring
  funext i
  show KWPole066.Uc066 θ (KWOpposite083.C083 X) i * KWPole066.Phase066 ((m : ℝ) * θ)
      = star (KWPole066.Uc066 θ X i * KWPole066.Phase066 (((-m : ℤ) : ℝ) * θ))
  rw [hU i, star_mul', hcast, KWConjAction083.star_Phase066_083, neg_neg]

/-- The same identity in the form used by the projector integral. -/
theorem xi084_conj_symm001 (m : ℤ) (θ : ℝ) (X : Fin 24 → ℂ) :
    KWOpposite083.C083 (Xi084 m θ (KWOpposite083.C083 X)) = Xi084 (-m) θ X := by
  rw [xi084_conj001, KWConjAction083.C083_C083]

/-! ## 1. Clause 1: the mode law transports to every negative integer. -/

/-- **CLAUSE 1.**  The winding `-m` mode law for the ORIGINAL pair `p` at radius `r`
is exactly the winding `m` mode law for `tau083 p` at the SAME radius `r`.  Both
sides quantify over the identical set of directions (every unit vector of positive
height, pole included) and every real angle.  No core, support or integrability
hypothesis is used. -/
theorem mode_neg001 (m : ℤ) (p : Pair084) (r : ℝ) :
    Mode084 (-m) p r ↔ Mode084 m (KWOpposite083.tau083 p) r := by
  constructor
  · intro h n hn hpos θ
    rw [KWConjAction083.X070_tau083, KWConjAction083.X070_tau083, h n hn hpos θ,
      xi084_conj001]
  · intro h n hn hpos θ
    have hh := h n hn hpos θ
    rw [KWConjAction083.X070_tau083, KWConjAction083.X070_tau083, xi084_conj001] at hh
    exact KWConjAction083.C083_inj083 hh

/-! ## 2. Clause 2: the projector at every integer winding. -/

/-- The honest conjugation through the Bochner interval integral at winding `m`.
`hint` is the winding `-m` orbit integrability; it is NOT assumed globally. -/
theorem P084_conj001 (m : ℤ) (F : SpatialPoint → Fin 24 → ℂ) (z : SpatialPoint)
    (hint : IntervalIntegrable (fun θ : ℝ => Xi084 (-m) (-θ) (F (KWActual070.rot070 θ z)))
      MeasureTheory.volume 0 (2 * Real.pi)) :
    P084 m (fun w => KWOpposite083.C083 (F w)) z
      = KWOpposite083.C083 (P084 (-m) F z) := by
  have hcong : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Xi084 m (-θ) (KWOpposite083.C083 (F (KWActual070.rot070 θ z))))
      = ∫ θ in (0 : ℝ)..(2 * Real.pi),
        KWConsumer084.C084 (Xi084 (-m) (-θ) (F (KWActual070.rot070 θ z))) :=
    intervalIntegral.integral_congr (fun θ _ => by
      rw [KWConsumer084.C084_apply084]; exact xi084_conj001 m (-θ) _)
  have hcomm : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        KWConsumer084.C084 (Xi084 (-m) (-θ) (F (KWActual070.rot070 θ z))))
      = KWConsumer084.C084 (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Xi084 (-m) (-θ) (F (KWActual070.rot070 θ z))) :=
    KWConsumer084.C084.intervalIntegral_comp_comm hint
  simp only [P084]
  rw [hcong, hcomm, ← KWConsumer084.C084_apply084, map_smul]

/-- **CLAUSE 2 (conditional form).**  An equality of `Pair084`, BOTH components. -/
theorem pairProj_neg001 (m : ℤ) (p : Pair084)
    (hint : ∀ z : SpatialPoint, IntervalIntegrable
      (fun θ : ℝ => Xi084 (-m) (-θ)
        (KWActual070.complexAt070 p.1 p.2 (KWActual070.rot070 θ z)))
      MeasureTheory.volume 0 (2 * Real.pi)) :
    pairProj084 (-m) p = KWOpposite083.tau083 (pairProj084 m (KWOpposite083.tau083 p)) := by
  set F : SpatialPoint → Fin 24 → ℂ := KWActual070.complexAt070 p.1 p.2 with hF
  have hG : KWActual070.complexAt070 (KWOpposite083.tau083 p).1 (KWOpposite083.tau083 p).2
      = fun z => KWOpposite083.C083 (F z) :=
    funext (fun z => KWConjAction083.complexAt_tau083 p z)
  have hP : P084 m (KWActual070.complexAt070 (KWOpposite083.tau083 p).1
        (KWOpposite083.tau083 p).2)
      = fun z => KWOpposite083.C083 (P084 (-m) F z) := by
    rw [hG]
    exact funext (fun z => P084_conj001 m F z (hint z))
  have h1 : (pairProj084 (-m) p).1
      = (KWOpposite083.tau083 (pairProj084 m (KWOpposite083.tau083 p))).1 := by
    show KWProjectionConsumer081.sliceR081 (P084 (-m) F)
        = (pairProj084 m (KWOpposite083.tau083 p)).1
    simp only [pairProj084]
    rw [hP, KWConsumer084.sliceR_conj084]
  have h2 : (pairProj084 (-m) p).2
      = (KWOpposite083.tau083 (pairProj084 m (KWOpposite083.tau083 p))).2 := by
    show KWProjectionConsumer081.sliceI081 (P084 (-m) F)
        = -((pairProj084 m (KWOpposite083.tau083 p)).2)
    simp only [pairProj084]
    rw [hP, KWConsumer084.sliceI_conj084, neg_neg]
  exact Prod.ext h1 h2

/-- **CLAUSE 2 (actual-domain form).**  On an ORIGINAL global-core pair the
integrability hypothesis is discharged by the accepted 084 orbit integrability, so
the identity is unconditional on the actual domain. -/
theorem actual_pairProj_neg001 (m : ℤ) (p : Pair084) (hp : PairCore084 p) :
    pairProj084 (-m) p = KWOpposite083.tau083 (pairProj084 m (KWOpposite083.tau083 p)) := by
  have hp' : KWOpposite083.PairCore083 p := hp
  exact pairProj_neg001 m p
    (KWFinal084.hB1084 (-m) (KWActual070.complexAt070 p.1 p.2)
      (KWProjectionConsumer082.continuous_complexAt082 p.1 p.2 hp'.1 hp'.2))

/-! ## 3. Clause 3: the ORIGINAL signed pair energy is tau-invariant. -/

/-- **CLAUSE 3.**  The accepted 085 pair energy of `tau083 p` at the same positive
radius equals that of `p`.  Independent of `m`; the original core proofs and the
common `r > 0` are retained. -/
theorem energy_tau001 (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r) :
    KWEnergy085.E085 (KWOpposite083.tau083 p) (KWConjEnergy083.tau_core083 p hp) r hr
      = KWEnergy085.E085 p hp r hr := by
  have hp' : KWOpposite083.PairCore083 p := hp
  exact KWConjEnergy083.physical_energy_tau083 p hp'.1 hp'.2
    (KWConjEnergy083.tau_core083 p hp).1 (KWConjEnergy083.tau_core083 p hp).2 r hr

/-! ## 4. Clause 4: the sign assertion at `m` and at `-m` are EQUIVALENT. -/

/-- The nonnegativity assertion for winding `m` at radius `r`, over every original
actual core pair obeying the winding-`m` mode law. -/
def SignAt001 (m : ℤ) (r : ℝ) (hr : 0 < r) : Prop :=
  ∀ (p : Pair084) (hp : PairCore084 p), Mode084 m p r → 0 ≤ KWEnergy085.E085 p hp r hr

/-- **CLAUSE 4.**  The two assertions are equivalent, for every integer `m` and every
fixed positive radius.  A future proof of ANY positive mode sign therefore also
supplies the corresponding negative mode sign on the same original objects. -/
theorem sign_transfer001 (m : ℤ) (r : ℝ) (hr : 0 < r) :
    SignAt001 m r hr ↔ SignAt001 (-m) r hr := by
  constructor
  · intro h p hp hmode
    have hm : Mode084 m (KWOpposite083.tau083 p) r := (mode_neg001 m p r).1 hmode
    have hE := h (KWOpposite083.tau083 p) (KWConjEnergy083.tau_core083 p hp) hm
    rwa [energy_tau001 p hp r hr] at hE
  · intro h p hp hmode
    have hmm : Mode084 (-(-m)) p r := by rw [neg_neg]; exact hmode
    have hm : Mode084 (-m) (KWOpposite083.tau083 p) r := (mode_neg001 (-m) p r).1 hmm
    have hE := h (KWOpposite083.tau083 p) (KWConjEnergy083.tau_core083 p hp) hm
    rwa [energy_tau001 p hp r hr] at hE

/-! ## 5. Finite-fibre CONTROLS (single explicit vector; not admitted-field theorems).

`KWConjAction083.e21083` is the accepted 081/083 fixture at the ACTIVE slot 21.
Predicted BEFORE the build, per the frozen plan: at `m = 2`, angle `pi/2`, slot 0,
the intended `Xi084 (-2) (pi/2)` gives `-1`, while the WRONG candidate
`Xi084 2 (-(pi/2))` gives `+1`.  The two therefore differ. -/

theorem control_xi_neg2_slot0_001 :
    Xi084 (-2) (Real.pi / 2) KWConjAction083.e21083 0 = -1 := by
  have h : (((-2 : ℤ) : ℝ) * (Real.pi / 2)) = -Real.pi := by push_cast; ring
  show KWPole066.Uc066 (Real.pi / 2) KWConjAction083.e21083 0
      * KWPole066.Phase066 (((-2 : ℤ) : ℝ) * (Real.pi / 2)) = -1
  rw [KWConjAction083.uc_e21_row0_083, h, KWPole066.Phase066_eq066]
  apply Complex.ext <;> simp

theorem control_xi_2_negangle_slot0_001 :
    Xi084 2 (-(Real.pi / 2)) KWConjAction083.e21083 0 = 1 := by
  have h : (((2 : ℤ) : ℝ) * (-(Real.pi / 2))) = -Real.pi := by push_cast; ring
  show KWPole066.Uc066 (-(Real.pi / 2)) KWConjAction083.e21083 0
      * KWPole066.Phase066 (((2 : ℤ) : ℝ) * (-(Real.pi / 2))) = 1
  rw [KWConjAction083.uc_e21_row0_083, h, KWPole066.Phase066_eq066]
  apply Complex.ext <;> simp

/-- The orientation control: reversing the winding index is NOT the same as
reversing the angle. -/
theorem control_actions_differ_001 :
    Xi084 (-2) (Real.pi / 2) KWConjAction083.e21083
      ≠ Xi084 2 (-(Real.pi / 2)) KWConjAction083.e21083 := by
  intro hcon
  have h0 := congrFun hcon 0
  rw [control_xi_neg2_slot0_001, control_xi_2_negangle_slot0_001] at h0
  have h2 : (2 : ℂ) = 0 := by linear_combination -h0
  simp at h2

end KWIntConj001

#print axioms KWIntConj001.xi084_conj001
#print axioms KWIntConj001.mode_neg001
#print axioms KWIntConj001.pairProj_neg001
#print axioms KWIntConj001.actual_pairProj_neg001
#print axioms KWIntConj001.energy_tau001
#print axioms KWIntConj001.sign_transfer001
#print axioms KWIntConj001.control_xi_neg2_slot0_001
#print axioms KWIntConj001.control_xi_2_negangle_slot0_001
#print axioms KWIntConj001.control_actions_differ_001
