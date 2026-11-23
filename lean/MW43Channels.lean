import H2Model315
import E3JetCarrier121
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open MeasureTheory
open scoped ENNReal

noncomputable section
namespace KWMW43Channels

/-- Abstract bookkeeping data, not a construction of the spectral338 carrier. -/
structure ChannelCarrier where
  P : Type
  P0 : Type
  coe : P0 → P
  prof : KWA3StaticSlices.SliceCorrection → ℤ → ℝ → P
  Rad : KWA3StaticSlices.SliceCorrection → ℤ → ℝ → ℝ≥0∞
  An : ℤ → P → ℝ≥0∞
  Bn : ℤ → P → ℝ≥0∞
  Dn : ℤ → P → Prop
  D0r : P0 → Prop

def RepId (c : ChannelCarrier) : Prop :=
  ∀ (v : KWA3StaticSlices.SliceCorrection) (hv : KWA3SliceCore.SliceCore v)
    (hm2 : MemLp (KWEnergyStepC3H2Model315.H2 v) 2 KWA3SliceMeasure.spatialMeasure),
    ENNReal.ofReal (‖KWE3JetCarrier121.coreElement v hv‖ ^ 2) =
      ∑' n : ℤ, ∫⁻ t : ℝ, (c.Rad v n t + c.An n (c.prof v n t)) ∧
    ENNReal.ofReal (‖hm2.toLp (KWEnergyStepC3H2Model315.H2 v)‖ ^ 2) =
      ∑' n : ℤ, ∫⁻ t : ℝ, (c.Rad v n t + c.Bn n (c.prof v n t)) ∧
    (∀ n t, c.Dn n (c.prof v n t)) ∧
    (∀ t, ∃ g, c.D0r g ∧ c.prof v 0 t = c.coe g)

def ZeroBound (c : ChannelCarrier) (K0 : ℝ) : Prop :=
  ∀ g, c.D0r g → c.An 0 (c.coe g) ≤ ENNReal.ofReal (K0 ^ 2) * c.Bn 0 (c.coe g)

def ChanBound1 (c : ChannelCarrier) (K : ℝ) (n : ℤ) : Prop :=
  ∀ g, c.Dn n g → c.An n g ≤ ENNReal.ofReal K * c.Bn n g

/-- Retains the common radial term; valid even if some energies equal infinity. -/
theorem radial_join (r a b M : ℝ≥0∞) (hM : 1 ≤ M) (ha : a ≤ M * b) :
    r + a ≤ M * (r + b) := by
  calc
    r + a ≤ r + M * b := add_le_add_left ha r
    _ ≤ M * r + M * b := add_le_add_right (by simpa using mul_le_mul_right' hM r) _
    _ = M * (r + b) := (mul_add M r b).symm

theorem mode_partition (n : ℤ) :
    n = 0 ∨ (n = 1 ∨ n = -1) ∨ (|n| = 2 ∨ |n| = 3) ∨ 4 ≤ |n| := by
  rcases le_total 0 n with hn | hn
  · rw [abs_of_nonneg hn]
    omega
  · rw [abs_of_nonpos hn]
    omega

theorem mw43_of_channels (c : ChannelCarrier) (K0 : ℝ) (hK0 : 0 ≤ K0)
    (hRep : RepId c) (hZ : ZeroBound c K0)
    (hN1 : ∀ n : ℤ, (n = 1 ∨ n = -1) → ChanBound1 c 557 n)
    (hN23 : ∀ n : ℤ, (|n| = 2 ∨ |n| = 3) → ChanBound1 c 74 n)
    (hN4 : ∀ n : ℤ, 4 ≤ |n| → ChanBound1 c 16 n) :
    KWEnergyStepC3H2Model315.MW43 (max K0 (Real.sqrt 557)) := by
  let C : ℝ := max K0 (Real.sqrt 557)
  let M : ℝ≥0∞ := ENNReal.ofReal (C ^ 2)
  have hKC : K0 ≤ C := le_max_left _ _
  have hsC : Real.sqrt 557 ≤ C := le_max_right _ _
  have hC : 0 ≤ C := le_trans hK0 hKC
  have hKsq : K0 ^ 2 ≤ C ^ 2 := by
    simpa only [pow_two] using mul_le_mul hKC hKC hK0 hC
  have h557 : (557 : ℝ) ≤ C ^ 2 := by
    have hs := Real.sqrt_nonneg (557 : ℝ)
    have hb : (Real.sqrt 557) ^ 2 ≤ C ^ 2 := by
      simpa only [pow_two] using mul_le_mul hsC hsC hs hC
    simpa only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 557)] using hb
  have h74 : (74 : ℝ) ≤ C ^ 2 := le_trans (by norm_num) h557
  have h16 : (16 : ℝ) ≤ C ^ 2 := le_trans (by norm_num) h557
  have h1 : (1 : ℝ) ≤ C ^ 2 := le_trans (by norm_num) h557
  have hM : (1 : ℝ≥0∞) ≤ M := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h1
  have hMfin : M ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨hC, ?_⟩
  intro v hv hm2
  obtain ⟨hE, hO, hD, hreal⟩ := hRep v hv hm2
  have ha : ∀ n t, c.An n (c.prof v n t) ≤ M * c.Bn n (c.prof v n t) := by
    intro n t
    rcases mode_partition n with hn | hn | hn | hn
    · subst n
      obtain ⟨g, hg, heq⟩ := hreal t
      rw [heq]
      exact le_trans (hZ g hg)
        (mul_le_mul_right' (ENNReal.ofReal_le_ofReal hKsq) _)
    · exact le_trans (hN1 n hn _ (hD n t))
        (mul_le_mul_right' (ENNReal.ofReal_le_ofReal h557) _)
    · exact le_trans (hN23 n hn _ (hD n t))
        (mul_le_mul_right' (ENNReal.ofReal_le_ofReal h74) _)
    · exact le_trans (hN4 n hn _ (hD n t))
        (mul_le_mul_right' (ENNReal.ofReal_le_ofReal h16) _)
  have henergy : ENNReal.ofReal (‖KWE3JetCarrier121.coreElement v hv‖ ^ 2) ≤
      M * ENNReal.ofReal (‖hm2.toLp (KWEnergyStepC3H2Model315.H2 v)‖ ^ 2) := by
    calc
      _ = ∑' n : ℤ, ∫⁻ t : ℝ, (c.Rad v n t + c.An n (c.prof v n t)) := hE
      _ ≤ ∑' n : ℤ, ∫⁻ t : ℝ, M * (c.Rad v n t + c.Bn n (c.prof v n t)) :=
        ENNReal.tsum_le_tsum (fun n => lintegral_mono (fun t =>
          radial_join _ _ _ M hM (ha n t)))
      _ = ∑' n : ℤ, M * ∫⁻ t : ℝ, (c.Rad v n t + c.Bn n (c.prof v n t)) := by
        simp_rw [lintegral_const_mul' M _ hMfin]
      _ = M * ∑' n : ℤ, ∫⁻ t : ℝ, (c.Rad v n t + c.Bn n (c.prof v n t)) :=
        ENNReal.tsum_mul_left
      _ = M * ENNReal.ofReal (‖hm2.toLp (KWEnergyStepC3H2Model315.H2 v)‖ ^ 2) :=
        congrArg (M * ·) hO.symm
  have hsq : ‖KWE3JetCarrier121.coreElement v hv‖ ^ 2 ≤
      C ^ 2 * ‖hm2.toLp (KWEnergyStepC3H2Model315.H2 v)‖ ^ 2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (sq_nonneg C) (sq_nonneg _))).mp
    simpa only [M, ENNReal.ofReal_mul (sq_nonneg C)] using henergy
  have hprod : 0 ≤ C * ‖hm2.toLp (KWEnergyStepC3H2Model315.H2 v)‖ :=
    mul_nonneg hC (norm_nonneg _)
  have hnorm := norm_nonneg (KWE3JetCarrier121.coreElement v hv)
  change ‖KWE3JetCarrier121.coreElement v hv‖ ≤
    C * ‖hm2.toLp (KWEnergyStepC3H2Model315.H2 v)‖
  nlinarith [sq_nonneg (‖KWE3JetCarrier121.coreElement v hv‖ -
    C * ‖hm2.toLp (KWEnergyStepC3H2Model315.H2 v)‖)]

theorem hMW_of_channels (c : ChannelCarrier) (K0 : ℝ) (hK0 : 0 ≤ K0)
    (hRep : RepId c) (hZ : ZeroBound c K0)
    (hN1 : ∀ n : ℤ, (n = 1 ∨ n = -1) → ChanBound1 c 557 n)
    (hN23 : ∀ n : ℤ, (|n| = 2 ∨ |n| = 3) → ChanBound1 c 74 n)
    (hN4 : ∀ n : ℤ, 4 ≤ |n| → ChanBound1 c 16 n) :
    ∃ C2 : ℝ, KWEnergyStepC3H2Model315.MW43 C2 :=
  ⟨max K0 (Real.sqrt 557), mw43_of_channels c K0 hK0 hRep hZ hN1 hN23 hN4⟩

end KWMW43Channels
