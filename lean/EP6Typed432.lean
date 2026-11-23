import FarDecay408

/-!
# EP6Typed432 (job energy-stepc3-ep6-typed-lean-432): `EP6Rate` from typed admissibility

Lean twin of the accepted written 418 row (418 PROOF.md :51-77).  At `p = insertTime 0 z`:
`dg d z j = gradient (U d) j p - gradient U2 j p`, `G = sqrt (sum_j dg_j^2)`,
`df = e^{-U d p} (Pr d p + i Pi d p) - e^{-U2 p} (Pr2 p + i Pi2 p)` split as `dfr`, `dfi`, `F = sqrt (dfr^2 + dfi^2)`,
`r1s A Rs = max (4/3) (8A/3) * Rs` (R-418-R1S: never `d.r1`).

(b) `EP6Adm` and L-I4 (`fnorm_dA`, `fnorm_dP`, `bgDiff_le`), proved by unfolding the slot layout.
(c) `ep6Rate_of_EP6Adm : EP6Adm d A Rs -> r1s A Rs <= R0 -> EP6Rate d R0 (53 A Rs + 10 d.a)` and the export
`S8Concl_of_MW43_EP6Adm`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3H2Model315.EP6Typed432

open KWA3StaticSlices KWEnergyStepC3H2Model315

/-- Gradient difference `dg_j` at `p = insertTime 0 z` (difference of the two typed gradients). -/
def dg (d : KWTargetApproximation.Data) (z : SpatialPoint) (j : Fin 3) : ℝ :=
  KWStaticKWReconstruction.gradient (KWTargetApproximation.U d) j (insertTime 0 z) -
    KWStaticKWReconstruction.gradient U2 j (insertTime 0 z)

/-- `G d z = |dg|`. -/
def G (d : KWTargetApproximation.Data) (z : SpatialPoint) : ℝ :=
  Real.sqrt (dg d z 0 ^ 2 + dg d z 1 ^ 2 + dg d z 2 ^ 2)

/-- Real part of `df`. -/
def dfr (d : KWTargetApproximation.Data) (z : SpatialPoint) : ℝ :=
  Real.exp (-KWTargetApproximation.U d (insertTime 0 z)) * KWTargetApproximation.Pr d (insertTime 0 z) -
    Real.exp (-U2 (insertTime 0 z)) * Pr2 (insertTime 0 z)

/-- Imaginary part of `df`. -/
def dfi (d : KWTargetApproximation.Data) (z : SpatialPoint) : ℝ :=
  Real.exp (-KWTargetApproximation.U d (insertTime 0 z)) * KWTargetApproximation.Pi d (insertTime 0 z) -
    Real.exp (-U2 (insertTime 0 z)) * Pi2 (insertTime 0 z)

/-- `df` as a complex number. -/
def df (d : KWTargetApproximation.Data) (z : SpatialPoint) : ℂ := ⟨dfr d z, dfi d z⟩

/-- `F d z = |df|`, written as the square root of `re^2 + im^2`. -/
def F (d : KWTargetApproximation.Data) (z : SpatialPoint) : ℝ :=
  Real.sqrt (dfr d z ^ 2 + dfi d z ^ 2)

/-- 084's `r1 = max(4/3, 8A/3) R_*` as a function of the parameters (NOT `d.r1`). -/
def r1s (A Rs : ℝ) : ℝ := max (4 / 3) (8 * A / 3) * Rs

/-- E-P4t (084 E-P4, typed). -/
def EP4t (d : KWTargetApproximation.Data) (A Rs : ℝ) : Prop :=
  ∀ z : SpatialPoint, 0 < z 2 → r1s A Rs ≤ KWEnergyStepC3S7Lean246.rad z →
    z 2 * G d z ≤ 25 * A * Rs / KWEnergyStepC3S7Lean246.rad z + 18 * d.a ^ 2 / KWEnergyStepC3S7Lean246.rad z ^ 2

/-- E-P5t (084 E-P5, typed). -/
def EP5t (d : KWTargetApproximation.Data) (A Rs : ℝ) : Prop :=
  ∀ z : SpatialPoint, 0 < z 2 → r1s A Rs ≤ KWEnergyStepC3S7Lean246.rad z →
    z 2 * F d z ≤ 2 * A * Rs / KWEnergyStepC3S7Lean246.rad z + 2 * d.a ^ 2 / KWEnergyStepC3S7Lean246.rad z ^ 2

/-- **(b)** The admissibility predicate (418 PROOF.md :51-55). -/
def EP6Adm (d : KWTargetApproximation.Data) (A Rs : ℝ) : Prop :=
  0 < d.a ∧ 0 ≤ A ∧ 4 * d.a ≤ Rs ∧ EP4t d A Rs ∧ EP5t d A Rs

theorem F_nonneg (d : KWTargetApproximation.Data) (z : SpatialPoint) : 0 ≤ F d z := Real.sqrt_nonneg _

theorem G_nonneg (d : KWTargetApproximation.Data) (z : SpatialPoint) : 0 ≤ G d z := Real.sqrt_nonneg _

/-- **L-I4 (connection slots)**, exact: `fnorm (dA d z) = sqrt (dg_0^2 + dg_1^2)`. -/
theorem fnorm_dA (d : KWTargetApproximation.Data) (z : SpatialPoint) :
    fnorm (dA d z) = Real.sqrt (dg d z 0 ^ 2 + dg d z 1 ^ 2) := by
  unfold fnorm
  congr 1
  simp [dA, bg2, sliceBg, slotBackground, restrictCorrection, KWStaticKWReconstruction.connection,
    KWStaticKWDerivatives.reconstructedA, KWStaticKWAlgebra.staticA, Fin.sum_univ_four, Fin.sum_univ_three, dg]
  ring

/-- **L-I4 (Higgs slots)**, exact: `fnorm (dP d z) = sqrt (dg_2^2 + 2 (dfr^2 + dfi^2))`. -/
theorem fnorm_dP' (d : KWTargetApproximation.Data) (z : SpatialPoint) :
    fnorm (dP d z) = Real.sqrt (dg d z 2 ^ 2 + 2 * (dfr d z ^ 2 + dfi d z ^ 2)) := by
  unfold fnorm
  congr 1
  simp [dP, bg2, sliceBg, slotBackground, restrictCorrection, KWStaticKWReconstruction.higgs,
    KWStaticKWDerivatives.reconstructedPhi, KWStaticKWAlgebra.staticPhi, Fin.sum_univ_four, Fin.sum_univ_three,
    dg, dfr, dfi]
  ring

/-- **L-I4 (Higgs slots)** in the card's form `sqrt (dg_2^2 + 2 F^2)`. -/
theorem fnorm_dP (d : KWTargetApproximation.Data) (z : SpatialPoint) :
    fnorm (dP d z) = Real.sqrt (dg d z 2 ^ 2 + 2 * F d z ^ 2) := by
  rw [fnorm_dP', F, Real.sq_sqrt (by positivity)]

/-- **L-I4** consequence: `bgDiff d z ≤ 2 G + sqrt 2 F`. -/
theorem bgDiff_le (d : KWTargetApproximation.Data) (z : SpatialPoint) :
    AEAbsorb365.bgDiff d z ≤ 2 * G d z + Real.sqrt 2 * F d z := by
  have hG2 : G d z ^ 2 = dg d z 0 ^ 2 + dg d z 1 ^ 2 + dg d z 2 ^ 2 := by
    rw [G, Real.sq_sqrt (by positivity)]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hG0 := G_nonneg d z
  have hF0 := F_nonneg d z
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h1 : fnorm (dA d z) ≤ G d z := by
    rw [fnorm_dA]
    calc Real.sqrt (dg d z 0 ^ 2 + dg d z 1 ^ 2) ≤ Real.sqrt (G d z ^ 2) :=
          Real.sqrt_le_sqrt (by rw [hG2]; nlinarith [sq_nonneg (dg d z 2)])
      _ = G d z := Real.sqrt_sq hG0
  have h2 : fnorm (dP d z) ≤ G d z + Real.sqrt 2 * F d z := by
    rw [fnorm_dP]
    calc Real.sqrt (dg d z 2 ^ 2 + 2 * F d z ^ 2) ≤ Real.sqrt ((G d z + Real.sqrt 2 * F d z) ^ 2) :=
          Real.sqrt_le_sqrt (by
            have : (G d z + Real.sqrt 2 * F d z) ^ 2 =
                G d z ^ 2 + 2 * (G d z * (Real.sqrt 2 * F d z)) + Real.sqrt 2 ^ 2 * F d z ^ 2 := by ring
            rw [this, hs2, hG2]
            nlinarith [sq_nonneg (dg d z 0), sq_nonneg (dg d z 1), mul_nonneg hG0 (mul_nonneg hs0 hF0)])
      _ = G d z + Real.sqrt 2 * F d z := Real.sqrt_sq (by positivity)
  unfold AEAbsorb365.bgDiff
  linarith

theorem sqrt_two_le : Real.sqrt 2 ≤ 3 / 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]

theorem r1s_ge (A Rs : ℝ) (hRs : 0 ≤ Rs) : 4 / 3 * Rs ≤ r1s A Rs :=
  mul_le_mul_of_nonneg_right (le_max_left _ _) hRs

/-- **(c)** `EP6Adm d A Rs → EP6Rate d R0 (53 A Rs + 10 d.a)` for every `R0 ≥ r1s A Rs` (418 PROOF.md :67-77). -/
theorem ep6Rate_of_EP6Adm (d : KWTargetApproximation.Data) (A Rs : ℝ) (hA : EP6Adm d A Rs)
    (R0 : ℝ) (hR0 : r1s A Rs ≤ R0) : FarDecay408.EP6Rate d R0 (53 * A * Rs + 10 * d.a) := by
  obtain ⟨ha, hA0, hRs, h4, h5⟩ := hA
  have hRs0 : 0 < Rs := by linarith
  have hr1 := r1s_ge A Rs hRs0.le
  have hR0pos : 0 < R0 := by linarith
  refine ⟨hR0pos, ?_⟩
  intro z hz hy
  have hr : R0 < KWEnergyStepC3S7Lean246.rad z := hz
  set r := KWEnergyStepC3S7Lean246.rad z with hrdef
  have hr0 : 0 < r := by linarith
  have hrr1 : r1s A Rs ≤ r := by linarith
  have hG := h4 z hy hrr1
  have hF := h5 z hy hrr1
  rw [← hrdef] at hG hF
  have eG : 25 * A * Rs / r + 18 * d.a ^ 2 / r ^ 2 = (25 * A * Rs + 18 * (d.a ^ 2 / r)) / r := by
    field_simp
    ring
  have eF : 2 * A * Rs / r + 2 * d.a ^ 2 / r ^ 2 = (2 * A * Rs + 2 * (d.a ^ 2 / r)) / r := by
    field_simp
    ring
  rw [eG, le_div_iff₀ hr0] at hG
  rw [eF, le_div_iff₀ hr0] at hF
  set t := d.a ^ 2 / r with htdef
  have ht0 : 0 ≤ t := by positivity
  have ht : t ≤ 3 * d.a / 16 := by
    rw [htdef, div_le_iff₀ hr0]
    nlinarith
  have hP : 0 ≤ A * Rs := mul_nonneg hA0 hRs0.le
  have hb := bgDiff_le d z
  have hs := sqrt_two_le
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hY0 : 0 ≤ z 2 * F d z * r := mul_nonneg (mul_nonneg hy.le (F_nonneg d z)) hr0.le
  have hyr : 0 ≤ z 2 * r := mul_nonneg hy.le hr0.le
  have step1 : z 2 * AEAbsorb365.bgDiff d z * r ≤
      2 * (z 2 * G d z * r) + Real.sqrt 2 * (z 2 * F d z * r) := by
    have := mul_le_mul_of_nonneg_left hb hyr
    nlinarith
  have step2 : Real.sqrt 2 * (z 2 * F d z * r) ≤ 3 / 2 * (2 * A * Rs + 2 * t) := by
    calc Real.sqrt 2 * (z 2 * F d z * r) ≤ Real.sqrt 2 * (2 * A * Rs + 2 * t) :=
          mul_le_mul_of_nonneg_left hF hs0
      _ ≤ 3 / 2 * (2 * A * Rs + 2 * t) := mul_le_mul_of_nonneg_right hs (by nlinarith)
  nlinarith

/-- **(c) export**: the S8 far-field step with `EP6Adm`, `MW43` and the E-A1 constant as the named inputs. -/
theorem S8Concl_of_MW43_EP6Adm (d : KWTargetApproximation.Data) (R0 C2 A Rs : ℝ) (hMW : MW43 C2)
    (hA : EP6Adm d A Rs) (hR0 : r1s A Rs ≤ R0)
    (hconst : 4 * C2 * ((53 * A * Rs + 10 * d.a) / R0) ≤ 1) :
    KWEnergyStepC3S8Lean297.S8Concl d R0 (2 * C2) :=
  FarDecay408.S8Concl_of_MW43_EP6 d R0 C2 (53 * A * Rs + 10 * d.a) hMW
    (ep6Rate_of_EP6Adm d A Rs hA R0 hR0) hconst

end KWEnergyStepC3H2Model315.EP6Typed432
