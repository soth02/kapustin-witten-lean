import H081L357
import HGradGT313

/-!
# Job energy-stepc3-intgrad081-lean-377: `IntGrad081` from `GT231` (359 leaf L0)

`intGrad081_of_gt231` proves the h088 binder `KWH081L357.IntGrad081 d D Dp C r` (H081L357.lean:32-34) for
every `C ≥ C_T = 12 + 4e²/9` from the named literature import `KWHGradGT313.GT231` (HGradGT313.lean:33-38),
with the 359 readings as named binders: `RGeo` (EtaFinite and the `3r/8` neighbourhood), `RData` (C² on the
upper cylinder over `Dp`), `RPde` (081 (17) in `lap` form), `RTime` (`h0F d` is time-independent) and the
smallness `eta ≤ 1` (359 R-small). GT231 is used once, at `h := h0F d`, `p := insertTime 0 z`,
`ρ := z 2 / 4`, `M0 := eta d Dp (5r/4)`, `M2 := (32 e²/9) (z 2)⁻² M0` (`e² = Real.exp 2`).
No `maxHeartbeats` option.
-/

set_option autoImplicit false

noncomputable section

namespace KWIntGrad377

open KWA3StaticSlices KWHEntAtoms348 KWH081L357 KWHGradGT313

/-- The 359 constant `C_T = 12 + 4e²/9`. -/
def CT : ℝ := 12 + 4 * Real.exp 2 / 9

/-- R-geo (359 K6): `EtaFinite d Dp r` and `Dp` contains the Euclidean `3r/8`-neighbourhood of `D`. -/
def RGeo (d : KWTargetApproximation.Data) (D Dp : Set (ℝ × ℝ)) (r : ℝ) : Prop :=
  EtaFinite d Dp r ∧
    ∀ w ∈ D, ∀ x : ℝ × ℝ, (x.1 - w.1) ^ 2 + (x.2 - w.2) ^ 2 < (3 * r / 8) ^ 2 → x ∈ Dp

/-- R-data (359 K4/K7): `h0F d` is `C²` on the upper cylinder over `Dp` (`y > 0`, all times). -/
def RData (d : KWTargetApproximation.Data) (Dp : Set (ℝ × ℝ)) : Prop :=
  ContDiffOn ℝ 2 (h0F d) {q : KWStaticKWDerivatives.Point | 0 < q 3 ∧ (q 1, q 2) ∈ Dp}

/-- R-pde (359 K8, 081 PROOF.md:29 (17)): `Δ h0 = y⁻² (1 - exp (-2 h0))` on the upper cylinder over `Dp`. -/
def RPde (d : KWTargetApproximation.Data) (Dp : Set (ℝ × ℝ)) : Prop :=
  ∀ q : KWStaticKWDerivatives.Point, 0 < q 3 → (q 1, q 2) ∈ Dp →
    lap (h0F d) q = (q 3 ^ 2)⁻¹ * (1 - Real.exp (-2 * h0F d q))

/-- R-time (359 K9): `h0F d` does not read the time coordinate. -/
def RTime (d : KWTargetApproximation.Data) : Prop :=
  ∀ q : KWStaticKWDerivatives.Point, h0F d q = h0F d (insertTime 0 (fun i : Fin 3 => q i.succ))

/-- `|exp a - 1| ≤ |a| exp |a|`. -/
theorem abs_exp_sub_one_le' (a : ℝ) : |Real.exp a - 1| ≤ |a| * Real.exp |a| := by
  have h1 := Real.add_one_le_exp a
  have h2 := Real.add_one_le_exp (-a)
  have hea := Real.exp_pos a
  have hmono : Real.exp a ≤ Real.exp |a| := Real.exp_le_exp.2 (le_abs_self a)
  have hup : Real.exp a - 1 ≤ a * Real.exp a := by
    have : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  have hE1 : 1 ≤ Real.exp |a| := Real.one_le_exp (abs_nonneg a)
  rw [abs_le]
  constructor
  · nlinarith [neg_abs_le a, abs_nonneg a]
  · nlinarith [le_abs_self a, abs_nonneg a]

/-- 359 (b3): for `|h| ≤ 1`, `|1 - exp (-2h)| ≤ 2 e² |h|`. -/
theorem abs_one_sub_exp_le (h : ℝ) (hh : |h| ≤ 1) :
    |1 - Real.exp (-2 * h)| ≤ 2 * Real.exp 2 * |h| := by
  have k := abs_exp_sub_one_le' (-2 * h)
  have ha : |(-2 : ℝ) * h| = 2 * |h| := by rw [abs_mul]; norm_num
  rw [ha, abs_sub_comm] at k
  have he : Real.exp (2 * |h|) ≤ Real.exp 2 := Real.exp_le_exp.2 (by linarith)
  have h0 : 0 ≤ 2 * |h| := by positivity
  calc |1 - Real.exp (-2 * h)| ≤ 2 * |h| * Real.exp (2 * |h|) := k
    _ ≤ 2 * |h| * Real.exp 2 := mul_le_mul_of_nonneg_left he h0
    _ = 2 * Real.exp 2 * |h| := by ring

theorem eta_nonneg (d : KWTargetApproximation.Data) (Dp : Set (ℝ × ℝ)) (s : ℝ) : 0 ≤ eta d Dp s := by
  apply Real.sSup_nonneg
  rintro _ ⟨w, _, rfl⟩
  exact abs_nonneg _

/-- Squared-distance splitting of `sdist2`. -/
theorem sdist2_parts {p q : KWStaticKWDerivatives.Point} {s : ℝ} (h : sdist2 p q ≤ s) :
    (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 ≤ s ∧ (q 3 - p 3) ^ 2 ≤ s := by
  unfold sdist2 at h
  constructor <;> nlinarith [sq_nonneg (q 1 - p 1), sq_nonneg (q 2 - p 2), sq_nonneg (q 3 - p 3)]

/-- **359 L0.** `IntGrad081` from `GT231` for every `C ≥ C_T`, with the 359 readings as named binders. -/
theorem intGrad081_of_gt231 (d : KWTargetApproximation.Data) (D Dp : Set (ℝ × ℝ)) (C r : ℝ)
    (hC : CT ≤ C) (hGT : GT231) (hgeo : RGeo d D Dp r) (hdata : RData d Dp) (hpde : RPde d Dp)
    (htime : RTime d) (hsmall : eta d Dp (5 * r / 4) ≤ 1) : IntGrad081 d D Dp C r := by
  intro z hz j
  obtain ⟨hzD, hy, hyr⟩ := hz
  obtain ⟨hfin, hnb⟩ := hgeo
  set y := z 2 with hydef
  set p : KWStaticKWDerivatives.Point := insertTime 0 z with hp
  set M0 := eta d Dp (5 * r / 4) with hM0
  have hp1 : p 1 = z 0 := rfl
  have hp2 : p 2 = z 1 := rfl
  have hp3 : p 3 = y := rfl
  have hr : 0 < r := lt_trans hy hyr
  have hM0nn : 0 ≤ M0 := eta_nonneg d Dp _
  -- shadow of a point within spatial distance `s < 3r/8` of `p` lies in `Dp`
  have hshadow : ∀ q : KWStaticKWDerivatives.Point,
      (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 < (3 * r / 8) ^ 2 → (q 1, q 2) ∈ Dp := by
    intro q hq
    exact hnb (z 0, z 1) hzD (q 1, q 2) (by simpa [hp1, hp2] using hq)
  have hbig : (3 * (y / 4) / 2) ^ 2 < (3 * r / 8) ^ 2 := by
    have h1 : 0 < 3 * (y / 4) / 2 := by positivity
    have h2 : 3 * (y / 4) / 2 < 3 * r / 8 := by linarith
    nlinarith
  have hsmallr : (y / 4) ^ 2 < (3 * r / 8) ^ 2 := by
    have h1 : 0 < y / 4 := by positivity
    have h2 : y / 4 < 3 * r / 8 := by linarith
    nlinarith
  -- the closed `ρ`-ball: heights in `[3y/4, 5y/4]`, shadow in `Dp`
  have hball : ∀ q, sdist2 p q ≤ (y / 4) ^ 2 →
      3 * y / 4 ≤ q 3 ∧ q 3 ≤ 5 * y / 4 ∧ (q 1, q 2) ∈ Dp := by
    intro q hq
    obtain ⟨hs, h3⟩ := sdist2_parts hq
    rw [hp3] at h3
    refine ⟨?_, ?_, hshadow q (lt_of_le_of_lt hs hsmallr)⟩
    · nlinarith
    · nlinarith
  -- `|h0F d| ≤ M0` on the closed ball
  have hsize : ∀ q, sdist2 p q ≤ (y / 4) ^ 2 → |h0F d q| ≤ M0 := by
    intro q hq
    obtain ⟨hlo, hhi, hD⟩ := hball q hq
    rw [htime q]
    have hmem : (fun i : Fin 3 => q i.succ) ∈ strip Dp (5 * r / 4) :=
      ⟨hD, by show 0 < q 3; linarith, by show q 3 < 5 * r / 4; linarith⟩
    exact le_csSup hfin ⟨_, hmem, rfl⟩
  -- `|lap h0F d| ≤ M2` on the closed ball (R-pde, R-small)
  have hlap : ∀ q, sdist2 p q ≤ (y / 4) ^ 2 →
      |lap (h0F d) q| ≤ 32 * Real.exp 2 / 9 / y ^ 2 * M0 := by
    intro q hq
    obtain ⟨hlo, _, hD⟩ := hball q hq
    have hq3 : 0 < q 3 := by linarith
    have hh := hsize q hq
    rw [hpde q hq3 hD, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (q 3 ^ 2)⁻¹)]
    have hE := abs_one_sub_exp_le (h0F d q) (le_trans hh hsmall)
    have hinv : (q 3 ^ 2)⁻¹ ≤ 16 / 9 / y ^ 2 := by
      have hq2 : 9 * y ^ 2 / 16 ≤ q 3 ^ 2 := by nlinarith
      rw [inv_eq_one_div]
      calc 1 / q 3 ^ 2 ≤ 1 / (9 * y ^ 2 / 16) := one_div_le_one_div_of_le (by positivity) hq2
        _ = 16 / 9 / y ^ 2 := by rw [one_div_div, div_div]
    have hA : 0 ≤ |1 - Real.exp (-2 * h0F d q)| := abs_nonneg _
    have hex := Real.exp_pos 2
    calc (q 3 ^ 2)⁻¹ * |1 - Real.exp (-2 * h0F d q)|
        ≤ 16 / 9 / y ^ 2 * (2 * Real.exp 2 * |h0F d q|) :=
          mul_le_mul hinv hE hA (by positivity)
      _ ≤ 16 / 9 / y ^ 2 * (2 * Real.exp 2 * M0) := by gcongr
      _ = 32 * Real.exp 2 / 9 / y ^ 2 * M0 := by ring
  -- `C²` on the open `3ρ/2` ball (R-data restricted by R-geo)
  have hC2 : ContDiffOn ℝ 2 (h0F d) {q | sdist2 p q < (3 * (y / 4) / 2) ^ 2} := by
    apply hdata.mono
    intro q hq
    have hq' : sdist2 p q ≤ (3 * (y / 4) / 2) ^ 2 := le_of_lt hq
    obtain ⟨hs, h3⟩ := sdist2_parts hq'
    rw [hp3] at h3
    refine ⟨?_, hshadow q ?_⟩
    · nlinarith
    · have : (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 < (3 * (y / 4) / 2) ^ 2 := by
        have hq2 : (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 + (q 3 - p 3) ^ 2 < (3 * (y / 4) / 2) ^ 2 := hq
        nlinarith [sq_nonneg (q 3 - p 3)]
      linarith
  have hG := hGT (h0F d) p (y / 4) M0 (32 * Real.exp 2 / 9 / y ^ 2 * M0) (by positivity) hC2 hsize hlap j
  have hmul := mul_le_mul_of_nonneg_left hG hy.le
  have he : y * (3 / (y / 4) * M0 + y / 4 / 2 * (32 * Real.exp 2 / 9 / y ^ 2 * M0)) = CT * M0 := by
    unfold CT; field_simp; ring
  rw [he] at hmul
  show y * |KWStaticKWReconstruction.gradient (h0F d) j p| ≤ C * M0
  calc y * |KWStaticKWReconstruction.gradient (h0F d) j p| ≤ CT * M0 := hmul
    _ ≤ C * M0 := mul_le_mul_of_nonneg_right hC hM0nn

/-- The consumer form: R-small from the consumer's `hε1` (`(1 + C) η ≤ 1`, Review357R.lean:120) when `0 ≤ C`. -/
theorem eta_le_one_of_eps (d : KWTargetApproximation.Data) (Dp : Set (ℝ × ℝ)) (C r : ℝ) (hC : 0 ≤ C)
    (hε1 : (1 + C) * eta d Dp (5 * r / 4) ≤ 1) : eta d Dp (5 * r / 4) ≤ 1 := by
  have := eta_nonneg d Dp (5 * r / 4)
  nlinarith

theorem ct_nonneg : 0 ≤ CT := by unfold CT; have := Real.exp_pos 2; linarith

/-- 359 L0 with R-small taken from the consumer's `hε1`. -/
theorem intGrad081_of_gt231_eps (d : KWTargetApproximation.Data) (D Dp : Set (ℝ × ℝ)) (C r : ℝ)
    (hC : CT ≤ C) (hGT : GT231) (hgeo : RGeo d D Dp r) (hdata : RData d Dp) (hpde : RPde d Dp)
    (htime : RTime d) (hε1 : (1 + C) * eta d Dp (5 * r / 4) ≤ 1) : IntGrad081 d D Dp C r :=
  intGrad081_of_gt231 d D Dp C r hC hGT hgeo hdata hpde htime
    (eta_le_one_of_eps d Dp C r (le_trans ct_nonneg hC) hε1)

end KWIntGrad377
