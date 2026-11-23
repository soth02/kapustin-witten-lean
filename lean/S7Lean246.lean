import S7Stmt246
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Job energy-stepc3-s7-lean-246: proof of S7* from the named cover hypothesis

Construction (080 G5 with a global normalizer instead of the 080 gluing on `O ∩ W`):
`s := smoothTransition ((q − (5R/4)²)/((7R/4)² − (5R/4)²))`, `q = z0²+z1²+z2²`, `χ_∞ := sin(πs/2)`,
`χ_0 := cos(πs/2)`; `ψ_j` a Mathlib smooth partition of unity on the closed set `{0 ≤ z 2, q ≤ (7R/4)²}`
subordinate to `U`; `T := Σψ_j² + neg² + far²` with `neg := smoothTransition (−z 2)` (positive exactly off `cl X`)
and `far := smoothTransition ((q − b²)/b²)` (positive exactly on `r > 7R/4`).  `T > 0` everywhere, so
`χ_j := χ_0 ψ_j / √T` is smooth, and on `cl X` with `r ≤ 7R/4` one has `T = Σψ_j²`, giving `Σχ_j² = χ_0²`.
-/

set_option autoImplicit false

noncomputable section

namespace KWEnergyStepC3S7Lean246

open scoped ContDiff Manifold
open Set Filter Topology

/-- `q = z0² + z1² + z2²`, so `rad z = √(q z)`. -/
noncomputable def qf (z : KWA3StaticSlices.SpatialPoint) : ℝ := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2

theorem qf_contDiff : ContDiff ℝ ∞ qf := by
  unfold qf
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ (fun z : KWA3StaticSlices.SpatialPoint => z i) :=
    fun i => contDiff_apply ℝ ℝ i
  exact (((h 0).pow 2).add ((h 1).pow 2)).add ((h 2).pow 2)

theorem qf_nonneg (z : KWA3StaticSlices.SpatialPoint) : 0 ≤ qf z := by unfold qf; positivity

theorem rad_eq (z : KWA3StaticSlices.SpatialPoint) : rad z = Real.sqrt (qf z) := rfl

/-- The radial transition `s`. -/
noncomputable def sT (R : ℝ) (z : KWA3StaticSlices.SpatialPoint) : ℝ :=
  Real.smoothTransition ((qf z - (5 * R / 4) ^ 2) / ((7 * R / 4) ^ 2 - (5 * R / 4) ^ 2))

/-- `χ_∞ := sin(π s / 2)`. -/
noncomputable def chiInf (R : ℝ) (z : KWA3StaticSlices.SpatialPoint) : ℝ := Real.sin (Real.pi / 2 * sT R z)

/-- `χ_0 := cos(π s / 2)`. -/
noncomputable def chi0 (R : ℝ) (z : KWA3StaticSlices.SpatialPoint) : ℝ := Real.cos (Real.pi / 2 * sT R z)

/-- `neg`: positive exactly where `z 2 < 0`. -/
noncomputable def negF (z : KWA3StaticSlices.SpatialPoint) : ℝ := Real.smoothTransition (-(z 2))

/-- `far`: positive exactly where `q > (7R/4)²`. -/
noncomputable def farF (R : ℝ) (z : KWA3StaticSlices.SpatialPoint) : ℝ :=
  Real.smoothTransition ((qf z - (7 * R / 4) ^ 2) / (7 * R / 4) ^ 2)

theorem sT_contDiff (R : ℝ) : ContDiff ℝ ∞ (sT R) :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp ((qf_contDiff.sub contDiff_const).div_const _)

theorem sT_eq_zero {R : ℝ} (hR : 0 < R) {z : KWA3StaticSlices.SpatialPoint}
    (hz : qf z ≤ (5 * R / 4) ^ 2) : sT R z = 0 := by
  unfold sT
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg (by linarith)
  nlinarith

theorem sT_eq_one {R : ℝ} (hR : 0 < R) {z : KWA3StaticSlices.SpatialPoint}
    (hz : (7 * R / 4) ^ 2 ≤ qf z) : sT R z = 1 := by
  unfold sT
  apply Real.smoothTransition.one_of_one_le
  have hpos : 0 < (7 * R / 4) ^ 2 - (5 * R / 4) ^ 2 := by nlinarith
  rw [le_div_iff₀ hpos]
  linarith

theorem chi0_eq_zero {R : ℝ} (hR : 0 < R) {z : KWA3StaticSlices.SpatialPoint}
    (hz : (7 * R / 4) ^ 2 ≤ qf z) : chi0 R z = 0 := by
  unfold chi0; rw [sT_eq_one hR hz, mul_one, Real.cos_pi_div_two]

theorem chiInf_eq_one {R : ℝ} (hR : 0 < R) {z : KWA3StaticSlices.SpatialPoint}
    (hz : (7 * R / 4) ^ 2 ≤ qf z) : chiInf R z = 1 := by
  unfold chiInf; rw [sT_eq_one hR hz, mul_one, Real.sin_pi_div_two]

theorem chiInf_eq_zero {R : ℝ} (hR : 0 < R) {z : KWA3StaticSlices.SpatialPoint}
    (hz : qf z ≤ (5 * R / 4) ^ 2) : chiInf R z = 0 := by
  unfold chiInf; rw [sT_eq_zero hR hz, mul_zero, Real.sin_zero]

theorem qf_continuous : Continuous qf := qf_contDiff.continuous

/-- A function locally constant at `z` has zero 240 `spatialGrad` at `z`. -/
theorem spatialGrad_eq_zero_of_eventually (g : KWA3StaticSlices.SpatialPoint → ℝ)
    (z : KWA3StaticSlices.SpatialPoint) (c : ℝ) (h : ∀ᶠ w in 𝓝 z, g w = c) :
    KWEnergyStepC3S5Lean240.spatialGrad g z = 0 := by
  funext axis
  refine Fin.cases ?_ (fun j => ?_) axis
  · simp [KWEnergyStepC3S5Lean240.spatialGrad]
  · simp only [KWEnergyStepC3S5Lean240.spatialGrad, Fin.cases_succ, Pi.zero_apply]
    unfold KWA3StaticSlices.spatialCoordDeriv
    have hc : Continuous (fun s : ℝ => Function.update z j s) :=
      continuous_const.update j continuous_id
    have ht : Tendsto (fun s : ℝ => Function.update z j s) (𝓝 (z j)) (𝓝 z) := by
      have := hc.tendsto (z j)
      simpa [Function.update_eq_self] using this
    have hev : (fun s : ℝ => g (Function.update z j s)) =ᶠ[𝓝 (z j)] fun _ => c := ht.eventually h
    rw [hev.deriv_eq, deriv_const]

/-- `tsupport (spatialGrad g) ⊆ C` whenever `C` is closed and `g` is locally constant off `C`. -/
theorem tsupport_spatialGrad_subset (g : KWA3StaticSlices.SpatialPoint → ℝ)
    (C : Set KWA3StaticSlices.SpatialPoint) (hC : IsClosed C)
    (h : ∀ z ∉ C, ∃ c : ℝ, ∀ᶠ w in 𝓝 z, g w = c) :
    tsupport (KWEnergyStepC3S5Lean240.spatialGrad g) ⊆ C := by
  apply closure_minimal _ hC
  intro z hz
  by_contra hzC
  obtain ⟨c, hc⟩ := h z hzC
  exact hz (spatialGrad_eq_zero_of_eventually g z c hc)

theorem rad_le_of_qf_le {R : ℝ} (hR : 0 < R) {z : KWA3StaticSlices.SpatialPoint}
    (hz : qf z ≤ (7 * R / 4) ^ 2) : rad z ≤ 7 * R / 4 := by
  rw [rad_eq]
  calc Real.sqrt (qf z) ≤ Real.sqrt ((7 * R / 4) ^ 2) := Real.sqrt_le_sqrt hz
    _ = 7 * R / 4 := Real.sqrt_sq (by linarith)

theorem qf_le_of_rad_le {R : ℝ} (hR : 0 < R) {z : KWA3StaticSlices.SpatialPoint}
    (hz : rad z ≤ 7 * R / 4) : qf z ≤ (7 * R / 4) ^ 2 := by
  rw [rad_eq] at hz
  have h0 := Real.sq_sqrt (qf_nonneg z)
  have h1 := Real.sqrt_nonneg (qf z)
  nlinarith

theorem ksetE_of_qf_le {R : ℝ} (hR : 0 < R) {z : KWA3StaticSlices.SpatialPoint}
    (hz : qf z ≤ (7 * R / 4) ^ 2) : z ∈ KWE3RestrictK147Rev.KsetE R := by
  have := rad_le_of_qf_le hR hz
  show Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ≤ 2 * R + 1
  have : rad z ≤ 2 * R + 1 := by linarith
  exact this

theorem isClosed_qf_le (b : ℝ) : IsClosed {z : KWA3StaticSlices.SpatialPoint | qf z ≤ b} :=
  isClosed_le qf_continuous continuous_const

/-- **S7\* concluded from the named cover hypothesis** (any `R > 0`, any finite open regional family). -/
theorem s7Concl (R : ℝ) (hR : 0 < R) (N : ℕ) (U : Fin N → Set KWA3StaticSlices.SpatialPoint)
    (hU : CoverHyp R U) : S7Concl R U := by
  obtain ⟨hUo, hUc⟩ := hU
  set b2 : ℝ := (7 * R / 4) ^ 2 with hb2
  have hb2pos : 0 < b2 := by positivity
  let C : Set KWA3StaticSlices.SpatialPoint := {z | 0 ≤ z 2 ∧ qf z ≤ b2}
  have hCcl : IsClosed C :=
    (isClosed_le continuous_const (continuous_apply 2)).inter (isClosed_qf_le b2)
  have hCU : C ⊆ ⋃ j, U j := by
    intro z hz
    obtain ⟨j, hj⟩ := hUc z hz.1 (rad_le_of_qf_le hR hz.2)
    exact mem_iUnion.2 ⟨j, hj⟩
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    (I := 𝓘(ℝ, KWA3StaticSlices.SpatialPoint)) hCcl U hUo hCU
  have hfs : ∀ j, ContDiff ℝ ∞ (fun z => f j z) := fun j =>
    contMDiff_iff_contDiff.mp (f j).contMDiff
  let T : KWA3StaticSlices.SpatialPoint → ℝ := fun z =>
    ∑ j, f j z ^ 2 + negF z ^ 2 + farF R z ^ 2
  have hT : ContDiff ℝ ∞ T := by
    refine (ContDiff.add (ContDiff.sum fun j _ => (hfs j).pow 2) ?_).add ?_
    · exact ((Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_apply ℝ ℝ (2 : Fin 3)).neg).pow 2
    · exact ((Real.smoothTransition.contDiff (n := ⊤)).comp
        ((qf_contDiff.sub contDiff_const).div_const _)).pow 2
  have hTpos : ∀ z, 0 < T z := by
    intro z
    have e1 : 0 ≤ ∑ j, f j z ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
    by_cases hy : z 2 < 0
    · have : 0 < negF z := Real.smoothTransition.pos_of_pos (by linarith)
      have := sq_pos_of_pos this
      have := sq_nonneg (farF R z)
      show 0 < ∑ j, f j z ^ 2 + negF z ^ 2 + farF R z ^ 2
      linarith
    by_cases hq : b2 < qf z
    · have : 0 < farF R z := Real.smoothTransition.pos_of_pos (div_pos (by linarith) hb2pos)
      have := sq_pos_of_pos this
      have := sq_nonneg (negF z)
      show 0 < ∑ j, f j z ^ 2 + negF z ^ 2 + farF R z ^ 2
      linarith
    · have hzC : z ∈ C := ⟨le_of_not_lt hy, le_of_not_lt hq⟩
      have h1 : ∑ j, f j z = 1 := by
        rw [← finsum_eq_sum_of_fintype]; exact f.sum_eq_one hzC
      have hpos : 0 < ∑ j, f j z ^ 2 := by
        rcases e1.lt_or_eq with h | h
        · exact h
        · exfalso
          have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (f j z))).1 h.symm
          have : ∑ j, f j z = 0 :=
            Finset.sum_eq_zero fun j hj => pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (hall j hj)
          linarith
      have := sq_nonneg (negF z)
      have := sq_nonneg (farF R z)
      show 0 < ∑ j, f j z ^ 2 + negF z ^ 2 + farF R z ^ 2
      linarith
  have hsq : ContDiff ℝ ∞ (fun z => Real.sqrt (T z)) := hT.sqrt fun z => (hTpos z).ne'
  have hsqne : ∀ z, Real.sqrt (T z) ≠ 0 := fun z => (Real.sqrt_pos.2 (hTpos z)).ne'
  have hchi0 : ContDiff ℝ ∞ (chi0 R) := (contDiff_const.mul (sT_contDiff R)).cos
  refine ⟨chiInf R, fun j z => chi0 R z * f j z / Real.sqrt (T z), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (contDiff_const.mul (sT_contDiff R)).sin
  · intro j; exact (hchi0.mul (hfs j)).div hsq hsqne
  · intro z hz
    have hz2 : 0 ≤ z 2 := hz
    have hneg : negF z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    have hsum : ∑ j, (chi0 R z * f j z / Real.sqrt (T z)) ^ 2 = chi0 R z ^ 2 := by
      have hT0 : 0 ≤ T z := (hTpos z).le
      simp_rw [div_pow, mul_pow, Real.sq_sqrt hT0]
      rw [← Finset.sum_div, ← Finset.mul_sum]
      by_cases hq : qf z ≤ b2
      · have hfar : farF R z = 0 := Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hb2pos.le)
        have hTz : T z = ∑ j, f j z ^ 2 := by
          show ∑ j, f j z ^ 2 + negF z ^ 2 + farF R z ^ 2 = _
          rw [hneg, hfar]; ring
        rw [← hTz, mul_div_assoc, div_self (hTpos z).ne', mul_one]
      · rw [chi0_eq_zero hR (le_of_lt (lt_of_not_le hq))]; simp
    rw [hsum]
    unfold chiInf chi0
    exact Real.sin_sq_add_cos_sq _
  · have hsub : tsupport (chiInf R) ⊆ {z | (5 * R / 4) ^ 2 ≤ qf z} :=
      closure_minimal (fun z hz => by
        by_contra h
        exact hz (chiInf_eq_zero hR (le_of_lt (lt_of_not_le h))))
        (isClosed_le continuous_const qf_continuous)
    intro z hz
    have h' : (5 * R / 4) ^ 2 ≤ qf z := hsub hz
    show R < rad z
    rw [rad_eq, Real.lt_sqrt hR.le]
    nlinarith
  · intro z hz
    apply chiInf_eq_one hR
    have h0 := Real.sq_sqrt (qf_nonneg z)
    rw [rad_eq] at hz
    have : 0 ≤ 7 * R / 4 := by linarith
    nlinarith
  · intro j
    refine (closure_mono ?_).trans (hf j)
    intro z hz
    by_contra h0
    apply hz
    show chi0 R z * f j z / Real.sqrt (T z) = 0
    rw [show f j z = 0 from by simpa using h0]; simp
  · intro j
    have hsub : tsupport (fun z => chi0 R z * f j z / Real.sqrt (T z)) ⊆ {z | qf z ≤ b2} :=
      closure_minimal (fun z hz => by
        by_contra h
        apply hz
        show chi0 R z * f j z / Real.sqrt (T z) = 0
        rw [chi0_eq_zero hR (le_of_lt (lt_of_not_le h))]; simp) (isClosed_qf_le b2)
    intro z hz
    exact rad_le_of_qf_le hR (hsub hz)
  · refine tsupport_spatialGrad_subset _ _ (isClosed_qf_le b2) ?_ |>.trans ?_
    · intro z hz
      refine ⟨1, ?_⟩
      have hopen : IsOpen {w : KWA3StaticSlices.SpatialPoint | b2 < qf w} :=
        isOpen_lt continuous_const qf_continuous
      filter_upwards [hopen.mem_nhds (show b2 < qf z from lt_of_not_le hz)] with w hw
      exact chiInf_eq_one hR (le_of_lt hw)
    · intro z hz; exact ksetE_of_qf_le hR hz
  · intro j
    refine tsupport_spatialGrad_subset _ _ (isClosed_qf_le b2) ?_ |>.trans ?_
    · intro z hz
      refine ⟨0, ?_⟩
      have hopen : IsOpen {w : KWA3StaticSlices.SpatialPoint | b2 < qf w} :=
        isOpen_lt continuous_const qf_continuous
      filter_upwards [hopen.mem_nhds (show b2 < qf z from lt_of_not_le hz)] with w hw
      show chi0 R w * f j w / Real.sqrt (T w) = 0
      rw [chi0_eq_zero hR (le_of_lt hw)]; simp
    · intro z hz; exact ksetE_of_qf_le hR hz

/-- **S7\* (guarded, D1-corrected) proved from the named cover hypothesis.** -/
theorem s7 : S7 := fun _d _hd _hs R hR N U hU => s7Concl R hR N U hU

end KWEnergyStepC3S7Lean246

#print axioms KWEnergyStepC3S7Lean246.spatialGrad_eq_zero_of_eventually
#print axioms KWEnergyStepC3S7Lean246.tsupport_spatialGrad_subset
#print axioms KWEnergyStepC3S7Lean246.s7Concl
#print axioms KWEnergyStepC3S7Lean246.s7
