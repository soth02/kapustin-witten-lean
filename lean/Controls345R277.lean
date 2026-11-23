import JPrime345R277

/-! Controls for job static-sza-jprime-lean-311 (owned rebuild on JPrime345, job 345).
C1 (vector layer at `e_(0,0)`): the unrepaired tail identity `tailCLM v = Pi^T v + i0` (what `J0`
without the `N^2` fibre would need) fails at `v = e_(0,0)`, row `(1,0)`; the repaired one
(`tailCLM (N^2 v)`, what `J' = J2 muX J0` uses) holds there. -/

set_option autoImplicit false

noncomputable section

namespace KWJPrime345Controls

open KWSzaHxJ2282

/-- The basis vector `e_(0,0)` (270 R4). -/
def e00 : KWA3OutputL2.OutputValue := EuclideanSpace.single ((0 : Fin 8), (0 : Fin 3)) 1

theorem piT_e00_10 : piTCLM e00 ((1 : Fin 8), (0 : Fin 3)) = 1 := by
  rw [piTCLM_apply, nCLM_rows]
  simp [e00, sigN, epsN, EuclideanSpace.single_apply]

theorem tail_e00_10 : KWSzaHtail258.tailCLM e00 ((1 : Fin 8), (0 : Fin 3)) = 0 := by
  rw [KWSzaHtail258.tailCLM, LinearMap.coe_toContinuousLinearMap', KWSzaHtail258.tailLin_apply]
  simp [e00, KWSzaHtail258.piTsigma, KWSzaHtail258.piTeps, EuclideanSpace.single_apply]

/-- C1: unrepaired tail identity fails at `e_(0,0)` (entry `(1,0)`: `0 ≠ 1`). -/
theorem c1_unrepaired_e00 : KWSzaHtail258.tailCLM e00 ≠ piTCLM e00 := by
  intro h
  have h1 := congrArg (fun w : KWSzaHtail258.CValue => w ((1 : Fin 8), (0 : Fin 3))) h
  simp only [piT_e00_10, tail_e00_10] at h1
  exact zero_ne_one h1

/-- C1 pair: the repaired identity at the same vector (282 `tail_n2`). -/
theorem c1_repaired_e00 : KWSzaHtail258.tailCLM (n2CLM e00) = piTCLM e00 := tail_n2 e00

/-- C1 pair, entry `(1,0)` of the repaired side equals 1. -/
theorem c1_repaired_e00_10 :
    KWSzaHtail258.tailCLM (n2CLM e00) ((1 : Fin 8), (0 : Fin 3)) = 1 := by
  rw [c1_repaired_e00, piT_e00_10]

/-- C1 non-coincidence: `J' ≠ J0` would follow from nonvanishing; here the definitional pair
`Jp = J2 muX J0` is recorded. -/
theorem jp_def : KWJPrime345.Jp = KWSzaHxJ2282.J2 KWSeamm280.muX KWJPrime345.J0 := rfl

open MeasureTheory in
/-- Independence (L-3dddf7be0846): the proof-indexed `J0 = Classical.choose seamm_muX` is the
unique map with the 262 (b) fibre law, so `J' = J2 muX J0` does not depend on the choice. -/
theorem J0_unique (J : KWA3OutputL2.OutputL2 →ₗᵢ[ℝ]
      Lp (Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) 2 (volume : Measure ℝ))
    (hJ : ∀ f : KWA3OutputL2.OutputL2, ∀ᵐ t ∂(volume : Measure ℝ),
      (((J f : ℝ → Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) t :
          Lp KWA3OutputL2.OutputValue 2 KWSeamm280.muX) :
          KWSeamm280.X3 → KWA3OutputL2.OutputValue) =ᵐ[KWSeamm280.muX]
        fun x => (f : (Fin 4 → ℝ) → KWA3OutputL2.OutputValue) (KWSeamm280.eT.symm (t, x))) :
    J = KWJPrime345.J0 := by
  ext f
  filter_upwards [hJ f, KWJPrime345.J0_fibre f] with t h1 h2
  exact Lp.ext (h1.trans h2.symm)

end KWJPrime345Controls
