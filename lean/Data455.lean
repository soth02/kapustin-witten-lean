import WindowChi442
import YStar455

/-!
# Job 455 part (2): `RData d D` from `ScalarSmooth d` and positivity of `Pabs` over `D`

`Pr`, `Pi` are the explicit real polynomials `x² - a² - w²`, `2 x w` of the two-root polynomial.
No `maxHeartbeats` option anywhere.
-/

set_option autoImplicit false

noncomputable section

namespace KWData455

theorem cd_apply (i : Fin 4) : ContDiff ℝ 2 (fun q : KWStaticKWDerivatives.Point => q i) := by
  first
  | exact contDiff_apply ℝ ℝ i
  | exact contDiff_apply i
  | exact (contDiff_pi.1 contDiff_id) i
  | fun_prop

theorem cd_poly (a : ℝ) :
    ContDiff ℝ 2 (fun q : KWStaticKWDerivatives.Point => (q 1 ^ 2 - a ^ 2 - q 2 ^ 2) ^ 2 + (2 * q 1 * q 2) ^ 2) :=
  (((((cd_apply 1).pow 2).sub contDiff_const).sub ((cd_apply 2).pow 2)).pow 2).add
    (((contDiff_const.mul (cd_apply 1)).mul (cd_apply 2)).pow 2)

theorem cd_triple :
    ContDiff ℝ 2 (fun q : KWStaticKWDerivatives.Point => ((q 1, q 2, q 3) : KWCoordinateLaplacian.Point)) :=
  (cd_apply 1).prod ((cd_apply 2).prod (cd_apply 3))

theorem pr_eq (d : KWTargetApproximation.Data) (q : KWStaticKWDerivatives.Point) :
    KWTargetApproximation.Pr d q = q 1 ^ 2 - d.a ^ 2 - q 2 ^ 2 := by
  simp [KWTargetApproximation.Pr, KWScalarCoordinateBridge.polyRe, KWComplexRootPotential.polynomial,
    KWTargetApproximation.roots, KWComplexRootPotential.factor] <;> ring

theorem pi_eq (d : KWTargetApproximation.Data) (q : KWStaticKWDerivatives.Point) :
    KWTargetApproximation.Pi d q = 2 * q 1 * q 2 := by
  simp [KWTargetApproximation.Pi, KWScalarCoordinateBridge.polyIm, KWComplexRootPotential.polynomial,
    KWTargetApproximation.roots, KWComplexRootPotential.factor] <;> ring

theorem pabs_eq (d : KWTargetApproximation.Data) :
    KWHEntAtoms348.Pabs d =
      fun q => Real.sqrt ((q 1 ^ 2 - d.a ^ 2 - q 2 ^ 2) ^ 2 + (2 * q 1 * q 2) ^ 2) := by
  funext q
  simp only [KWHEntAtoms348.Pabs, pr_eq, pi_eq]

/-- Part (2), conditional on positivity of `Pabs` over `D`: `RData d D` from `ScalarSmooth d`. -/
theorem rData_of_pos (d : KWTargetApproximation.Data) (hsm : KWMinimumTarget.ScalarSmooth d) (D : Set (ℝ × ℝ))
    (hpos : ∀ q : KWStaticKWDerivatives.Point, (q 1, q 2) ∈ D → 0 < KWHEntAtoms348.Pabs d q) :
    KWIntGrad377.RData d D := by
  refine fun q hq => ContDiffAt.contDiffWithinAt ?_
  obtain ⟨hq3, hqD⟩ := hq
  have hPq := hpos q hqD
  have hU : ContDiffAt ℝ 2 (KWTargetApproximation.U d) q := by
    have hopen : IsOpen KWMinimumTarget.scalarHalfSpace :=
      isOpen_lt continuous_const (continuous_snd.comp continuous_snd)
    have hmem : (q 1, q 2, q 3) ∈ KWMinimumTarget.scalarHalfSpace := hq3
    have hg : ContDiffAt ℝ 2 d.scalar (q 1, q 2, q 3) :=
      (hsm.contDiffAt (hopen.mem_nhds hmem)).of_le
        (by first | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤) | exact WithTop.coe_le_coe.2 le_top | simp [le_top])
    have hf : ContDiffAt ℝ 2
        (fun q : KWStaticKWDerivatives.Point => ((q 1, q 2, q 3) : KWCoordinateLaplacian.Point)) q :=
      cd_triple.contDiffAt
    have hc := hg.comp q hf
    exact hc
  have hPq' := hPq
  rw [pabs_eq] at hPq'
  have hs : ContDiffAt ℝ 2
      (fun q : KWStaticKWDerivatives.Point => Real.sqrt ((q 1 ^ 2 - d.a ^ 2 - q 2 ^ 2) ^ 2 + (2 * q 1 * q 2) ^ 2)) q :=
    ContDiffAt.sqrt (cd_poly d.a).contDiffAt (Real.sqrt_pos.1 hPq').ne'
  have h3 : ContDiffAt ℝ 2 (fun q : KWStaticKWDerivatives.Point => q 3) q :=
    (cd_apply 3).contDiffAt
  have hL : ContDiffAt ℝ 2 (fun q : KWStaticKWDerivatives.Point => Real.log (q 3 * KWHEntAtoms348.Pabs d q)) q := by
    rw [pabs_eq]
    exact (h3.mul hs).log (mul_pos hq3 hPq').ne'
  exact hU.sub hL

/-- Part (2): `RData d (Dp d c ρ)` on every root-free disk, from `ScalarData d`. -/
theorem rDataChi (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d) (c : ℝ × ℝ) (ρ : ℝ)
    (hρ : 0 < ρ) (hrf : KWEnergyStepC3S11Lean245.rootFree d (KWMargin378.disk c ρ)) :
    KWIntGrad377.RData d (KWWindowChi442.Dp d c ρ) :=
  rData_of_pos d hsd.1 _ (fun q hq =>
    KWYStar455.bm_pos_closure d c ρ hρ hrf (q 1, q 2) (subset_closure hq))

/-- Named residual (part (3), not proved): the RPde row of 428 B8 on every root-free `Dp`. -/
def RPdeChi (d : KWTargetApproximation.Data) : Prop :=
  ∀ (c : ℝ × ℝ) (ρ : ℝ), 0 < ρ → KWEnergyStepC3S11Lean245.rootFree d (KWMargin378.disk c ρ) →
    KWIntGrad377.RPde d (KWWindowChi442.Dp d c ρ)

theorem dataChi_of_rPde (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (hP : RPdeChi d) : KWWindowChi442.DataChi d :=
  fun c ρ hρ hrf => ⟨rDataChi d hsd c ρ hρ hrf, hP c ρ hρ hrf⟩

/-- Converse (L-26ebded9ae2d): under `ScalarData d`, `DataChi d` gives `RPdeChi d`, so `RPdeChi d ↔ DataChi d`. -/
theorem rPde_of_dataChi (d : KWTargetApproximation.Data) (hD : KWWindowChi442.DataChi d) : RPdeChi d :=
  fun c ρ hρ hrf => (hD c ρ hρ hrf).2

/-- (i-) export: `AOTyped d` from `ScalarData d`, `GT231` and the one named Prop `RPdeChi d`. -/
theorem aoTyped_of_gt231_rPde (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d)
    (hGT : KWHGradGT313.GT231) (hP : RPdeChi d) : KWEnergyStepC3S11Lean245.AOTyped d :=
  KWWindowChi442.aoTyped_of_gt231_yStar_data d hsd hGT (KWYStar455.yStarChi d hsd) (dataChi_of_rPde d hsd hP)

end KWData455
