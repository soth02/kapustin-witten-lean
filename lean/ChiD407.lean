import Seam407

/-!
# Job 407 (b): a Lean `chi_D` and the smooth cut-off phase `chi_D * thetaD`

`chi_D` is a Mathlib `ContDiffBump` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` (so its balls are the round
disks of 378's `disk`), centred at `c`, with `rIn = rho + m/4`, `rOut = rho + m/2`, `m = margin d c rho`.
`thetaD` is singular only where a factor `q` leaves the slit plane, i.e. only outside `disk c (rho + m)`
(378 margin); `chi_D` vanishes off the closed disk of radius `rho + m/2`, so `chi_D * thetaD` is globally smooth.
-/

set_option autoImplicit false

noncomputable section

namespace KWChiD407

open KWA3StaticSlices KWHEntAtoms348 KWR3Grad360 KWMargin378 KWTheta398 KWGrad398 KWSeam407 Complex

/-- The planar point `(x.1, x.2)` as a vector of the Euclidean plane. -/
def E (x : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x.1, x.2]

theorem E_contDiff : ContDiff ℝ (⊤ : ℕ∞) E := by
  have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ × ℝ => (![x.1, x.2] : Fin 2 → ℝ)) := by
    refine contDiff_pi.2 fun i => ?_
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp h

theorem dist_E (x c : ℝ × ℝ) : dist (E x) (E c) = Real.sqrt ((x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
  rfl

/-- The bump behind `chi_D`: centre `c`, `rIn = rho + m/4`, `rOut = rho + m/2`. -/
def bumpD (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) : ContDiffBump (E c) where
  rIn := ρ + margin d c ρ / 4
  rOut := ρ + margin d c ρ / 2
  rIn_pos := by have := margin_pos d c ρ hρ hrf; linarith
  rIn_lt_rOut := by have := margin_pos d c ρ hρ hrf; linarith

theorem bumpD_rIn (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) :
    (bumpD d c ρ hρ hrf).rIn = ρ + margin d c ρ / 4 := rfl

theorem bumpD_rOut (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) :
    (bumpD d c ρ hρ hrf).rOut = ρ + margin d c ρ / 2 := rfl

/-- **`chi_D`** on the plane. -/
def chiD (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) : ℝ × ℝ → ℝ :=
  fun x => bumpD d c ρ hρ hrf (E x)

/-- `chi_D = 1` on `B(c, rho + m/4)`. -/
theorem chiD_one (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) :
    ∀ x ∈ disk c (ρ + margin d c ρ / 4), chiD d c ρ hρ hrf x = 1 := by
  intro x hx
  have hm := margin_pos d c ρ hρ hrf
  have hx' : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < (ρ + margin d c ρ / 4) ^ 2 := hx
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_E]
  show _ ≤ ρ + margin d c ρ / 4
  calc Real.sqrt ((x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2) ≤ Real.sqrt ((ρ + margin d c ρ / 4) ^ 2) :=
        Real.sqrt_le_sqrt hx'.le
    _ = ρ + margin d c ρ / 4 := Real.sqrt_sq (by linarith)

/-- `chi_D = 0` off the open disk of radius `rho + m/2`. -/
theorem chiD_zero (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) (x : ℝ × ℝ)
    (hx : (ρ + margin d c ρ / 2) ^ 2 ≤ (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2) :
    chiD d c ρ hρ hrf x = 0 := by
  apply ContDiffBump.zero_of_le_dist
  rw [dist_E]
  show ρ + margin d c ρ / 2 ≤ _
  exact (le_abs_self _).trans (Real.abs_le_sqrt hx)

/-- Support of `chi_D` inside `B(c, rho + m/2)`. -/
theorem chiD_support (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) :
    Function.support (chiD d c ρ hρ hrf) ⊆ disk c (ρ + margin d c ρ / 2) := by
  intro x hx
  by_contra h
  have h' : ¬ ((x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 < (ρ + margin d c ρ / 2) ^ 2) := h
  exact hx (chiD_zero d c ρ hρ hrf x (not_lt.1 h'))

/-- Both roots lie at distance `≥ rho + m` from `c`, so `B(c, rho + 3m/4)` (containing the support) is root-free. -/
theorem factor_gt (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) :
    ρ + 3 * margin d c ρ / 4 < ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖ ∧
      ρ + 3 * margin d c ρ / 4 < ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖ := by
  have hm := margin_pos d c ρ hρ hrf
  have hmdef : margin d c ρ = min ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖
    ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖ - ρ := rfl
  have h1 := min_le_left ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖
    ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖
  have h2 := min_le_right ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖
    ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖
  constructor <;> linarith

theorem chiD_contDiff (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) :
    ContDiff ℝ (⊤ : ℕ∞) (chiD d c ρ hρ hrf) :=
  (bumpD d c ρ hρ hrf).contDiff.comp E_contDiff

theorem pair_contDiff : ContDiff ℝ (⊤ : ℕ∞) (fun z : SpatialPoint => (z 0, z 1)) := by
  exact (contDiff_apply ℝ ℝ (0 : Fin 3)).prodMk (contDiff_apply ℝ ℝ (1 : Fin 3))

theorem q_contDiff (r c : ℝ × ℝ) : ContDiff ℝ (⊤ : ℕ∞) (q r c) := by
  unfold q KWComplexRootPotential.factor
  have h0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : SpatialPoint => ((z 0 - r.1 : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ (0 : Fin 3)).sub contDiff_const)
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun z : SpatialPoint => ((z 1 - r.2 : ℝ) : ℂ)) :=
    ofRealCLM.contDiff.comp ((contDiff_apply ℝ ℝ (1 : Fin 3)).sub contDiff_const)
  exact (h0.add (contDiff_const.mul h1)).div_const _

theorem arg_q_contDiffAt (r c : ℝ × ℝ) (z : SpatialPoint) (h : q r c z ∈ slitPlane) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun w => arg (q r c w)) z := by
  have hl : ContDiffAt ℝ (⊤ : ℕ∞) Complex.log (q r c z) := (Complex.contDiffAt_log h).restrict_scalars ℝ
  have hc := (Complex.imCLM.contDiff.contDiffAt (x := log (q r c z))).comp z
    (hl.comp z (q_contDiff r c).contDiffAt)
  refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  simp [Complex.log_im]

theorem thetaD_contDiffAt (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) (z : SpatialPoint)
    (hz : (z 0, z 1) ∈ disk c (ρ + 3 * margin d c ρ / 4)) :
    ContDiffAt ℝ (⊤ : ℕ∞) (thetaD d c) z := by
  have hm := margin_pos d c ρ hρ hrf
  obtain ⟨h1, h2⟩ := factor_gt d c ρ hρ hrf
  have s1 := q_slit (d.a, 0) c _ (by linarith) h1 z hz
  have s2 := q_slit (-d.a, 0) c _ (by linarith) h2 z hz
  unfold thetaD
  exact (contDiffAt_const.add (arg_q_contDiffAt _ c z s1)).add (arg_q_contDiffAt _ c z s2)

/-- 295's cut-off phase `theta_D = chi_D * phi_D` at the typed `chi_D`. -/
def thetaChi (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) : SpatialPoint → ℝ :=
  fun z => chiD d c ρ hρ hrf (z 0, z 1) * thetaD d c z

/-- **(b) global smoothness** `ContDiff ℝ ⊤ (chi_D * thetaD)` (HTheta's clause, AOTyped253.lean:68-70). -/
theorem thetaChi_contDiff (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) :
    ContDiff ℝ (⊤ : ℕ∞) (thetaChi d c ρ hρ hrf) := by
  have hm := margin_pos d c ρ hρ hrf
  have hchi : ContDiff ℝ (⊤ : ℕ∞) (fun z : SpatialPoint => chiD d c ρ hρ hrf (z 0, z 1)) :=
    (chiD_contDiff d c ρ hρ hrf).comp pair_contDiff
  unfold thetaChi
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : (z 0 - c.1) ^ 2 + (z 1 - c.2) ^ 2 < (ρ + 3 * margin d c ρ / 4) ^ 2
  · exact hchi.contDiffAt.mul (thetaD_contDiffAt d c ρ hρ hrf z hz)
  · have hU : IsOpen {w : SpatialPoint | (ρ + margin d c ρ / 2) ^ 2 < (w 0 - c.1) ^ 2 + (w 1 - c.2) ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    have hlt : (ρ + margin d c ρ / 2) ^ 2 < (ρ + 3 * margin d c ρ / 4) ^ 2 := by nlinarith
    have hzU : z ∈ {w : SpatialPoint | (ρ + margin d c ρ / 2) ^ 2 < (w 0 - c.1) ^ 2 + (w 1 - c.2) ^ 2} := by
      show (ρ + margin d c ρ / 2) ^ 2 < (z 0 - c.1) ^ 2 + (z 1 - c.2) ^ 2
      linarith [not_lt.1 hz]
    refine (contDiffAt_const : ContDiffAt ℝ (⊤ : ℕ∞) (fun _ : SpatialPoint => (0 : ℝ)) z).congr_of_eventuallyEq ?_
    filter_upwards [hU.mem_nhds hzU] with w hw
    have hw' : (ρ + margin d c ρ / 2) ^ 2 < (w 0 - c.1) ^ 2 + (w 1 - c.2) ^ 2 := hw
    show chiD d c ρ hρ hrf (w 0, w 1) * thetaD d c w = 0
    rw [chiD_zero d c ρ hρ hrf (w 0, w 1) hw'.le, zero_mul]

/-- `chi_D * thetaD = thetaD` on the open disk `B(c, rho + m/4)` (so 398's `transfer` applies). -/
theorem thetaChi_eq (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) (z : SpatialPoint)
    (hz : (z 0, z 1) ∈ disk c (ρ + margin d c ρ / 4)) : thetaChi d c ρ hρ hrf z = thetaD d c z := by
  show chiD d c ρ hρ hrf (z 0, z 1) * thetaD d c z = thetaD d c z
  rw [chiD_one d c ρ hρ hrf _ hz, one_mul]

/-- ThetaBranch/GBound at `chi_D * thetaD`, by the re-homed `transfer`. -/
theorem thetaChi_rows (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (disk c ρ)) (r : ℝ) :
    ThetaBranch d (disk c ρ) r (thetaChi d c ρ hρ hrf) ∧
      GBound (disk c ρ) r (gSlot (thetaChi d c ρ hρ hrf)) (2 * Real.sqrt 2 / margin d c ρ) :=
  transfer d c ρ hρ hrf _ (disk_open c _) (disk_sub c ρ _ hρ (margin_pos d c ρ hρ hrf)) _
    (thetaChi_eq d c ρ hρ hrf) r

end KWChiD407
