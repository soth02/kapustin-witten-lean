import Application531
import Bridge347

/-! Job bgb-gradbound-256-b7c0fd (planner unit kernel/006/BGB).
All-height weighted gradient bound `y |∂_j U| ≤ K` for the actual scalar field under `ValidData`
and `ScalarData`, by one application of the accepted Lean GT231 (`KWGT231Repair531.gt231`) per
point `p`, at radius `ρ = p 3 / 2`, to the constant shift `h = U d - log (p 3 * distanceProduct d p)`.
`M0` comes from S2 plus ratio bounds on the ball; `M2` from S1 (`lap_U_S1`), `Q ≤ dP²` and S2.
No Poisson import, no far-field barrier, no background witness. -/

set_option autoImplicit false

noncomputable section

namespace KWBGBGradBound256
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWHGradGT313

/-- Squared distance to the `j`-th root (the radicand of `distance`). -/
theorem distance_sq (d : Data) (j : Fin 2) (q : Point) :
    distance d j q ^ 2 = (q 1 - center d j) ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by
  unfold distance; rw [Real.sq_sqrt (by positivity)]

theorem distance_ge (d : Data) (j : Fin 2) (q : Point) (_hq : 0 < q 3) : q 3 ≤ distance d j q := by
  unfold distance
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (q 1 - center d j), sq_nonneg (q 2)])

theorem distance_nonneg (d : Data) (j : Fin 2) (q : Point) : 0 ≤ distance d j q :=
  Real.sqrt_nonneg _

/-- Ratio bounds for one root distance on the spatial ball of radius `p 3 / 2`. -/
theorem distance_ratio (d : Data) (j : Fin 2) (p q : Point) (hp : 0 < p 3)
    (hq : sdist2 p q ≤ (p 3 / 2) ^ 2) :
    distance d j q ≤ 2 * distance d j p ∧ distance d j p ≤ 2 * distance d j q := by
  have hp3 := distance_ge d j p hp
  have hsq := distance_sq d j p
  have hsq' := distance_sq d j q
  have h0 := distance_nonneg d j p
  have h0' := distance_nonneg d j q
  unfold sdist2 at hq
  have hw : (q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 + (q 3 - p 3) ^ 2 ≤ distance d j p ^ 2 / 4 := by
    nlinarith
  have e1 : q 1 - center d j = (p 1 - center d j) + (q 1 - p 1) := by ring
  have e2 : q 2 = p 2 + (q 2 - p 2) := by ring
  have e3 : q 3 = p 3 + (q 3 - p 3) := by ring
  have up : distance d j q ^ 2 ≤ 4 * distance d j p ^ 2 := by
    rw [hsq', hsq, e1, e2, e3]
    nlinarith [sq_nonneg (p 1 - center d j - (q 1 - p 1)), sq_nonneg (p 2 - (q 2 - p 2)),
      sq_nonneg (p 3 - (q 3 - p 3))]
  have lo : distance d j p ^ 2 ≤ 4 * distance d j q ^ 2 := by
    have f1 : p 1 - center d j = (q 1 - center d j) - (q 1 - p 1) := by ring
    have f2 : p 2 = q 2 - (q 2 - p 2) := by ring
    have f3 : p 3 = q 3 - (q 3 - p 3) := by ring
    have key : distance d j p ^ 2 ≤ 2 * distance d j q ^ 2 + 2 * (distance d j p ^ 2 / 4) := by
      have : distance d j p ^ 2 ≤ 2 * distance d j q ^ 2 +
          2 * ((q 1 - p 1) ^ 2 + (q 2 - p 2) ^ 2 + (q 3 - p 3) ^ 2) := by
        rw [hsq', hsq]
        nlinarith [sq_nonneg (q 1 - center d j + (q 1 - p 1)), sq_nonneg (q 2 + (q 2 - p 2)),
          sq_nonneg (q 3 + (q 3 - p 3))]
      linarith
    linarith
  constructor
  · nlinarith
  · nlinarith

theorem log_close {X Y k : ℝ} (hX : 0 < X) (hY : 0 < Y) (h1 : X ≤ k * Y) (h2 : Y ≤ k * X) :
    |Real.log X - Real.log Y| ≤ Real.log k := by
  have hk : 0 < k := by
    by_contra hk; push_neg at hk; nlinarith
  have a := Real.log_le_log hX h1
  have b := Real.log_le_log hY h2
  rw [Real.log_mul hk.ne' hY.ne'] at a
  rw [Real.log_mul hk.ne' hX.ne'] at b
  rw [abs_le]; constructor <;> linarith

theorem dP_pos (d : Data) (q : Point) (hq : 0 < q 3) : 0 < distanceProduct d q := by
  unfold distanceProduct
  exact mul_pos (lt_of_lt_of_le hq (distance_ge d 0 q hq)) (lt_of_lt_of_le hq (distance_ge d 1 q hq))

/-- The constant shift does not change `gradient`. -/
theorem gradient_sub_const (f : Point → ℝ) (c : ℝ) (j : Fin 3) :
    KWStaticKWReconstruction.gradient (fun q => f q - c) j = KWStaticKWReconstruction.gradient f j := by
  funext q
  unfold KWStaticKWReconstruction.gradient KWStaticKWDerivatives.coordDeriv KWStaticKWDerivatives.slice
  exact deriv_sub_const c

theorem lap_sub_const (f : Point → ℝ) (c : ℝ) (q : Point) : lap (fun r => f r - c) q = lap f q := by
  unfold lap; simp only [gradient_sub_const]

/-- `Q ≤ dP²` for the two-root potential. -/
theorem potential_le (d : Data) (q : Point) :
    KWPolynomialKWReconstruction.potential (roots d) (KWScalarCoordinateBridge.spatialPoint q) ≤
      distanceProduct d q ^ 2 := by
  have h0 := distance_sq d 0 q
  have h1 := distance_sq d 1 q
  have hc0 : center d 0 = d.a := by simp [center]
  have hc1 : center d 1 = -d.a := by simp [center]
  rw [hc0] at h0; rw [hc1] at h1
  have hQ : KWPolynomialKWReconstruction.potential (roots d) (KWScalarCoordinateBridge.spatialPoint q) =
      ((q 1 - d.a) ^ 2 + q 2 ^ 2) * ((q 1 - -d.a) ^ 2 + q 2 ^ 2) := by
    simp [KWPolynomialKWReconstruction.potential, KWPhysicalJetGeometry.planarPotential, roots,
      KWScalarCoordinateBridge.spatialPoint, Fin.prod_univ_two]
  rw [hQ, distanceProduct, mul_pow, h0, h1]
  have := sq_nonneg (q 3)
  have : 0 ≤ (q 1 - d.a) ^ 2 + q 2 ^ 2 := by positivity
  have : 0 ≤ (q 1 - -d.a) ^ 2 + q 2 ^ 2 := by positivity
  nlinarith

/-- Pointwise Laplacian bound from S1 and S2: `q3² |lap U| ≤ e^{2M}`. -/
theorem lap_bound (d : Data) (hs : ScalarData d) (M : ℝ)
    (hM : ∀ p ∈ halfSpace, |U d p - Real.log (p 3 * distanceProduct d p)| ≤ M)
    (q : Point) (hq : 0 < q 3) : q 3 ^ 2 * |lap (U d) q| ≤ Real.exp (2 * M) := by
  rw [KWHGradGIn347.lap_U_S1 d hs q hq, abs_neg]
  set Q := KWPolynomialKWReconstruction.potential (roots d) (KWScalarCoordinateBridge.spatialPoint q)
  have hQ0 : 0 ≤ Q := by
    simp only [Q, KWPolynomialKWReconstruction.potential, KWPhysicalJetGeometry.planarPotential]
    exact Finset.prod_nonneg (fun i _ => by positivity)
  have hQ : Q ≤ distanceProduct d q ^ 2 := potential_le d q
  have hX : 0 < q 3 * distanceProduct d q := mul_pos hq (dP_pos d q hq)
  set L := Real.log (q 3 * distanceProduct d q)
  have hL : Real.exp L = q 3 * distanceProduct d q := Real.exp_log hX
  have hS := abs_le.mp (hM q hq)
  have he : Real.exp (-2 * U d q) * (q 3 * distanceProduct d q) ^ 2 = Real.exp (-2 * (U d q - L)) := by
    rw [← hL, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hle : Real.exp (-2 * (U d q - L)) ≤ Real.exp (2 * M) := Real.exp_le_exp.mpr (by linarith)
  have hE := Real.exp_pos (-2 * U d q)
  rw [abs_of_nonneg (mul_nonneg hQ0 hE.le)]
  calc q 3 ^ 2 * (Q * Real.exp (-2 * U d q))
      ≤ q 3 ^ 2 * (distanceProduct d q ^ 2 * Real.exp (-2 * U d q)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right hQ hE.le
    _ = Real.exp (-2 * U d q) * (q 3 * distanceProduct d q) ^ 2 := by ring
    _ ≤ Real.exp (2 * M) := by rw [he]; exact hle

/-- Regularity of the constant shift on the GT231 cylinder (`3ρ/2`, `ρ = p 3 / 2`). -/
theorem shift_contDiffOn (d : Data) (hs : ScalarData d) (p : Point) (hp : 0 < p 3) (c : ℝ) :
    ContDiffOn ℝ 2 (fun q => U d q - c) {q | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2} := by
  have hlin : ContDiff ℝ 2 KWScalarCoordinateBridge.spatialPoint := by
    unfold KWScalarCoordinateBridge.spatialPoint
    exact (contDiff_apply ℝ ℝ (1 : Fin 4)).prodMk
      ((contDiff_apply ℝ ℝ (2 : Fin 4)).prodMk (contDiff_apply ℝ ℝ (3 : Fin 4)))
  have hmaps : Set.MapsTo KWScalarCoordinateBridge.spatialPoint
      {q | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2} scalarHalfSpace := by
    intro q hq
    simp only [Set.mem_setOf_eq, sdist2] at hq
    show 0 < q 3
    nlinarith [sq_nonneg (q 1 - p 1), sq_nonneg (q 2 - p 2)]
  have hU : ContDiffOn ℝ 2 (U d) {q | sdist2 p q < (3 * (p 3 / 2) / 2) ^ 2} :=
    ((hs.1.of_le (by first
      | exact_mod_cast (le_top : (2 : ℕ∞) ≤ ⊤)
      | exact WithTop.coe_le_coe.mpr le_top
      | simp
      | norm_cast)).comp hlin.contDiffOn hmaps)
  exact hU.sub contDiffOn_const

/-- Planner unit kernel/006/BGB, verbatim. -/
theorem grad_bound (d : KWTargetApproximation.Data) (hd : KWTargetApproximation.ValidData d)
    (hs : KWMinimumTarget.ScalarData d) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : KWTargetPerturbation.Point, 0 < p 3 → ∀ j : Fin 3,
      p 3 * |KWStaticKWReconstruction.gradient (KWTargetApproximation.U d) j p| ≤ K := by
  obtain ⟨M, hM0, hM⟩ := hs.2.2.1
  refine ⟨6 * (M + Real.log 8) + Real.exp (2 * M), by
    have := Real.log_nonneg (show (1:ℝ) ≤ 8 by norm_num); positivity, ?_⟩
  intro p hp j
  set y := p 3 with hy
  set c := Real.log (y * distanceProduct d p)
  have hXp : 0 < y * distanceProduct d p := mul_pos hp (dP_pos d p hp)
  -- `M0` on the ball of radius `y/2`
  have hM0b : ∀ q, sdist2 p q ≤ (y / 2) ^ 2 → |U d q - c| ≤ M + Real.log 8 := by
    intro q hq
    have hq3 : y / 2 ≤ q 3 ∧ q 3 ≤ 3 * y / 2 := by
      have : (q 3 - p 3) ^ 2 ≤ (y / 2) ^ 2 := by
        unfold sdist2 at hq; nlinarith [sq_nonneg (q 1 - p 1), sq_nonneg (q 2 - p 2)]
      have h2 := abs_le_of_sq_le_sq' this (by positivity)
      constructor <;> linarith [h2.1, h2.2]
    have hqpos : 0 < q 3 := by linarith
    have hXq : 0 < q 3 * distanceProduct d q := mul_pos hqpos (dP_pos d q hqpos)
    obtain ⟨a0, b0⟩ := distance_ratio d 0 p q hp hq
    obtain ⟨a1, b1⟩ := distance_ratio d 1 p q hp hq
    have n0p := distance_nonneg d 0 p; have n1p := distance_nonneg d 1 p
    have n0q := distance_nonneg d 0 q; have n1q := distance_nonneg d 1 q
    have r1 : q 3 * distanceProduct d q ≤ 8 * (y * distanceProduct d p) := by
      unfold distanceProduct
      have e : distance d 0 q * distance d 1 q ≤ (2 * distance d 0 p) * (2 * distance d 1 p) :=
        mul_le_mul a0 a1 n1q (by positivity)
      have : q 3 ≤ 2 * y := by linarith
      calc q 3 * (distance d 0 q * distance d 1 q)
          ≤ (2 * y) * ((2 * distance d 0 p) * (2 * distance d 1 p)) :=
            mul_le_mul this e (by positivity) (by positivity)
        _ = 8 * (y * (distance d 0 p * distance d 1 p)) := by ring
    have r2 : y * distanceProduct d p ≤ 8 * (q 3 * distanceProduct d q) := by
      unfold distanceProduct
      have e : distance d 0 p * distance d 1 p ≤ (2 * distance d 0 q) * (2 * distance d 1 q) :=
        mul_le_mul b0 b1 n1p (by positivity)
      have : y ≤ 2 * q 3 := by linarith
      calc y * (distance d 0 p * distance d 1 p)
          ≤ (2 * q 3) * ((2 * distance d 0 q) * (2 * distance d 1 q)) :=
            mul_le_mul this e (by positivity) (by positivity)
        _ = 8 * (q 3 * (distance d 0 q * distance d 1 q)) := by ring
    have hlog := log_close hXq hXp r1 r2
    have hS := hM q hqpos
    calc |U d q - c| = |(U d q - Real.log (q 3 * distanceProduct d q)) +
          (Real.log (q 3 * distanceProduct d q) - c)| := by ring_nf
      _ ≤ |U d q - Real.log (q 3 * distanceProduct d q)| +
          |Real.log (q 3 * distanceProduct d q) - c| := abs_add _ _
      _ ≤ M + Real.log 8 := add_le_add hS hlog
  -- `M2` on the same ball
  have hM2b : ∀ q, sdist2 p q ≤ (y / 2) ^ 2 →
      |lap (fun r => U d r - c) q| ≤ 4 * Real.exp (2 * M) / y ^ 2 := by
    intro q hq
    rw [lap_sub_const]
    have hq3 : y / 2 ≤ q 3 := by
      have : (q 3 - p 3) ^ 2 ≤ (y / 2) ^ 2 := by
        unfold sdist2 at hq; nlinarith [sq_nonneg (q 1 - p 1), sq_nonneg (q 2 - p 2)]
      nlinarith [sq_nonneg (q 3 - p 3 + y / 2)]
    have hqpos : 0 < q 3 := by linarith
    have hb := lap_bound d hs M hM q hqpos
    rw [le_div_iff₀ (by positivity)]
    have : y ^ 2 ≤ 4 * q 3 ^ 2 := by nlinarith
    nlinarith [abs_nonneg (lap (U d) q)]
  have hG := KWGT231Repair531.gt231 (fun q => U d q - c) p (y / 2) (M + Real.log 8)
    (4 * Real.exp (2 * M) / y ^ 2) (by positivity) (shift_contDiffOn d hs p hp c) hM0b hM2b j
  rw [gradient_sub_const] at hG
  have hfin : y * (3 / (y / 2) * (M + Real.log 8) + y / 2 / 2 * (4 * Real.exp (2 * M) / y ^ 2)) =
      6 * (M + Real.log 8) + Real.exp (2 * M) := by
    field_simp; ring
  calc y * |KWStaticKWReconstruction.gradient (U d) j p|
      ≤ y * (3 / (y / 2) * (M + Real.log 8) + y / 2 / 2 * (4 * Real.exp (2 * M) / y ^ 2)) :=
        mul_le_mul_of_nonneg_left hG hp.le
    _ = 6 * (M + Real.log 8) + Real.exp (2 * M) := hfin

end KWBGBGradBound256
