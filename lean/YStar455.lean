import WindowChi442

/-!
# Job 455 part (1): `YStarChi d` from S3 (uniform convergence on the compact lift of `closure Dp`)

The S3 function at height `y` over the boundary point `![0, x, w]` is definitionally `h0 d z` at `z = ![x, w, y]`
(`Pabs` reads only `q 1, q 2`, so `boundaryModulus` at height 0 equals `Pabs` at every height).
No `maxHeartbeats` option anywhere.
-/

set_option autoImplicit false

noncomputable section

namespace KWYStar455

open KWWindowChi442

/-- Boundary lift of a planar point (time coordinate 0). -/
def bLift (x : ℝ × ℝ) : KWTargetApproximation.BoundaryPoint := ![0, x.1, x.2]

theorem continuous_bLift : Continuous bLift := by
  refine continuous_pi (fun i => ?_)
  fin_cases i
  · exact continuous_const
  · exact continuous_fst
  · exact continuous_snd

theorem isBounded_disk (c : ℝ × ℝ) (r : ℝ) : Bornology.IsBounded (KWMargin378.disk c r) := by
  rw [Metric.isBounded_iff_subset_closedBall c]
  refine ⟨|r|, fun x hx => ?_⟩
  simp only [KWMargin378.disk, Set.mem_setOf_eq] at hx
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  constructor
  · exact sq_le_sq.1 (by nlinarith [sq_nonneg (x.2 - c.2), sq_nonneg (x.1 - c.1)])
  · exact sq_le_sq.1 (by nlinarith [sq_nonneg (x.2 - c.2), sq_nonneg (x.1 - c.1)])

theorem isCompact_closure_Dp (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) :
    IsCompact (closure (Dp d c ρ)) :=
  Metric.isCompact_of_isClosed_isBounded isClosed_closure (isBounded_disk _ _).closure

/-- The S3 integrand at the lifted point is `h0` (definitional). -/
theorem s3_fun_eq (d : KWTargetApproximation.Data) (z : KWA3StaticSlices.SpatialPoint) :
    KWTargetApproximation.U d (KWTargetApproximation.extendPoint (bLift (z 0, z 1)) (z 2)) -
        Real.log (z 2 * KWTargetApproximation.boundaryModulus d (bLift (z 0, z 1))) =
      KWHEntAtoms348.h0 d z := by
  have e1 : KWTargetApproximation.extendPoint (bLift (z 0, z 1)) (z 2) = KWA3StaticSlices.insertTime 0 z := by
    funext i; fin_cases i <;> rfl
  have e2 : KWTargetApproximation.boundaryModulus d (bLift (z 0, z 1)) =
      KWHEntAtoms348.Pabs d (KWA3StaticSlices.insertTime 0 z) := rfl
  rw [e1, e2]
  rfl

/-- Part (1), conditional form: S3 plus nonvanishing of the boundary modulus on `closure Dp` gives the y★ bound. -/
theorem yStar_of_pos (d : KWTargetApproximation.Data) (hS3 : KWMinimumTarget.S3 d) (c : ℝ × ℝ) (ρ : ℝ)
    (hpos : ∀ x ∈ closure (Dp d c ρ), 0 < KWTargetApproximation.boundaryModulus d (bLift x)) :
    ∃ ys : ℝ, 0 < ys ∧ ∀ z : KWA3StaticSlices.SpatialPoint, (z 0, z 1) ∈ Dp d c ρ → 0 < z 2 → z 2 < ys →
      |KWHEntAtoms348.h0 d z| ≤ tau := by
  set K := bLift '' closure (Dp d c ρ) with hKdef
  have hK : IsCompact K := (isCompact_closure_Dp d c ρ).image continuous_bLift
  have hsub : K ⊆ KWTargetBoundary.ordinaryBoundary d := by
    rintro _ ⟨x, hx, rfl⟩
    exact hpos x hx
  have hU := Metric.tendstoUniformlyOn_iff.1 (hS3 K hK hsub) tau tau_pos
  obtain ⟨ys, hys, hIoo⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hU
  refine ⟨ys, hys, fun z hz hz2 hzy => ?_⟩
  have hq : bLift (z 0, z 1) ∈ K := ⟨(z 0, z 1), subset_closure hz, rfl⟩
  have h1 := hIoo ⟨hz2, hzy⟩
  simp only [Set.mem_setOf_eq] at h1
  have h := h1 _ hq
  rw [s3_fun_eq, Real.dist_eq, zero_sub, abs_neg] at h
  exact h.le

/-- Closure of an open disk lies in the closed disk. -/
theorem closure_disk_sub (c : ℝ × ℝ) (R : ℝ) :
    ∀ x ∈ closure (KWMargin378.disk c R), (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ R ^ 2 := by
  intro x hx
  have hcl : IsClosed {x : ℝ × ℝ | (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ R ^ 2} :=
    isClosed_le (by fun_prop) continuous_const
  refine closure_minimal (fun y hy => ?_) hcl hx
  simp only [KWMargin378.disk, Set.mem_setOf_eq] at hy ⊢
  exact hy.le

/-- A root factor does not vanish at a point of a closed disk of radius `R` whose centre is farther than `R` from the root. -/
theorem factor_ne_zero_of (r c : ℝ × ℝ) (R : ℝ) (x : ℝ × ℝ) (hx : (x.1 - c.1) ^ 2 + (x.2 - c.2) ^ 2 ≤ R ^ 2)
    (hR : 0 ≤ R) (hD : R < ‖KWComplexRootPotential.factor r c.1 c.2‖) :
    KWComplexRootPotential.factor r x.1 x.2 ≠ 0 := by
  intro h0
  have h1 := KWMargin378.norm_factor_sq r x.1 x.2
  rw [h0, norm_zero] at h1
  have ha : (x.1 - r.1) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - r.1), sq_nonneg (x.2 - r.2)]
  have hb : (x.2 - r.2) ^ 2 = 0 := by nlinarith [sq_nonneg (x.1 - r.1), sq_nonneg (x.2 - r.2)]
  have ea : x.1 = r.1 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ha)
  have eb : x.2 = r.2 := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hb)
  have h2 := KWMargin378.norm_factor_sq r c.1 c.2
  rw [ea, eb] at hx
  have hn := norm_nonneg (KWComplexRootPotential.factor r c.1 c.2)
  nlinarith

/-- The boundary modulus at the lift of a point off both roots is positive. -/
theorem bm_pos (d : KWTargetApproximation.Data) (x : ℝ × ℝ)
    (h1 : KWComplexRootPotential.factor (d.a, 0) x.1 x.2 ≠ 0)
    (h2 : KWComplexRootPotential.factor (-d.a, 0) x.1 x.2 ≠ 0) :
    0 < KWTargetApproximation.boundaryModulus d (bLift x) := by
  have e : KWTargetApproximation.boundaryModulus d (bLift x) =
      Real.sqrt ((KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) x.1 x.2).re ^ 2 +
        (KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) x.1 x.2).im ^ 2) := rfl
  have hp : KWComplexRootPotential.polynomial (KWTargetApproximation.roots d) x.1 x.2 ≠ 0 := by
    simp [KWComplexRootPotential.polynomial, KWTargetApproximation.roots, h1, h2]
  have hn := Complex.normSq_pos.2 hp
  rw [Complex.normSq_apply] at hn
  rw [e]
  apply Real.sqrt_pos.2
  nlinarith

/-- Nonvanishing on `closure Dp` from `rootFree` (margin 378). -/
theorem bm_pos_closure (d : KWTargetApproximation.Data) (c : ℝ × ℝ) (ρ : ℝ) (hρ : 0 < ρ)
    (hrf : KWEnergyStepC3S11Lean245.rootFree d (KWMargin378.disk c ρ)) :
    ∀ x ∈ closure (Dp d c ρ), 0 < KWTargetApproximation.boundaryModulus d (bLift x) := by
  intro x hx
  have hm := KWMargin378.margin_pos d c ρ hρ hrf
  have hxR := closure_disk_sub c (ρ + KWMargin378.margin d c ρ / 2) x hx
  have e : KWMargin378.margin d c ρ = min ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖
      ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖ - ρ := rfl
  have hA := min_le_left ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖
      ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖
  have hB := min_le_right ‖KWComplexRootPotential.factor (d.a, 0) c.1 c.2‖
      ‖KWComplexRootPotential.factor (-d.a, 0) c.1 c.2‖
  exact bm_pos d x (factor_ne_zero_of (d.a, 0) c _ x hxR (by linarith) (by linarith))
    (factor_ne_zero_of (-d.a, 0) c _ x hxR (by linarith) (by linarith))

/-- Part (1): `YStarChi d` from `ScalarData d` (only its S3 conjunct is used). -/
theorem yStarChi (d : KWTargetApproximation.Data) (hsd : KWMinimumTarget.ScalarData d) : YStarChi d :=
  fun c ρ hρ hrf => yStar_of_pos d hsd.2.2.2 c ρ (bm_pos_closure d c ρ hρ hrf)

end KWYStar455
