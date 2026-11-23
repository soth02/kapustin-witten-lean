import Carriers268
import Mathlib.Analysis.Calculus.Deriv.Pi
/-! Job 268 M3: a nonzero `OrdinaryDomainData (Omega264 0) lam wit` witness at 264's datum
(Qstar = closedBall 0 1 in the sup norm, Omega n = {boundaryPoint p ∈ Qstar ∧ p 3 ∈ Icc (1/4) (1/2)}, N = 1,
wit = (φ • E, 0) with φ a smooth bump supported in the sup ball of radius 1/40 about (0,0,0,11/30)),
and C5: the periodic T257 makes this witness violate GLAt. -/
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Classical

namespace KWMW268W
open KWTargetPerturbation KWA3OrdinaryParametrix KWMW268

def Qstar264 : Set KWTargetApproximation.BoundaryPoint := closedBall 0 1
def Omega264 (_n : ℕ) : Set Point :=
  {p | KWTargetApproximation.boundaryPoint p ∈ Qstar264 ∧ p 3 ∈ Icc (1/4 : ℝ) (1/2)}

noncomputable def c0 : Point := fun i => if i = 3 then 11/30 else 0
noncomputable def bump : ContDiffBump c0 := ⟨1/80, 1/40, by norm_num, by norm_num⟩
noncomputable def E : KWStaticKWAlgebra.Fields := Classical.choose (exists_ne (0 : KWStaticKWAlgebra.Fields))
theorem E_ne : E ≠ 0 := Classical.choose_spec (exists_ne (0 : KWStaticKWAlgebra.Fields))

/-- The witness correction `(φ • E, 0)`. -/
noncomputable def wit : Correction := (fun p => (bump p) • E, 0)

theorem coord_near {p : Point} (h : p ∈ closedBall c0 (1/40)) (i : Fin 4) : |p i - c0 i| ≤ 1/40 := by
  have := dist_le_pi_dist p c0 i
  rw [Real.dist_eq] at this
  exact this.trans (mem_closedBall.mp h)

theorem mem_Omega {p : Point} (h : p ∈ closedBall c0 (1/40)) : p ∈ Omega264 0 := by
  have h0 := coord_near h 0; have h1 := coord_near h 1; have h2 := coord_near h 2; have h3 := coord_near h 3
  have e0 : c0 0 = 0 := by unfold c0; rw [if_neg (by decide)]
  have e1 : c0 1 = 0 := by unfold c0; rw [if_neg (by decide)]
  have e2 : c0 2 = 0 := by unfold c0; rw [if_neg (by decide)]
  have e3 : c0 3 = 11/30 := by unfold c0; rw [if_pos rfl]
  rw [e0, sub_zero] at h0; rw [e1, sub_zero] at h1; rw [e2, sub_zero] at h2; rw [e3] at h3
  refine ⟨?_, ?_⟩
  · show KWTargetApproximation.boundaryPoint p ∈ closedBall (0 : KWTargetApproximation.BoundaryPoint) 1
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    fin_cases j <;> simp [KWTargetApproximation.boundaryPoint, Real.norm_eq_abs] <;> linarith [abs_nonneg (p 0)]
  · rw [abs_le] at h3
    constructor <;> linarith [h3.1, h3.2]

theorem y_near {p : Point} (h : p ∈ closedBall c0 (1/40)) : 1/4 ≤ p 3 := by
  have h3 := coord_near h 3
  simp only [c0] at h3; norm_num at h3
  rw [abs_le] at h3; linarith [h3.1]

theorem bump_zero {p : Point} (h : p ∉ closedBall c0 (1/40)) : bump p = 0 := by
  apply Function.nmem_support.mp
  rw [ContDiffBump.support_eq]
  exact fun hb => h (ball_subset_closedBall hb)

theorem cv_zero {p : Point} (h : p ∉ closedBall c0 (1/40)) : correctionValue wit p = 0 := by
  simp [correctionValue, wit, bump_zero h]

theorem wit_smooth : SmoothCorrection wit := by
  unfold SmoothCorrection
  exact ((bump.contDiff.smul contDiff_const).prodMk contDiff_const).contDiffOn

theorem wit_supported : SupportedInHalfSpace (Omega264 0) (correctionValue wit) :=
  fun p _ hp => cv_zero (fun hb => hp (mem_Omega hb))

theorem wit_tangential : CompactTangentialSupport (correctionValue wit) :=
  ⟨Qstar264, isCompact_closedBall 0 1, fun p _ hp => cv_zero (fun hb => hp (mem_Omega hb).1)⟩

theorem c0_half : c0 ∈ halfSpace := by show (0:ℝ) < c0 3; simp [c0]

theorem wit_nonzero : correctionValue wit c0 ≠ 0 := by
  have h1 : bump c0 = 1 := bump.one_of_mem_closedBall (mem_closedBall_self (by norm_num [bump]))
  intro h
  apply E_ne
  have := congrArg Prod.fst h
  simpa [correctionValue, wit, h1] using this

/-- `coordDeriv` agrees with `fderiv` on the coordinate vector for differentiable scalars. -/
theorem coordDeriv_eq_fderiv {f : Point → ℝ} (hf : Differentiable ℝ f) (p : Point) (axis : Fin 4) :
    KWStaticKWDerivatives.coordDeriv f p axis = fderiv ℝ f p (Pi.single axis 1) := by
  unfold KWStaticKWDerivatives.coordDeriv KWStaticKWDerivatives.slice
  have h := (hf (Function.update p axis (p axis))).hasFDerivAt.comp_hasDerivAt (p axis)
    (hasDerivAt_update p axis (p axis))
  rw [Function.update_eq_self] at h
  exact h.deriv

/-- Scalar components of the witness. -/
noncomputable def φ (i : Fin 4) (k : Fin 3) (q : Point) : ℝ := bump q * E i k

theorem φ_contDiff (i : Fin 4) (k : Fin 3) : ContDiff ℝ 1 (φ i k) :=
  bump.contDiff.mul contDiff_const

theorem φ_diff (i : Fin 4) (k : Fin 3) : Differentiable ℝ (φ i k) :=
  (φ_contDiff i k).differentiable le_rfl

/-- The witness jet with `fderiv` in place of `coordDeriv`. -/
noncomputable def J (p : Point) : ℝ :=
  ∑ i : Fin 4, ∑ k : Fin 3, ((φ i k p) ^ 2 + ∑ axis : Fin 4, (p 3 * fderiv ℝ (φ i k) p (Pi.single axis 1)) ^ 2)

theorem jet_zero_part (p : Point) : KWA3WeightedDomainEntry.scaledFieldJetSquare (0 : Field) p = 0 := by
  have hs : ∀ x, KWStaticKWDerivatives.slice (fun _ : Point => (0:ℝ)) p x = fun _ => 0 := fun x => rfl
  simp [hs, KWA3WeightedDomainEntry.scaledFieldJetSquare, KWStaticKWDerivatives.coordDeriv,
    KWStaticKWDerivatives.slice]

theorem jet_eq (p : Point) : KWA3WeightedDomainEntry.scaledFirstJetSquare wit p = J p := by
  unfold KWA3WeightedDomainEntry.scaledFirstJetSquare
  rw [show wit.2 = (0 : Field) from rfl, jet_zero_part, add_zero]
  unfold KWA3WeightedDomainEntry.scaledFieldJetSquare J
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  have hw : (fun q => wit.1 q i k) = φ i k := by funext q; simp [wit, φ]
  rw [hw]
  simp only [coordDeriv_eq_fderiv (φ_diff i k)]
  rfl

theorem J_cont : Continuous J := by
  unfold J
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun k _ => ?_
  have hc := (φ_contDiff i k).continuous
  have hd : Continuous (fderiv ℝ (φ i k)) := (φ_contDiff i k).continuous_fderiv le_rfl
  exact (hc.pow 2).add (continuous_finset_sum _ fun axis _ =>
    ((continuous_apply 3).mul (hd.clm_apply continuous_const)).pow 2)

theorem J_zero {p : Point} (h : p ∉ closedBall c0 (1/40)) : J p = 0 := by
  have hts : p ∉ tsupport bump := by rw [ContDiffBump.tsupport_eq]; exact h
  unfold J
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
  have hphi : φ i k p = 0 := by simp [φ, bump_zero h]
  have hts' : p ∉ tsupport (φ i k) := fun hp => hts (tsupport_mul_subset_left hp)
  have hfd : fderiv ℝ (φ i k) p = 0 := by
    by_contra hne
    exact hts' (support_fderiv_subset ℝ hne)
  simp [hphi, hfd]

theorem J_cpt : HasCompactSupport J :=
  HasCompactSupport.intro (isCompact_closedBall c0 (1/40)) fun p hp => J_zero hp

/-- The weight made continuous: `max(y, 1/4)^(-2λ-1)`. -/
noncomputable def G (lam : ℝ) (p : Point) : ℝ := (max (p 3) (1/4)) ^ (-2 * lam - 1) * J p

theorem density_eq (lam : ℝ) (p : Point) :
    KWA3WeightedDomainEntry.ordinaryWeightedDensity lam wit p = G lam p := by
  unfold KWA3WeightedDomainEntry.ordinaryWeightedDensity G
  rw [jet_eq]
  by_cases h : p ∈ closedBall c0 (1/40)
  · rw [max_eq_left (y_near h)]
  · rw [J_zero h]; simp

theorem G_integrable (lam : ℝ) : Integrable (G lam) := by
  have hw : Continuous fun p : Point => (max (p 3) (1/4)) ^ (-2 * lam - 1) :=
    ((continuous_apply 3).max continuous_const).rpow_const fun p =>
      Or.inl (ne_of_gt (lt_of_lt_of_le (by norm_num) (le_max_right _ _)))
  exact (hw.mul J_cont).integrable_of_hasCompactSupport (J_cpt.mul_left)

theorem wit_integral (lam : ℝ) : KWA3WeightedDomainEntry.ordinaryWeightedIntegral lam 1 wit < ⊤ := by
  unfold KWA3WeightedDomainEntry.ordinaryWeightedIntegral
  simp only [density_eq]
  exact lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (G_integrable lam).lintegral_lt_top

/-- M3: the nonzero admissible datum of 264 (c). -/
theorem wit_domainData (lam : ℝ) : OrdinaryDomainData (Omega264 0) lam wit :=
  ⟨wit_smooth, wit_supported, wit_tangential, wit_integral lam⟩

theorem M3_witness (lam : ℝ) : ∃ w : Correction, OrdinaryDomainData (Omega264 0) lam w ∧
    ∃ p ∈ halfSpace, correctionValue w p ≠ 0 :=
  ⟨wit, wit_domainData lam, c0, c0_half, wit_nonzero⟩

/-- C5: the periodic realization `T257` makes the M3 witness violate `GLAt` (257 R1 recompiled). -/
theorem c5_periodic_breaks (Lm : KWMW257.MState →ₗ[ℝ] KWMW257.MSource)
    (Gm : KWMW257.MSource →ₗ[ℝ] KWMW257.MState) (lam : ℝ) :
    ¬ KWFinal233.GLAt lam Omega264 1 (KWMW248.Gt (KWMW257.D257 Lm Gm)) (KWMW248.R1t (KWMW257.D257 Lm Gm)) := by
  intro hGL
  have e := KWMW257Review.gl257_forces_periodic Lm Gm lam Omega264 1 hGL 0 (by norm_num) wit
    (wit_domainData lam) c0 c0_half
  have hsh : KWMW257Review.sh c0 ∉ closedBall c0 (1/40) := by
    intro hb
    have := coord_near hb 0
    simp [KWMW257Review.sh, KWMW257Review.e0, c0] at this
    norm_num at this
  rw [cv_zero hsh] at e
  exact wit_nonzero e.symm

/-- C2 (zero elements) for the three carriers. -/
theorem zero_mem_Xlam (k : ℕ) (lam : ℝ) : (0 : MState k) ∈ Xlam k lam := by
  refine ⟨?_, ?_⟩
  · rw [map_zero]; exact differentiableOn_const 0
  · simp [weightedDensity, scaledJet, map_zero]

theorem zero_mem_Kset (k : ℕ) (Lm : MState k →ₗ[ℝ] MSource k) (lam : ℝ) : (0 : MState k) ∈ Kset k Lm lam :=
  ⟨zero_mem_Xlam k lam, map_zero Lm⟩

end KWMW268W

#print axioms KWMW268W.wit_domainData
#print axioms KWMW268W.M3_witness
#print axioms KWMW268W.c5_periodic_breaks
#print axioms KWMW268W.zero_mem_Kset
