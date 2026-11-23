import CAngularCoreShell

/-! # Eighth batch, helper B: the actual coordinate derivative of the core shell lift

For `hv : SliceCore v`, sampling radius `R`, slot `s`, a point `q` of positive height with shell
radius `ρ = rad q` and direction `u = dirOf q hq`, the literal coordinate derivative
`spatialCoordDeriv (coreShell v R s) q j = deriv (fun t => coreShell v R s (update q j t)) (q j)`
equals

    η₀'(ρ) · u_j · valueOutput v R u s  +  η₀(ρ)/ρ · angularOutput v R u (inl (s, j)).

One real variable throughout: near `q j` the coordinate line stays at positive height, where the
lift is the local expression `η₀ (rad ·) * sliceCoefficient v (rescale R ·) s`; the radius along the
line has derivative `q j / ρ`, the rescaled point has velocity `ρ⁻¹ • coords (R • projTangent u e_j)`,
and the angular term is that velocity fed to the differential — literally `ρ⁻¹ · angularDeriv`, by
linearity, with the sampling radius `R` untouched inside `angularDeriv`.  No global smoothness or
support theorem is used. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularCoreShell

open MeasureTheory Measure Set Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWAngularCarrier KWValueCarrier KWAngularShellLift KWRegularityImports
open scoped ContDiff ENNReal Classical

variable {v : SliceCorrection}

/-! ## The coordinate line -/

/-- Along the `j`-th coordinate line the sum of squares has derivative `2 q_j`. -/
theorem hasDerivAt_sumSq_update (q : SpatialPoint) (j : Fin 3) (c : ℝ) :
    HasDerivAt (fun t : ℝ => ∑ i : Fin 3, (Function.update q j t i) ^ 2) (2 * c) c := by
  have h : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      HasDerivAt (fun t : ℝ => (Function.update q j t i) ^ 2)
        (if i = j then 2 * c else 0) c := by
    intro i _
    by_cases hij : i = j
    · subst hij
      simp only [Function.update_self, if_true]
      simpa using hasDerivAt_pow 2 c
    · simp only [Function.update_of_ne hij, if_neg hij]
      exact hasDerivAt_const c _
  have := HasDerivAt.sum h
  simpa [Finset.sum_ite_eq'] using this

/-- Along the `j`-th coordinate line the Euclidean radius has derivative `q_j / rad q`. -/
theorem hasDerivAt_rad_update (q : SpatialPoint) (j : Fin 3) (hq : 0 < rad q) :
    HasDerivAt (fun t : ℝ => rad (Function.update q j t)) (q j / rad q) (q j) := by
  have hS := hasDerivAt_sumSq_update q j (q j)
  have hne : (∑ i : Fin 3, (Function.update q j (q j) i) ^ 2) ≠ 0 := by
    rw [Function.update_eq_self]
    exact (sumSq_pos_of_rad_pos hq).ne'
  have h := hS.sqrt hne
  rw [Function.update_eq_self] at h
  have h2 : HasDerivAt (fun t : ℝ => rad (Function.update q j t)) (2 * q j / (2 * rad q)) (q j) := h
  rw [mul_div_mul_left _ _ (two_ne_zero)] at h2
  exact h2

/-- Along the line, the coordinate line stays at positive height near `q j`. -/
theorem eventually_update_height_pos (q : SpatialPoint) (hq : 0 < q 2) (j : Fin 3) :
    ∀ᶠ t in 𝓝 (q j), 0 < Function.update q j t 2 := by
  by_cases hj : j = 2
  · subst hj
    simp only [Function.update_self]
    exact eventually_gt_nhds hq
  · simp only [Function.update_of_ne (Ne.symm hj)]
    exact Eventually.of_forall (fun _ => hq)

/-- The velocity of the rescaled point along the line is `ρ⁻¹ • coords (R • P_u e_j)`. -/
theorem hasDerivAt_rescale_update (R : ℝ) (q : SpatialPoint) (hq : 0 < q 2) (j : Fin 3) :
    HasDerivAt (fun t : ℝ => rescale R (Function.update q j t))
      ((rad q)⁻¹ • coords (R • projTangent (dirOf q hq) (EuclideanSpace.single j 1))) (q j) := by
  have hρ : 0 < rad q := rad_pos_of_height hq
  have hrad := hasDerivAt_rad_update q j hρ
  have hinv : HasDerivAt (fun t : ℝ => (rad (Function.update q j t))⁻¹)
      (-(q j / rad q) / rad q ^ 2) (q j) := by
    have := hrad.inv (by rw [Function.update_eq_self]; exact hρ.ne')
    rw [Function.update_eq_self] at this
    exact this
  have hcomp : ∀ i : Fin 3, HasDerivAt (fun t : ℝ => rescale R (Function.update q j t) i)
      (R * (-(q j / rad q) / rad q ^ 2 * q i + (rad q)⁻¹ * (if i = j then 1 else 0))) (q j) := by
    intro i
    have hu : HasDerivAt (fun t : ℝ => Function.update q j t i) (if i = j then 1 else 0) (q j) := by
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self, if_true]
        exact hasDerivAt_id' _
      · simp only [Function.update_of_ne hij, if_neg hij]
        exact hasDerivAt_const _ _
    have := (hinv.mul hu).const_mul R
    rw [Function.update_eq_self] at this
    exact this
  have hV : (fun i : Fin 3 => R * (-(q j / rad q) / rad q ^ 2 * q i + (rad q)⁻¹ * (if i = j then 1 else 0)))
      = (rad q)⁻¹ • coords (R • projTangent (dirOf q hq) (EuclideanSpace.single j 1)) := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, coords_smul, projTangent_single_apply, dirOf_apply]
    split_ifs <;> ring
  rw [← hV]
  exact hasDerivAt_pi.2 hcomp

/-! ## The derivative identity -/

/-- **The two-radius derivative identity.**  Shell radius `rad q` (Euclidean) carries the bump and the
`1/ρ` divisor; the sampling radius `R` stays inside the accepted `valueOutput`/`angularOutput`. -/
theorem spatialCoordDeriv_coreShell (hv : SliceCore v) {R : ℝ} (s : Slot) (q : SpatialPoint)
    (hq : 0 < q 2) (j : Fin 3) :
    spatialCoordDeriv (coreShell v R s) q j
      = deriv η₀ (rad q) * (dirOf q hq : E3) j * valueOutput v R (dirOf q hq) s
        + η₀ (rad q) / rad q * angularOutput v R (dirOf q hq) (Sum.inl (s, j)) := by
  have hρ : 0 < rad q := rad_pos_of_height hq
  have hrad := hasDerivAt_rad_update q j hρ
  -- radial factor
  have hηd : HasDerivAt η₀ (deriv η₀ (rad q)) (rad q) :=
    (η₀_smooth.differentiable (by simp) (rad q)).hasDerivAt
  have hη : HasDerivAt (fun t : ℝ => η₀ (rad (Function.update q j t)))
      (deriv η₀ (rad q) * (q j / rad q)) (q j) :=
    hηd.comp_of_eq (q j) hrad (by rw [Function.update_eq_self])
  -- angular factor
  have hg : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => sliceCoefficient v z s) := (sliceCoefficient_core v hv s).1
  have hgF : HasFDerivAt (fun z => sliceCoefficient v z s)
      (fderiv ℝ (fun z => sliceCoefficient v z s) (rescale R q)) (rescale R q) :=
    (hg.differentiable (by simp) _).hasFDerivAt
  have hcurve := hasDerivAt_rescale_update R q hq j
  have hgc : HasDerivAt (fun t : ℝ => sliceCoefficient v (rescale R (Function.update q j t)) s)
      (fderiv ℝ (fun z => sliceCoefficient v z s) (rescale R q)
        ((rad q)⁻¹ • coords (R • projTangent (dirOf q hq) (EuclideanSpace.single j 1)))) (q j) :=
    hgF.comp_hasDerivAt_of_eq (q j) hcurve (by rw [Function.update_eq_self])
  -- product
  have hprod : HasDerivAt (fun t : ℝ => shellAmbient v R s (Function.update q j t))
      (deriv η₀ (rad q) * (q j / rad q) * sliceCoefficient v (rescale R q) s
        + η₀ (rad q) * fderiv ℝ (fun z => sliceCoefficient v z s) (rescale R q)
            ((rad q)⁻¹ • coords (R • projTangent (dirOf q hq) (EuclideanSpace.single j 1)))) (q j) := by
    have := hη.mul hgc
    rw [Function.update_eq_self] at this
    exact this
  -- the lift agrees with the local expression along the line near `q j`
  have hfe : (fun t : ℝ => coreShell v R s (Function.update q j t))
      =ᶠ[𝓝 (q j)] fun t : ℝ => shellAmbient v R s (Function.update q j t) :=
    (eventually_update_height_pos q hq j).mono (fun t ht => coreShell_eq_ambient ht)
  have key : spatialCoordDeriv (coreShell v R s) q j
      = deriv (fun t : ℝ => shellAmbient v R s (Function.update q j t)) (q j) := by
    unfold spatialCoordDeriv
    exact hfe.deriv_eq
  rw [key, hprod.deriv, ContinuousLinearMap.map_smul, smul_eq_mul, angularOutput_inl,
    valueOutput_apply, polarR_dirOf, angularDeriv, polarR_dirOf, dirOf_apply]
  ring

end KWAngularCoreShell

#print axioms KWAngularCoreShell.spatialCoordDeriv_coreShell
#print axioms KWAngularCoreShell.hasDerivAt_rescale_update
