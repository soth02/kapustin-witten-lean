import ScalarIBP032Interface

/-! # Packet 032, helper lane B — the coordinate multiplier `coordMul`

B2 `slotFun_coordMul_polarR` (radius cancellation on the ray) and
B3 `angularDeriv_coordMul` (product rule with the radius-free correction `δ_jk - n_j n_k`),
via the separately proved value lemma `angularDeriv_ncoord`. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace KWScalarIBP032B

open MeasureTheory Measure Set Finset Metric Filter Topology
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWPhysPolar KWPhysDeriv KWCorePolarSupport
open KWCSliceJets KWStaticKWAlgebra KWAngularCarrier KWValueCarrier KWAngularClosedGraph
open KWAngularJointAdmission KWRegularityImports KWAngularShellLift KWAngularCoreShell
open KWAngularNullLimit KWRotationShell KWAngularOperator KWAngularFinite KWPotentialSymmetry
open KWShellAngularPairing KWReverseCore KWScalarIBP KWScalarIBP032
open scoped RealInnerProductSpace InnerProductSpace ContDiff ENNReal Classical

/-! ## 0. Coordinate projections of `SpatialPoint = Fin 3 → ℝ` -/

/-- The `i`-th coordinate of `SpatialPoint` as a continuous linear map. -/
noncomputable def projCLM (i : Fin 3) : SpatialPoint →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

@[simp] theorem projCLM_apply (i : Fin 3) (z : SpatialPoint) : projCLM i z = z i := rfl

theorem hasFDerivAt_coord (i : Fin 3) (z : SpatialPoint) :
    HasFDerivAt (fun y : SpatialPoint => y i) (projCLM i) z :=
  (projCLM i).hasFDerivAt

/-! ## 1. The radius `spatialR` is differentiable off the origin -/

/-- The squared radius, written out in coordinates exactly as `spatialR` is. -/
noncomputable def radSq (z : SpatialPoint) : ℝ := z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2

theorem spatialR_eq_sqrt (z : SpatialPoint) : spatialR z = Real.sqrt (radSq z) := rfl

theorem radSq_nonneg (z : SpatialPoint) : 0 ≤ radSq z := by
  have h0 := sq_nonneg (z 0); have h1 := sq_nonneg (z 1); have h2 := sq_nonneg (z 2)
  simp only [radSq]; linarith

theorem sq_spatialR (z : SpatialPoint) : spatialR z ^ 2 = radSq z := by
  rw [spatialR_eq_sqrt]; exact Real.sq_sqrt (radSq_nonneg z)

theorem radSq_pos {z : SpatialPoint} (hz : 0 < spatialR z) : 0 < radSq z := by
  rw [← sq_spatialR]; positivity

/-- The differential of the squared radius. -/
noncomputable def radSqCLM (z : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
  (2 * z 0) • projCLM 0 + (2 * z 1) • projCLM 1 + (2 * z 2) • projCLM 2

@[simp] theorem radSqCLM_apply (z w : SpatialPoint) :
    radSqCLM z w = 2 * z 0 * w 0 + 2 * z 1 * w 1 + 2 * z 2 * w 2 := by
  simp only [radSqCLM, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, projCLM_apply]
  try ring

theorem hasFDerivAt_radSq (z : SpatialPoint) : HasFDerivAt radSq (radSqCLM z) z := by
  have h0 := (hasFDerivAt_coord 0 z).mul (hasFDerivAt_coord 0 z)
  have h1 := (hasFDerivAt_coord 1 z).mul (hasFDerivAt_coord 1 z)
  have h2 := (hasFDerivAt_coord 2 z).mul (hasFDerivAt_coord 2 z)
  have hsum := (h0.add h1).add h2
  have hfun : radSq = fun y : SpatialPoint => y 0 * y 0 + y 1 * y 1 + y 2 * y 2 := by
    funext y; simp only [radSq, pow_two]
  rw [hfun]
  convert hsum using 1
  all_goals (try ext w)
  all_goals (try simp [radSqCLM, projCLM])
  all_goals (try ring)

theorem hasFDerivAt_spatialR {z : SpatialPoint} (hz : 0 < spatialR z) :
    HasFDerivAt spatialR ((1 / (2 * spatialR z)) • radSqCLM z) z := by
  have hpos : 0 < radSq z := radSq_pos hz
  have hs : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (radSq z))) (radSq z) :=
    Real.hasDerivAt_sqrt hpos.ne'
  exact hs.comp_hasFDerivAt z (hasFDerivAt_radSq z)

/-! ## 2. The differential of `ncoord k` off the origin -/

/-- The differential of `ncoord k = z k / spatialR z`:
`w ↦ w k / R - z k (z · w) / R ^ 3`. -/
noncomputable def ncoordCLM (k : Fin 3) (z : SpatialPoint) : SpatialPoint →L[ℝ] ℝ :=
  (spatialR z)⁻¹ • projCLM k
    - (z k / spatialR z ^ 3) • ((z 0) • projCLM 0 + (z 1) • projCLM 1 + (z 2) • projCLM 2)

@[simp] theorem ncoordCLM_apply (k : Fin 3) (z w : SpatialPoint) :
    ncoordCLM k z w
      = (spatialR z)⁻¹ * w k
        - (z k / spatialR z ^ 3) * (z 0 * w 0 + z 1 * w 1 + z 2 * w 2) := by
  simp only [ncoordCLM, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, projCLM_apply]
  try ring

theorem hasFDerivAt_ncoord (k : Fin 3) {z : SpatialPoint} (hz : 0 < spatialR z) :
    HasFDerivAt (ncoord k) (ncoordCLM k z) z := by
  have hne : spatialR z ≠ 0 := ne_of_gt hz
  have hfun : ncoord k = fun y : SpatialPoint => y k * (spatialR y)⁻¹ := by
    funext y; rw [ncoord_apply, div_eq_mul_inv]
  have hinv0 : HasDerivAt (fun t : ℝ => t⁻¹) (-(spatialR z ^ 2)⁻¹) (spatialR z) :=
    hasDerivAt_inv hne
  have hinv : HasFDerivAt (fun y : SpatialPoint => (spatialR y)⁻¹)
      ((-(spatialR z ^ 2)⁻¹) • ((1 / (2 * spatialR z)) • radSqCLM z)) z :=
    hinv0.comp_hasFDerivAt z (hasFDerivAt_spatialR hz)
  have hmul := (hasFDerivAt_coord k z).mul hinv
  rw [hfun]
  convert hmul using 1
  all_goals (try ext w)
  all_goals (try simp [ncoordCLM, radSqCLM, projCLM])
  all_goals (try field_simp)
  all_goals (try ring)

/-! ## 3. The radius-free angular derivative of `ncoord k` -/

theorem ncoord_polarR (k : Fin 3) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    ncoord k (polarR r u) = (u : E3) k := by
  rw [ncoord_apply, polarR_smul_apply, spatialR_polarR u hr]
  field_simp

theorem sphere_sq_sum_three (u : sphere (0 : E3) 1) :
    ((u : E3) 0) ^ 2 + ((u : E3) 1) ^ 2 + ((u : E3) 2) ^ 2 = 1 := by
  have h := sphere_sq_sum u
  rwa [Fin.sum_univ_three] at h

/-- Tangency of the projected frame: `∑_i n_i (δ_ij - n_j n_i) = 0`, written out. -/
theorem tangent_frame_orthogonal (j : Fin 3) (u : sphere (0 : E3) 1) :
    (u : E3) 0 * ((if (0 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 0)
      + (u : E3) 1 * ((if (1 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 1)
      + (u : E3) 2 * ((if (2 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 2) = 0 := by
  have hpt : ∀ i : Fin 3, (u : E3) i * ((if i = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) i)
      = (if i = j then (u : E3) i else 0) - (u : E3) j * ((u : E3) i) ^ 2 := by
    intro i
    by_cases hij : i = j
    · simp [hij]; ring
    · simp [hij]; ring
  rw [← Fin.sum_univ_three
      (fun i : Fin 3 => (u : E3) i * ((if i = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) i)),
    Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_sub_distrib,
    Finset.sum_ite_eq' Finset.univ j (fun i : Fin 3 => (u : E3) i), ← Finset.mul_sum,
    sphere_sq_sum u]
  simp

/-- **The value lemma**: `D_j (ncoord k) = δ_jk - n_j n_k`, with no residual factor `r`. -/
theorem angularDeriv_ncoord (k j : Fin 3) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    angularDeriv (ncoord k) u r j
      = (if j = k then (1:ℝ) else 0) - (u : E3) j * (u : E3) k := by
  have hR : spatialR (polarR r u) = r := spatialR_polarR u hr
  have hz : 0 < spatialR (polarR r u) := by rw [hR]; exact hr
  have hD := hasFDerivAt_ncoord k hz
  have hT := tangent_frame_orthogonal j u
  rw [angularDeriv, hD.fderiv]
  simp only [ncoordCLM_apply, coords_smul, projTangent_single_apply, polarR_smul_apply, hR]
  have hk : (if k = j then (1:ℝ) else 0) = (if j = k then (1:ℝ) else 0) := by
    by_cases h : j = k
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hk]
  have hS : r * (u : E3) 0 * (r * ((if (0 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 0))
      + r * (u : E3) 1 * (r * ((if (1 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 1))
      + r * (u : E3) 2 * (r * ((if (2 : Fin 3) = j then (1:ℝ) else 0) - (u : E3) j * (u : E3) 2))
      = 0 := by
    linear_combination r ^ 2 * hT
  rw [hS]
  have hr0 : r ≠ 0 := hr.ne'
  field_simp

/-! ## 4. B2 — the sampled value identity -/

theorem slotFun_coordMul_polarR (k : Fin 3) (v : SliceCorrection) (a : Slot)
    {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    slotFun (coordMul k v) a (polarR r u) = (u : E3) k * slotFun v a (polarR r u) := by
  rw [slotFun_coordMul, ncoord_polarR k hr u]

/-! ## 5. B3 — the product rule with the radius-free correction -/

theorem angularDeriv_coordMul {v : SliceCorrection} (hv : SliceCore v) (a : Slot)
    (k j : Fin 3) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) :
    angularDeriv (slotFun (coordMul k v) a) u r j
      = ((if j = k then (1:ℝ) else 0) - (u : E3) j * (u : E3) k) * slotFun v a (polarR r u)
        + (u : E3) k * angularDeriv (slotFun v a) u r j := by
  have hz : 0 < spatialR (polarR r u) := by rw [spatialR_polarR u hr]; exact hr
  have hc : DifferentiableAt ℝ (ncoord k) (polarR r u) := (hasFDerivAt_ncoord k hz).differentiableAt
  have hd : DifferentiableAt ℝ (slotFun v a) (polarR r u) :=
    (slotFun_contDiff hv a).differentiable (by simp) (polarR r u)
  have hfun : slotFun (coordMul k v) a = fun z => ncoord k z * slotFun v a z := by
    funext z; exact slotFun_coordMul k v a z
  have hval := angularDeriv_ncoord k j hr u
  rw [hfun]
  simp only [angularDeriv] at hval ⊢
  rw [fderiv_mul hc hd]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [hval, ncoord_polarR k hr u]
  ring

/-! ## 6. B1 — `coordMul` preserves the core class -/

theorem contDiff_coord (i : Fin 3) : ContDiff ℝ (∞ : WithTop ℕ∞) (fun z : SpatialPoint => z i) :=
  (projCLM i).contDiff

theorem contDiff_radSq : ContDiff ℝ (∞ : WithTop ℕ∞) radSq := by
  have h := (((contDiff_coord 0).mul (contDiff_coord 0)).add
      ((contDiff_coord 1).mul (contDiff_coord 1))).add
      ((contDiff_coord 2).mul (contDiff_coord 2))
  have hfun : radSq = fun y : SpatialPoint => y 0 * y 0 + y 1 * y 1 + y 2 * y 2 := by
    funext y; simp only [radSq, pow_two]
  rw [hfun]; exact h

theorem contDiffAt_ncoord (k : Fin 3) {z : SpatialPoint} (hz : 0 < spatialR z) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (ncoord k) z := by
  have hne : spatialR z ≠ 0 := ne_of_gt hz
  have hpos : 0 < radSq z := radSq_pos hz
  have hs : ContDiffAt ℝ (∞ : WithTop ℕ∞) Real.sqrt (radSq z) := Real.contDiffAt_sqrt hpos.ne'
  have hR : ContDiffAt ℝ (∞ : WithTop ℕ∞) spatialR z := hs.comp z contDiff_radSq.contDiffAt
  exact ((contDiff_coord k).contDiffAt).div hR hne

theorem sliceValue_coordMul_eq_zero (k : Fin 3) (v : SliceCorrection) {z : SpatialPoint}
    (hz : sliceValue v z = 0) : sliceValue (coordMul k v) z = 0 := by
  have h1 : v.1 z = 0 := congrArg Prod.fst hz
  have h2 : v.2 z = 0 := congrArg Prod.snd hz
  ext <;> simp [sliceValue, coordMul, h1, h2]

theorem support_coordMul_subset (k : Fin 3) (v : SliceCorrection) :
    Function.support (sliceValue (coordMul k v)) ⊆ Function.support (sliceValue v) := by
  intro z hz
  by_contra hcon
  exact hz (sliceValue_coordMul_eq_zero k v (by simpa [Function.mem_support, not_not] using hcon))

theorem contDiff_sliceValue_coordMul {v : SliceCorrection} (hv : SliceCore v) (k : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (sliceValue (coordMul k v)) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : 0 < spatialR z
  · have hn := contDiffAt_ncoord k hz
    have hvv : ContDiffAt ℝ (∞ : WithTop ℕ∞) (sliceValue v) z := hv.1.contDiffAt
    have hfun : sliceValue (coordMul k v)
        = fun y : SpatialPoint =>
            (ncoord k y • (sliceValue v y).1, ncoord k y • (sliceValue v y).2) := by
      funext y
      ext <;> simp [sliceValue, coordMul, ncoord]
    rw [hfun]
    exact (hn.smul hvv.fst).prodMk (hn.smul hvv.snd)
  · have hnn : 0 ≤ spatialR z := by rw [spatialR_eq_sqrt]; exact Real.sqrt_nonneg _
    have hz0 : spatialR z = 0 := le_antisymm (not_lt.mp hz) hnn
    have hnot : z ∉ tsupport (sliceValue v) := by
      intro hmem
      have h2 : 0 < z 2 := hv.2.2 hmem
      have hr2 : 0 < radSq z := by
        have e0 := sq_nonneg (z 0); have e1 := sq_nonneg (z 1)
        simp only [radSq]; nlinarith
      rw [← sq_spatialR, hz0] at hr2
      simp at hr2
    have hU : (tsupport (sliceValue v))ᶜ ∈ 𝓝 z :=
      (isClosed_closure.isOpen_compl).mem_nhds hnot
    have heq : sliceValue (coordMul k v) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [hU] with y hy
      refine sliceValue_coordMul_eq_zero k v ?_
      have hys : y ∉ Function.support (sliceValue v) := fun hs => hy (subset_closure hs)
      simpa [Function.mem_support, not_not] using hys
    exact contDiffAt_const.congr_of_eventuallyEq heq

/-- **`coordMul k v` is again a core field.** -/
theorem coordMul_core {v : SliceCorrection} (hv : SliceCore v) (k : Fin 3) :
    SliceCore (coordMul k v) :=
  ⟨contDiff_sliceValue_coordMul hv k,
   hv.2.1.mono (support_coordMul_subset k v),
   subset_trans (closure_mono (support_coordMul_subset k v)) hv.2.2⟩


end KWScalarIBP032B

end

#print axioms KWScalarIBP032B.coordMul_core
#print axioms KWScalarIBP032B.angularDeriv_ncoord
#print axioms KWScalarIBP032B.slotFun_coordMul_polarR
#print axioms KWScalarIBP032B.angularDeriv_coordMul
