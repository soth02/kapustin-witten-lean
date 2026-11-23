import AngularCoefficientMap

/-! # Packet 013: the charge-one operator on the physical graph — pointwise physical match

Part 1 (parent; imports helper B's `AngularCoefficientMap` for `formAct_add/smul`): the **actual** static charge-one operator `physOperator v` (frozen interface) evaluated at
`z = r·u` on the ray equals the radial/angular expression that the cone consumer expects:

    physOperator v (polarR r u) = Γ(u) (radialOutput v r u) + r⁻¹ • (T (angularOutput v r u) + V(u)(valueOutput v r u, angularOutput v r u))

for every positive radius and every `u ∈ Splus`.  Ingredients: the accepted gradient displays
`radialDeriv_eq` / `angularDeriv_eq` (so `∂_j f(ru) = u_j ∂_r f + r⁻¹ ∂tan_j f`), the literal homogeneity of the frozen
charge-one seed (`spatialA (polarR r u) = r⁻¹ • seedA u`, `spatialPhi (polarR r u) = r⁻¹ • (seedPhiReg u + u₃⁻¹ • seedPhiSing u)`),
and the accepted Hardy slot `angularOutput_inr = coefficient / u₃`, which absorbs every `1/u₃`.

The `L²` realizations `Gamma`, `B` and the `Hcone` identity on the accepted `jointCurve` are the packet's later part;
nothing here is an `L²` statement, an isometry, a bound, symmetry or an estimate. -/

noncomputable section
set_option maxHeartbeats 1600000

namespace KWAngularOperator

open MeasureTheory Set Finset Metric
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv KWCSliceJets KWStaticKWAlgebra
open KWAngularCarrier KWValueCarrier KWAngularClosedGraph KWAngularJointAdmission KWRegularityImports
open scoped ContDiff

variable {v : SliceCorrection}

/-! ## 1. Slot-wise evaluation of finite sums and linearity of the fiber actions -/

theorem sum_apply_slot {ι : Type*} (t : Finset ι) (F : ι → ValueVec) (s : Slot) :
    (∑ j ∈ t, F j) s = ∑ j ∈ t, F j s := by
  classical
  refine Finset.induction_on t ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, PiLp.zero_apply]
  · intro a t ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

theorem lieAct_add_left (a b : Fin 3 → ℝ) (x : ValueVec) :
    lieAct (a + b) x = lieAct a x + lieAct b x := by
  ext s
  obtain ⟨f, c, k⟩ := s
  fin_cases k <;> simp [lieAct_apply, bracket] <;> ring

theorem lieAct_smul_left (c : ℝ) (a : Fin 3 → ℝ) (x : ValueVec) :
    lieAct (c • a) x = c • lieAct a x := by
  ext s
  obtain ⟨f, c', k⟩ := s
  fin_cases k <;> simp [lieAct_apply, bracket] <;> ring

theorem lieAct_smul_right (a : Fin 3 → ℝ) (c : ℝ) (x : ValueVec) :
    lieAct a (c • x) = c • lieAct a x := by
  ext s
  obtain ⟨f, c', k⟩ := s
  fin_cases k <;> simp [lieAct_apply, bracket] <;> ring

/-! ## 2. The gradient on the ray: radial part plus `r⁻¹` times the accepted angular derivative -/

/-- `∂_j f(ru) = u_j · ∂_r f + r⁻¹ · ∂tan_j f`, from the accepted displays `radialDeriv_eq`, `angularDeriv_eq`. -/
theorem spatialCoordDeriv_polarR {f : SpatialPoint → ℝ} (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f)
    (u : sphere (0 : E3) 1) {r : ℝ} (hr : r ≠ 0) (j : Fin 3) :
    spatialCoordDeriv f (polarR r u) j
      = (u : E3) j * radialDeriv f u r + r⁻¹ * angularDeriv f u r j := by
  rw [angularDeriv_eq hf, radialDeriv_eq hf]
  have h1 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr
  linear_combination ((u : E3) j * ∑ i : Fin 3, (u : E3) i * spatialCoordDeriv f (polarR r u) i
    - spatialCoordDeriv f (polarR r u) j) * h1

/-! ## 3. Homogeneity of the frozen charge-one seed on the ray -/

theorem spatialR_polarR (u : sphere (0 : E3) 1) {r : ℝ} (hr : 0 < r) : spatialR (polarR r u) = r := by
  unfold spatialR
  simp only [polarR_smul_apply]
  have h := sphere_sq_sum u
  rw [Fin.sum_univ_three] at h
  rw [show (r * (u : E3) 0) ^ 2 + (r * (u : E3) 1) ^ 2 + (r * (u : E3) 2) ^ 2
      = r ^ 2 * (((u : E3) 0) ^ 2 + ((u : E3) 1) ^ 2 + ((u : E3) 2) ^ 2) by ring, h, mul_one,
    Real.sqrt_sq hr.le]

theorem spatialA_polarR (u : sphere (0 : E3) 1) {r : ℝ} (hr : 0 < r) (i : Fin 4) :
    spatialA (polarR r u) i = r⁻¹ • seedA (u : E3) i := by
  have hr0 : r ≠ 0 := hr.ne'
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [spatialA, seedA, spatialR_polarR u hr, polarR_smul_apply] <;> field_simp <;> ring

theorem spatialPhi_polarR (u : sphere (0 : E3) 1) (hu : u ∈ Splus) {r : ℝ} (hr : 0 < r) (i : Fin 4) :
    spatialPhi (polarR r u) i = r⁻¹ • (seedPhiReg (u : E3) i + ((u : E3) 2)⁻¹ • seedPhiSing (u : E3) i) := by
  have hr0 : r ≠ 0 := hr.ne'
  have hu0 : (u : E3) 2 ≠ 0 := (show (0:ℝ) < (u : E3) 2 from hu).ne'
  ext k
  fin_cases i <;> fin_cases k <;>
    simp [spatialPhi, seedPhiReg, seedPhiSing, spatialR_polarR u hr, polarR_smul_apply] <;> field_simp <;> ring

/-- The accepted Hardy slots of the angular output are `u₃⁻¹` times the value output. -/
theorem hardyPart_angularOutput_eq (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    hardyPart (angularOutput v r u) = ((u : E3) 2)⁻¹ • valueOutput v r u := by
  ext s
  simp only [hardyPart_angularOutput, PiLp.smul_apply, valueOutput_apply, smul_eq_mul, div_eq_inv_mul]

/-! ## 4. The two pieces and the pointwise physical match -/

theorem deriv_piece (hv : SliceCore v) (u : sphere (0 : E3) 1) {r : ℝ} (hr : r ≠ 0) :
    (∑ j : Fin 3, formAct (K j) (derivAt v (polarR r u) j))
      = gammaFiber (u : E3) (radialOutput v r u) + r⁻¹ • tangentialTerm (angularOutput v r u) := by
  have key : ∀ (j : Fin 3) (t : Slot),
      spatialCoordDeriv (fun q => sliceCoefficient v q t) (polarR r u) j
        = (u : E3) j * radialDeriv (fun q => sliceCoefficient v q t) u r
          + r⁻¹ * angularDeriv (fun q => sliceCoefficient v q t) u r j :=
    fun j t => spatialCoordDeriv_polarR (sliceCoefficient_core v hv t).1 u hr j
  ext s
  unfold gammaFiber tangentialTerm
  rw [sum_apply_slot, PiLp.add_apply, PiLp.smul_apply, sum_apply_slot, sum_apply_slot]
  simp only [formAct_apply, derivAt_apply, radialOutput_apply, derivPart_angularOutput, PiLp.smul_apply,
    smul_eq_mul, key, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun f _ => by ring))

theorem potential_piece (u : sphere (0 : E3) 1) (hu : u ∈ Splus) {r : ℝ} (hr : 0 < r) :
    ((∑ j : Fin 3, formAct (K j) (lieAct (spatialA (polarR r u) (spatialConnectionIndex j)) (valueAt v (polarR r u))))
      + ∑ i : Fin 4, formAct (N i) (lieAct (spatialPhi (polarR r u) i) (valueAt v (polarR r u))))
      = r⁻¹ • potentialTerm (u : E3) (valueOutput v r u) (angularOutput v r u) := by
  unfold potentialTerm
  rw [valueAt_polarR, hardyPart_angularOutput_eq]
  simp only [spatialA_polarR u hr, spatialPhi_polarR u hu hr, lieAct_smul_left, lieAct_add_left,
    lieAct_smul_right, formAct_add, formAct_smul, Finset.smul_sum, smul_add, Finset.sum_add_distrib, smul_smul]
  abel

/-- **The pointwise physical match.**  On the ray `z = r·u`, `r > 0`, `u ∈ Splus`, the actual normalized static
charge-one operator is `Γ(u) ∂_r + r⁻¹ (T + V(u))` applied to the accepted value/derivative/angular/Hardy slots. -/
theorem physOperator_polarR (hv : SliceCore v) {r : ℝ} (hr : 0 < r) (u : sphere (0 : E3) 1) (hu : u ∈ Splus) :
    physOperator v (polarR r u)
      = gammaFiber (u : E3) (radialOutput v r u)
        + r⁻¹ • (tangentialTerm (angularOutput v r u)
            + potentialTerm (u : E3) (valueOutput v r u) (angularOutput v r u)) := by
  unfold physOperator
  rw [add_assoc, deriv_piece hv u hr.ne', potential_piece u hu hr, smul_add, add_assoc]

/-- Restated with the frozen `bFiber`: `J w + B w = -Γ(T+V)` is the shape the cone consumer's `r⁻¹ • (J w + B w)` sees. -/
theorem valueOutput_add_bFiber (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    valueOutput v r u + bFiber (u : E3) (valueOutput v r u) (angularOutput v r u)
      = -(gammaFiber (u : E3) (tangentialTerm (angularOutput v r u)
          + potentialTerm (u : E3) (valueOutput v r u) (angularOutput v r u))) := by
  unfold bFiber
  abel

end KWAngularOperator

#print axioms KWAngularOperator.spatialCoordDeriv_polarR
#print axioms KWAngularOperator.physOperator_polarR
#print axioms KWAngularOperator.valueOutput_add_bFiber
