/-
compact-leaf-o-div-lean-128: discharge of the divergence hypothesis `hdiv` of the accepted
`KWLeafO117.leafO1_of_divergence'` and the unconditional (O1) `leafO1 : LeafO1Statement`.
W = 5 (G_x, G_w, G_y) + (0, 0, 2 s |u|²), s = 1/y (LeafOCert.lean header); the Hessian slots of `divG`
are 0 because the mixed partials cancel by symmetry of second derivatives.
Imports the accepted 117 lib unchanged; nothing accepted is re-proved.
-/
import LeafOIntegrable

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section
namespace KWLeafO128

open MeasureTheory Set Filter Topology
open KWA3StaticSlices KWA3SliceCore KWStaticKWAlgebra KWAngularOperator KWAngularCarrier KWValueCarrier KWCSliceJets
open KWA3SliceEnergy KWA3SliceMeasure KWLeafO112 KWLeafO112Review KWLeafO117
open scoped ContDiff

abbrev V24 := Fin 24 → ℝ

/-! ## The accepted fiber maps are linear -/

def PxL : V24 →L[ℝ] V24 := LinearMap.toContinuousLinearMap
  { toFun := PxV
    map_add' := fun a b => by funext i; fin_cases i <;> simp [PxV] <;> ring
    map_smul' := fun c a => by funext i; fin_cases i <;> simp [PxV] }
def PwL : V24 →L[ℝ] V24 := LinearMap.toContinuousLinearMap
  { toFun := PwV
    map_add' := fun a b => by funext i; fin_cases i <;> simp [PwV] <;> ring
    map_smul' := fun c a => by funext i; fin_cases i <;> simp [PwV] }
def PyL : V24 →L[ℝ] V24 := LinearMap.toContinuousLinearMap
  { toFun := PyV
    map_add' := fun a b => by funext i; fin_cases i <;> simp [PyV] <;> ring
    map_smul' := fun c a => by funext i; fin_cases i <;> simp [PyV] }
def MtL : V24 →L[ℝ] V24 := LinearMap.toContinuousLinearMap
  { toFun := MtV
    map_add' := fun a b => by funext i; fin_cases i <;> simp [MtV] <;> ring
    map_smul' := fun c a => by funext i; fin_cases i <;> simp [MtV] <;> ring }

theorem PxL_apply (x : V24) : PxL x = PxV x := rfl
theorem PwL_apply (x : V24) : PwL x = PwV x := rfl
theorem PyL_apply (x : V24) : PyL x = PyV x := rfl
theorem MtL_apply (x : V24) : MtL x = MtV x := rfl

theorem PxV_zero : PxV 0 = 0 := PxL.map_zero
theorem PwV_zero : PwV 0 = 0 := PwL.map_zero
theorem PyV_zero : PyV 0 = 0 := PyL.map_zero
theorem MtV_zero : MtV 0 = 0 := MtL.map_zero

theorem dot_zero_right (x : V24) : dot x 0 = 0 := by simp [dot]
theorem dot_zero_left (x : V24) : dot 0 x = 0 := by simp [dot]

/-! ## One-variable calculus along coordinate lines -/

theorem hd_dot {a b : ℝ → V24} {a' b' : V24} {t : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun t => dot (a t) (b t)) (dot a' (b t) + dot (a t) b') t := by
  have hc : ∀ i ∈ (Finset.univ : Finset (Fin 24)),
      HasDerivAt (fun t => a t i * b t i) (a' i * b t i + a t i * b' i) t :=
    fun i _ => (hasDerivAt_pi.mp ha i).mul (hasDerivAt_pi.mp hb i)
  have h := HasDerivAt.sum hc
  unfold dot
  convert h using 1
  rw [Finset.sum_add_distrib]

theorem hd_lin (L : V24 →L[ℝ] V24) {a : ℝ → V24} {a' : V24} {t : ℝ} (ha : HasDerivAt a a' t) :
    HasDerivAt (fun t => L (a t)) (L a') t :=
  L.hasFDerivAt.comp_hasDerivAt t ha

theorem line_hd (F : SpatialPoint → ℝ) (hF : Differentiable ℝ F) (z : SpatialPoint) (j : Fin 3) :
    HasDerivAt (fun t => F (Function.update z j t)) (spatialCoordDeriv F z j) (z j) := by
  have hl : HasDerivAt (fun t : ℝ => Function.update z j t) (Pi.single j 1) (z j) := by
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i = j
    · subst hi; simpa using hasDerivAt_id' (z i)
    · simpa [Function.update_of_ne hi, Pi.single_eq_of_ne hi] using hasDerivAt_const (z j) (z i)
  rw [sD_eq_fderiv F hF j z]
  exact (hF z).hasFDerivAt.comp_hasDerivAt_of_eq (z j) hl (by simp)

theorem sD_contDiff (F : SpatialPoint → ℝ) (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (k : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z => spatialCoordDeriv F z k) := by
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  simp_rw [sD_eq_fderiv F hd k]
  exact (contDiff_infty_iff_fderiv.mp hF).2.clm_apply contDiff_const

theorem minSm_le : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)

/-- Symmetry of mixed coordinate partials of a C^∞ function (Schwarz, Mathlib `isSymmSndFDerivAt`). -/
theorem sD_symm (F : SpatialPoint → ℝ) (hF : ContDiff ℝ (∞ : WithTop ℕ∞) F) (j k : Fin 3) (z : SpatialPoint) :
    spatialCoordDeriv (fun q => spatialCoordDeriv F q k) z j
      = spatialCoordDeriv (fun q => spatialCoordDeriv F q j) z k := by
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  have hdd : Differentiable ℝ (fderiv ℝ F) := (contDiff_infty_iff_fderiv.mp hF).2.differentiable (by simp)
  have e : ∀ k, (fun q => spatialCoordDeriv F q k) = fun q => fderiv ℝ F q (Pi.single k 1) :=
    fun k => funext fun q => sD_eq_fderiv F hd k q
  have hk : ∀ k : Fin 3, Differentiable ℝ (fun q => fderiv ℝ F q (Pi.single k 1)) :=
    fun k => hdd.clm_apply (differentiable_const _)
  rw [e k, e j, sD_eq_fderiv _ (hk k) j, sD_eq_fderiv _ (hk j) k,
    fderiv_clm_apply (hdd z) (differentiableAt_const _), fderiv_clm_apply (hdd z) (differentiableAt_const _)]
  simp only [fderiv_const, Pi.zero_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.zero_apply]
  exact (hF.contDiffAt.isSymmSndFDerivAt minSm_le) _ _

/-! ## The field W -/

/-- Fiber form of `G_x, G_w, G_y` and `s|u|²` (LeafOCert.lean header). -/
def gx (u dw dy : V24) (s : ℝ) : ℝ := dot (PxV u) (PwV dw) + dot (PxV u) (PyV dy) + s * dot (PxV u) (MtV u)
def gw (u dx dy : V24) (s : ℝ) : ℝ := -dot (PxV u) (PwV dx) + dot (PwV u) (PyV dy) + s * dot (PwV u) (MtV u)
def gy (u dx dw : V24) (s : ℝ) : ℝ := -dot (PxV u) (PyV dx) - dot (PwV u) (PyV dw) + s * dot (PyV u) (MtV u)
def hh (u : V24) (s : ℝ) : ℝ := s * dot u u

/-- Real coefficient `n` of the flattened field (VLE slot order `slotOf`). -/
def coef (v : SliceCorrection) (n : Fin 24) (q : SpatialPoint) : ℝ := sliceCoefficient v q (slotOf n)
def U (v : SliceCorrection) (q : SpatialPoint) : V24 := fun n => coef v n q
def D (v : SliceCorrection) (k : Fin 3) (q : SpatialPoint) : V24 := fun n => spatialCoordDeriv (coef v n) q k

theorem U_eq (v : SliceCorrection) (q : SpatialPoint) : flatV (valueAt v q) = U v q :=
  funext fun n => valueAt_apply v q (slotOf n)
theorem D_eq (v : SliceCorrection) (k : Fin 3) (q : SpatialPoint) : flatV (derivAt v q k) = D v k q :=
  funext fun n => derivAt_apply v q k (slotOf n)

def W (v : SliceCorrection) : Fin 3 → SpatialPoint → ℝ :=
  ![fun q => 5 * gx (U v q) (D v 1 q) (D v 2 q) (1 / q 2),
    fun q => 5 * gw (U v q) (D v 0 q) (D v 2 q) (1 / q 2),
    fun q => 5 * gy (U v q) (D v 0 q) (D v 1 q) (1 / q 2) + 2 * hh (U v q) (1 / q 2)]


theorem hdPx {a : ℝ → V24} {a' : V24} {t : ℝ} (ha : HasDerivAt a a' t) :
    HasDerivAt (fun t => PxV (a t)) (PxV a') t := hd_lin PxL ha
theorem hdPw {a : ℝ → V24} {a' : V24} {t : ℝ} (ha : HasDerivAt a a' t) :
    HasDerivAt (fun t => PwV (a t)) (PwV a') t := hd_lin PwL ha
theorem hdPy {a : ℝ → V24} {a' : V24} {t : ℝ} (ha : HasDerivAt a a' t) :
    HasDerivAt (fun t => PyV (a t)) (PyV a') t := hd_lin PyL ha
theorem hdMt {a : ℝ → V24} {a' : V24} {t : ℝ} (ha : HasDerivAt a a' t) :
    HasDerivAt (fun t => MtV (a t)) (MtV a') t := hd_lin MtL ha

section curves
variable {u a b : ℝ → V24} {σ : ℝ → ℝ} {u' a' b' : V24} {σ' t : ℝ}

theorem hd_gx (hu : HasDerivAt u u' t) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hσ : HasDerivAt σ σ' t) :
    HasDerivAt (fun t => gx (u t) (a t) (b t) (σ t))
      (dot (PxV u') (PwV (a t)) + dot (PxV (u t)) (PwV a') + (dot (PxV u') (PyV (b t)) + dot (PxV (u t)) (PyV b'))
        + (σ' * dot (PxV (u t)) (MtV (u t)) + σ t * (dot (PxV u') (MtV (u t)) + dot (PxV (u t)) (MtV u')))) t := by
  unfold gx
  exact ((hd_dot (hdPx hu) (hdPw ha)).add (hd_dot (hdPx hu) (hdPy hb))).add (hσ.mul (hd_dot (hdPx hu) (hdMt hu)))

theorem hd_gw (hu : HasDerivAt u u' t) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hσ : HasDerivAt σ σ' t) :
    HasDerivAt (fun t => gw (u t) (a t) (b t) (σ t))
      (-(dot (PxV u') (PwV (a t)) + dot (PxV (u t)) (PwV a')) + (dot (PwV u') (PyV (b t)) + dot (PwV (u t)) (PyV b'))
        + (σ' * dot (PwV (u t)) (MtV (u t)) + σ t * (dot (PwV u') (MtV (u t)) + dot (PwV (u t)) (MtV u')))) t := by
  unfold gw
  exact ((hd_dot (hdPx hu) (hdPw ha)).neg.add (hd_dot (hdPw hu) (hdPy hb))).add (hσ.mul (hd_dot (hdPw hu) (hdMt hu)))

theorem hd_gy (hu : HasDerivAt u u' t) (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t)
    (hσ : HasDerivAt σ σ' t) :
    HasDerivAt (fun t => gy (u t) (a t) (b t) (σ t))
      (-(dot (PxV u') (PyV (a t)) + dot (PxV (u t)) (PyV a')) - (dot (PwV u') (PyV (b t)) + dot (PwV (u t)) (PyV b'))
        + (σ' * dot (PyV (u t)) (MtV (u t)) + σ t * (dot (PyV u') (MtV (u t)) + dot (PyV (u t)) (MtV u')))) t := by
  unfold gy
  exact ((hd_dot (hdPx hu) (hdPy ha)).neg.sub (hd_dot (hdPw hu) (hdPy hb))).add (hσ.mul (hd_dot (hdPy hu) (hdMt hu)))

theorem hd_hh (hu : HasDerivAt u u' t) (hσ : HasDerivAt σ σ' t) :
    HasDerivAt (fun t => hh (u t) (σ t)) (σ' * dot (u t) (u t) + σ t * (dot u' (u t) + dot (u t) u')) t := by
  unfold hh
  exact hσ.mul (hd_dot hu hu)

end curves

/-! ## Smoothness, support and the divergence identity for SliceCore fields -/

theorem isOpen_spatialH : IsOpen spatialH := isOpen_lt continuous_const (continuous_apply 2)

theorem coef_cd (v : SliceCorrection) (hv : SliceCore v) (n : Fin 24) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (coef v n) := coef_smooth v hv (slotOf n)

theorem coef_ev_zero (v : SliceCorrection) (n : Fin 24) (q : SpatialPoint)
    (hq : q ∉ tsupport (sliceValue v)) : coef v n =ᶠ[𝓝 q] 0 := by
  filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hq] with p hp
  have h1 : v.1 p = 0 := by simpa [sliceValue] using congrArg Prod.fst hp
  have h2 : v.2 p = 0 := by simpa [sliceValue] using congrArg Prod.snd hp
  simp only [coef, sliceCoefficient, Pi.zero_apply]
  split_ifs <;> simp [h1, h2]

theorem U_zero_off (v : SliceCorrection) (q : SpatialPoint) (hq : q ∉ tsupport (sliceValue v)) :
    U v q = 0 := funext fun n => (coef_ev_zero v n q hq).eq_of_nhds

theorem D_zero_off (v : SliceCorrection) (hv : SliceCore v) (q : SpatialPoint)
    (hq : q ∉ tsupport (sliceValue v)) (k : Fin 3) : D v k q = 0 := funext fun n => by
  show spatialCoordDeriv (coef v n) q k = 0
  rw [sD_eq_fderiv _ ((coef_cd v hv n).differentiable (by simp)) k q, (coef_ev_zero v n q hq).fderiv_eq]
  simp

theorem W_zero_off (v : SliceCorrection) (hv : SliceCore v) (j : Fin 3) (q : SpatialPoint)
    (hq : q ∉ tsupport (sliceValue v)) : W v j q = 0 := by
  have hU := U_zero_off v q hq
  have hD := D_zero_off v hv q hq
  fin_cases j <;> simp [W, gx, gw, gy, hh, hU, hD, PxV_zero, PwV_zero, PyV_zero, MtV_zero, dot_zero_right]

theorem cd_dot {A B : SpatialPoint → V24} {S : Set SpatialPoint} (hA : ContDiffOn ℝ (∞ : WithTop ℕ∞) A S)
    (hB : ContDiffOn ℝ (∞ : WithTop ℕ∞) B S) : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun q => dot (A q) (B q)) S := by
  unfold dot
  exact ContDiffOn.sum fun i _ =>
    ((contDiff_apply ℝ ℝ i).comp_contDiffOn hA).mul ((contDiff_apply ℝ ℝ i).comp_contDiffOn hB)

section cdmaps
variable {A : SpatialPoint → V24} {S : Set SpatialPoint}
theorem cdPx (hA : ContDiffOn ℝ (∞ : WithTop ℕ∞) A S) : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun q => PxV (A q)) S :=
  PxL.contDiff.comp_contDiffOn hA
theorem cdPw (hA : ContDiffOn ℝ (∞ : WithTop ℕ∞) A S) : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun q => PwV (A q)) S :=
  PwL.contDiff.comp_contDiffOn hA
theorem cdPy (hA : ContDiffOn ℝ (∞ : WithTop ℕ∞) A S) : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun q => PyV (A q)) S :=
  PyL.contDiff.comp_contDiffOn hA
theorem cdMt (hA : ContDiffOn ℝ (∞ : WithTop ℕ∞) A S) : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun q => MtV (A q)) S :=
  MtL.contDiff.comp_contDiffOn hA
end cdmaps

theorem W_cdOn (v : SliceCorrection) (hv : SliceCore v) (j : Fin 3) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (W v j) spatialH := by
  have hU : ContDiffOn ℝ (∞ : WithTop ℕ∞) (U v) spatialH :=
    (contDiff_pi.2 fun n => coef_cd v hv n).contDiffOn
  have hD : ∀ k, ContDiffOn ℝ (∞ : WithTop ℕ∞) (D v k) spatialH := fun k =>
    (contDiff_pi.2 fun n => sD_contDiff _ (coef_cd v hv n) k).contDiffOn
  have hs : ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun q : SpatialPoint => 1 / q 2) spatialH :=
    contDiffOn_const.div (contDiff_apply ℝ ℝ 2).contDiffOn (fun q hq => ne_of_gt hq)
  fin_cases j
  · exact contDiffOn_const.mul (((cd_dot (cdPx hU) (cdPw (hD 1))).add (cd_dot (cdPx hU) (cdPy (hD 2)))).add
      (hs.mul (cd_dot (cdPx hU) (cdMt hU))))
  · exact contDiffOn_const.mul (((cd_dot (cdPx hU) (cdPw (hD 0))).neg.add (cd_dot (cdPw hU) (cdPy (hD 2)))).add
      (hs.mul (cd_dot (cdPw hU) (cdMt hU))))
  · exact (contDiffOn_const.mul (((cd_dot (cdPx hU) (cdPy (hD 0))).neg.sub (cd_dot (cdPw hU) (cdPy (hD 1)))).add
      (hs.mul (cd_dot (cdPy hU) (cdMt hU))))).add (contDiffOn_const.mul (hs.mul (cd_dot hU hU)))

theorem W_support (v : SliceCorrection) (hv : SliceCore v) (j : Fin 3) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (W v j) ∧ HasCompactSupport (W v j) ∧ tsupport (W v j) ⊆ spatialH := by
  have hK : IsCompact (tsupport (sliceValue v)) := hv.2.1
  have hKH : tsupport (sliceValue v) ⊆ spatialH := hv.2.2
  have h0 := W_zero_off v hv j
  have hsub : tsupport (W v j) ⊆ tsupport (sliceValue v) :=
    closure_minimal (fun q hq => by_contra fun h => hq (h0 q h)) (isClosed_tsupport _)
  refine ⟨contDiff_iff_contDiffAt.2 fun q => ?_, hK.of_isClosed_subset (isClosed_tsupport _) hsub, hsub.trans hKH⟩
  by_cases hq : q ∈ spatialH
  · exact (W_cdOn v hv j).contDiffAt (isOpen_spatialH.mem_nhds hq)
  · have hq' : q ∉ tsupport (sliceValue v) := fun h => hq (hKH h)
    have hev : W v j =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport (sliceValue v)).isOpen_compl.mem_nhds hq'] with p hp
      exact h0 p hp
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Second coordinate partials of the coefficients, `M j k = ∂_j ∂_k u`. -/
def M (v : SliceCorrection) (j k : Fin 3) (z : SpatialPoint) : V24 :=
  fun n => spatialCoordDeriv (fun q => spatialCoordDeriv (coef v n) q k) z j

theorem M_symm (v : SliceCorrection) (hv : SliceCore v) (j k : Fin 3) (z : SpatialPoint) :
    M v j k z = M v k j z := funext fun n => sD_symm (coef v n) (coef_cd v hv n) j k z

theorem div_identity (v : SliceCorrection) (hv : SliceCore v) (z : SpatialPoint) (hz : z ∈ spatialH) :
    ∑ j, spatialCoordDeriv (W v j) z j =
      5 * divG (flatV (valueAt v z)) (flatV (derivAt v z 0)) (flatV (derivAt v z 1)) (flatV (derivAt v z 2))
          0 0 0 (1 / z 2)
        + 2 * divH (flatV (valueAt v z)) (flatV (derivAt v z 2)) (1 / z 2) := by
  have hz2 : z 2 ≠ 0 := ne_of_gt hz
  have hU : ∀ j : Fin 3, HasDerivAt (fun t => U v (Function.update z j t)) (D v j z) (z j) := fun j =>
    hasDerivAt_pi.2 fun n => line_hd (coef v n) ((coef_cd v hv n).differentiable (by simp)) z j
  have hDk : ∀ j k : Fin 3, HasDerivAt (fun t => D v k (Function.update z j t)) (M v j k z) (z j) := fun j k =>
    hasDerivAt_pi.2 fun n => line_hd _ ((sD_contDiff _ (coef_cd v hv n) k).differentiable (by simp)) z j
  have hs01 : ∀ j : Fin 3, j ≠ 2 → HasDerivAt (fun t => 1 / Function.update z j t 2) 0 (z j) := by
    intro j hj
    have e : (fun t => 1 / Function.update z j t 2) = fun _ => 1 / z 2 :=
      funext fun t => by rw [Function.update_of_ne (Ne.symm hj)]
    rw [e]; exact hasDerivAt_const _ _
  have hs2 : HasDerivAt (fun t => 1 / Function.update z 2 t 2) (-(z 2 ^ 2)⁻¹) (z 2) := by
    have e : (fun t => 1 / Function.update z 2 t 2) = fun t => t⁻¹ := funext fun t => by simp
    rw [e]; exact hasDerivAt_inv hz2
  have e0 : spatialCoordDeriv (W v 0) z 0 = _ :=
    ((hd_gx (hU 0) (hDk 0 1) (hDk 0 2) (hs01 0 (by decide))).const_mul 5).deriv
  have e1 : spatialCoordDeriv (W v 1) z 1 = _ :=
    ((hd_gw (hU 1) (hDk 1 0) (hDk 1 2) (hs01 1 (by decide))).const_mul 5).deriv
  have e2 : spatialCoordDeriv (W v 2) z 2 = _ :=
    (((hd_gy (hU 2) (hDk 2 0) (hDk 2 1) hs2).const_mul 5).add ((hd_hh (hU 2) hs2).const_mul 2)).deriv
  simp only [Function.update_eq_self] at e0 e1 e2
  rw [Fin.sum_univ_three, e0, e1, e2, M_symm v hv 1 0 z, M_symm v hv 2 0 z, M_symm v hv 2 1 z]
  simp only [U_eq, D_eq, divG, divH, PxV_zero, PwV_zero, PyV_zero, dot_zero_right]
  linear_combination (2 * (1 / z 2)) * dot_comm' (D v 2 z) (U v z)

/-- The residual `hdiv` of the accepted `leafO1_of_divergence'`, discharged. -/
theorem hdiv_proof : ∀ v : SliceCorrection, SliceCore v → ∃ W : Fin 3 → SpatialPoint → ℝ,
      (∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (W j) ∧ HasCompactSupport (W j) ∧ tsupport (W j) ⊆ spatialH) ∧
      ∀ z ∈ spatialH, ∑ j, spatialCoordDeriv (W j) z j =
        5 * divG (flatV (valueAt v z)) (flatV (derivAt v z 0)) (flatV (derivAt v z 1)) (flatV (derivAt v z 2))
            0 0 0 (1 / z 2)
          + 2 * divH (flatV (valueAt v z)) (flatV (derivAt v z 2)) (1 / z 2) :=
  fun v hv => ⟨W v, W_support v hv, div_identity v hv⟩

/-- (O1), unconditional: `∫ spatialDensity f ≤ 5 ∫ H0Density f` for every SliceCore `f`. -/
theorem leafO1 : LeafO1Statement := leafO1_of_divergence' hdiv_proof

end KWLeafO128

#print axioms KWLeafO128.sD_symm
#print axioms KWLeafO128.W_support
#print axioms KWLeafO128.div_identity
#print axioms KWLeafO128.hdiv_proof
#print axioms KWLeafO128.leafO1
set_option pp.all true in
#check @KWLeafO128.leafO1
set_option pp.all true in
#check @KWLeafO128.hdiv_proof
set_option pp.all true in
#print KWLeafO112.LeafO1Statement
