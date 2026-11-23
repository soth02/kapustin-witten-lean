/-
KnotModel110 — KNOT-MODEL-MATCH-Lean (job knot-model-match-lean-110).
Lean twin of accepted written 078 (knot model match): near each knot p ∈ {+a, −a} the translated,
gauged charge-one model operator H_{1,p,c_p} is conjugate to the corpus operator `origOutput` on `SliceCore`.

* `tau p` is τ_p(x,w,y) = (x+p,w,y); `tauInv p = tau (−p)`.
* `knotGauge a p = ![1, p/a, p/a]` acting on the su(2) index: g_{+a} = id, g_{−a} = diag(1,−1,−1).
* `knotA p`, `knotPhi p` are the 016 §3 knot background with its OWN coefficients: R_p = |z − p e_x|,
  c_p = 2p, e^{−m_p} = 1/(|c_p| y R_p), Re(c_p ζ) = c_p (x−p), Im(c_p ζ) = c_p w (c_p is real).
  They are NOT defined through `spatialA`/`spatialPhi`.
* `rowsWith A Phi` is the background-parametric copy of 015 `origRows`; anchor `rowsWith_anchor` (rfl).
* `knotH p u = outputWith (knotA p) (knotPhi p) u` is H_{1,p,c_p}; `knotPull a p u` is T_p^{-1} u = g_p^{-1} u ∘ τ_p
  (g_p is an involution, `knotGauge_mul_self`, so g_p^{-1} = g_p).
The accepted 036 estimate enters as the NAMED hypothesis `hPhys` (its exact type) and is discharged in
`knot_model_match_actual110` by the accepted Lean theorem `KWPhysEnergy036.actual_physical_estimate036`.
Complex C^24 fields: the operators are real, so the statement applies to real and imaginary parts
separately (each a real `SliceCorrection`); nothing complex is formalized here.
-/
import PhysEnergy036
import OutputNormalization
import A3SliceEnergy
import A3SliceMeasure

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace KWKnotModel110

open MeasureTheory Set Finset
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWStaticKWAlgebra KWAngularOperator
open KWRegularityImports KWCSliceJets

/-! ## 1. Translation τ_p, gauge g_p, pulled field T_p^{-1} u -/

/-- The shift `p e_x` (coordinate 0 is `x`). -/
def knotShift (p : ℝ) : SpatialPoint := Pi.single 0 p

/-- τ_p(x, w, y) = (x + p, w, y). -/
def tau (p : ℝ) (z : SpatialPoint) : SpatialPoint := z + knotShift p

/-- τ_p^{-1}. -/
def tauInv (p : ℝ) (z : SpatialPoint) : SpatialPoint := tau (-p) z

/-- g_p on the su(2) index: `diag(1, p/a, p/a)`; `g_{+a} = id`, `g_{-a} = diag(1,-1,-1)`. -/
def knotGauge (a p : ℝ) : Fin 3 → ℝ := ![1, p / a, p / a]

def gaugeVec (a p : ℝ) (v : Vec) : Vec := fun k => knotGauge a p k * v k

def gaugeFields (a p : ℝ) (F : Fields) : Fields := fun i => gaugeVec a p (F i)

/-- T_p^{-1} u (z) = g_p^{-1} u(τ_p z)  (g_p^{-1} = g_p by `knotGauge_mul_self`). -/
def knotPull (a p : ℝ) (u : SliceCorrection) : SliceCorrection :=
  (fun z => gaugeFields a p (u.1 (tau p z)), fun z => gaugeFields a p (u.2 (tau p z)))

theorem knotGauge_pos (a : ℝ) (ha : 0 < a) : knotGauge a a = ![1, 1, 1] := by
  simp [knotGauge, div_self ha.ne']

theorem knotGauge_neg (a : ℝ) (ha : 0 < a) : knotGauge a (-a) = ![1, -1, -1] := by
  simp [knotGauge, neg_div, div_self ha.ne']

theorem knotGauge_mul_self (a p : ℝ) (ha : 0 < a) (hp : p = a ∨ p = -a) (k : Fin 3) :
    knotGauge a p k * knotGauge a p k = 1 := by
  rcases hp with rfl | rfl
  · rw [knotGauge_pos p ha]; fin_cases k <;> simp
  · rw [knotGauge_neg a ha]; fin_cases k <;> simp

/-! ## 2. The knot background from its own coefficients (016 §3) -/

/-- c_p = P'(p) = 2p for P(z) = z² − a². -/
def knotC (p : ℝ) : ℝ := 2 * p

/-- R_p = |(x − p, w, y)|. -/
def knotR (p : ℝ) (z : SpatialPoint) : ℝ := Real.sqrt ((z 0 - p) ^ 2 + z 1 ^ 2 + z 2 ^ 2)

/-- A_p = T[(∂_w m_p) dx − (∂_x m_p) dw], m_p = log(|c_p| y R_p): ∂_w m_p = w/R_p², ∂_x m_p = (x−p)/R_p². -/
def knotA (p : ℝ) (z : SpatialPoint) : Fin 4 → Fin 3 → ℝ :=
  ![![0, 0, 0], ![z 1 / knotR p z ^ 2, 0, 0], ![-(z 0 - p) / knotR p z ^ 2, 0, 0], ![0, 0, 0]]

/-- Φ_p = (∂_y m_p) T dt + e^{−m_p} N1 dx + e^{−m_p} N2 dw, N1 = Re(c_pζ)X + Im(c_pζ)Y,
N2 = Re(c_pζ)Y − Im(c_pζ)X, e^{−m_p} = 1/(|c_p| y R_p), ζ = (x − p) + i w. -/
def knotPhi (p : ℝ) (z : SpatialPoint) : Fin 4 → Fin 3 → ℝ :=
  ![![1 / z 2 + z 2 / knotR p z ^ 2, 0, 0],
    ![0, knotC p * (z 0 - p) / (|knotC p| * (z 2 * knotR p z)),
      knotC p * z 1 / (|knotC p| * (z 2 * knotR p z))],
    ![0, -(knotC p * z 1) / (|knotC p| * (z 2 * knotR p z)),
      knotC p * (z 0 - p) / (|knotC p| * (z 2 * knotR p z))],
    ![0, 0, 0]]

/-! ## 3. Background-parametric rows (copy of 015 `origRows`) and anchor -/

abbrev Background := SpatialPoint → Fin 4 → Fin 3 → ℝ

def covAW (A : Background) (v : SliceCorrection) (z : SpatialPoint) (i l : Fin 4) : Fin 3 → ℝ :=
  partialA v z l i + bracket (A z i) (aAt v z l)
def covBW (A : Background) (v : SliceCorrection) (z : SpatialPoint) (i l : Fin 4) : Fin 3 → ℝ :=
  partialB v z l i + bracket (A z i) (bAt v z l)
def rowCW (A P : Background) (v : SliceCorrection) (z : SpatialPoint) (i j : Fin 4) : Fin 3 → ℝ :=
  covAW A v z i j - covAW A v z j i - bracket (bAt v z i) (P z j) - bracket (P z i) (bAt v z j)
def rowBW (A P : Background) (v : SliceCorrection) (z : SpatialPoint) (i j : Fin 4) : Fin 3 → ℝ :=
  covBW A v z i j - covBW A v z j i + bracket (aAt v z i) (P z j) - bracket (aAt v z j) (P z i)
def rowGW (A P : Background) (v : SliceCorrection) (z : SpatialPoint) : Fin 3 → ℝ :=
  fun k => -∑ i : Fin 4, (covBW A v z i i k + bracket (aAt v z i) (P z i) k)
def rowSW (A P : Background) (v : SliceCorrection) (z : SpatialPoint) : Fin 3 → ℝ :=
  fun k => ∑ i : Fin 4, (covAW A v z i i k + bracket (P z i) (bAt v z i) k)

def rowsWith (A P : Background) (v : SliceCorrection) (z : SpatialPoint) : Fin 8 → Fin 3 → ℝ :=
  ![rowCW A P v z 0 1 + rowBW A P v z 2 3, rowCW A P v z 0 2 - rowBW A P v z 1 3,
    rowCW A P v z 0 3 + rowBW A P v z 1 2, rowCW A P v z 1 2 + rowBW A P v z 0 3,
    rowCW A P v z 1 3 - rowBW A P v z 0 2, rowCW A P v z 2 3 + rowBW A P v z 0 1,
    rowGW A P v z, rowSW A P v z]

def outputWith (A P : Background) (v : SliceCorrection) (z : SpatialPoint) : OrigVec :=
  (WithLp.equiv 2 _).symm (fun q : Fin 8 × Fin 3 => rowsWith A P v z q.1 q.2)

/-- Anchor: at the corpus background the parametric rows ARE 015 `origRows`. -/
theorem rowsWith_anchor : rowsWith spatialA spatialPhi = origRows := rfl

/-- Anchor: at the corpus background the parametric output IS 015 `origOutput`. -/
theorem outputWith_anchor : outputWith spatialA spatialPhi = origOutput := rfl

/-- H_{1,p,c_p}: the eight static rows with the knot background `knotA p`, `knotPhi p`. -/
def knotH (p : ℝ) (u : SliceCorrection) (z : SpatialPoint) : OrigVec :=
  outputWith (knotA p) (knotPhi p) u z

/-! ## 4. Pointwise lemmas -/

theorem tau_apply (p : ℝ) (z : SpatialPoint) (j : Fin 3) : tau p z j = z j + knotShift p j := rfl

theorem tau_tauInv (p : ℝ) (z : SpatialPoint) : tau p (tauInv p z) = z := by
  funext j; simp only [tauInv, tau, Pi.add_apply, knotShift]
  by_cases hj : j = 0
  · subst hj; simp
  · simp [Pi.single_eq_of_ne hj]

theorem tau_two (p : ℝ) (z : SpatialPoint) : tau p z 2 = z 2 := by
  simp [tau, knotShift, Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)]

theorem tau_update (p : ℝ) (z : SpatialPoint) (j : Fin 3) (t : ℝ) :
    tau p (Function.update z j t) = Function.update (tau p z) j (t + knotShift p j) := by
  funext i
  by_cases h : i = j
  · subst h; simp [tau]
  · simp [tau, Function.update_apply, h]

/-- Translation and a constant factor commute with the literal coordinate derivative
(no differentiability hypothesis: `deriv_const_mul_field'`, `deriv_comp_add_const`). -/
theorem spatialCoordDeriv_pull (c p : ℝ) (F : SpatialPoint → ℝ) (z : SpatialPoint) (j : Fin 3) :
    spatialCoordDeriv (fun q => c * F (tau p q)) z j = c * spatialCoordDeriv F (tau p z) j := by
  unfold spatialCoordDeriv
  simp only [tau_update]
  rw [deriv_const_mul_field']
  show c * deriv (fun s => F (Function.update (tau p z) j (s + knotShift p j))) (z j) = _
  rw [deriv_comp_add_const (f := fun s => F (Function.update (tau p z) j s))]
  rfl

theorem sliceCoefficient_pull (a p : ℝ) (u : SliceCorrection) (q : SpatialPoint) (s : Slot) :
    sliceCoefficient (knotPull a p u) q s = knotGauge a p s.2.2 * sliceCoefficient u (tau p q) s := by
  unfold sliceCoefficient knotPull gaugeFields gaugeVec
  split_ifs <;> rfl

theorem aAt_pull (a p : ℝ) (u : SliceCorrection) (z : SpatialPoint) (l : Fin 4) :
    aAt (knotPull a p u) z l = gaugeVec a p (aAt u (tau p z) l) := by
  funext k; simp [aAt, valueAt_apply, sliceCoefficient_pull, gaugeVec]

theorem bAt_pull (a p : ℝ) (u : SliceCorrection) (z : SpatialPoint) (l : Fin 4) :
    bAt (knotPull a p u) z l = gaugeVec a p (bAt u (tau p z) l) := by
  funext k; simp [bAt, valueAt_apply, sliceCoefficient_pull, gaugeVec]

theorem derivAt_pull (a p : ℝ) (u : SliceCorrection) (z : SpatialPoint) (j : Fin 3) (s : Slot) :
    derivAt (knotPull a p u) z j s = knotGauge a p s.2.2 * derivAt u (tau p z) j s := by
  simp only [derivAt_apply, sliceCoefficient_pull]
  exact spatialCoordDeriv_pull _ p (fun q => sliceCoefficient u q s) z j

theorem partialA_pull (a p : ℝ) (u : SliceCorrection) (z : SpatialPoint) (l i : Fin 4) :
    partialA (knotPull a p u) z l i = gaugeVec a p (partialA u (tau p z) l i) := by
  funext k
  fin_cases i
  · simp [partialA, gaugeVec]
  · exact derivAt_pull a p u z 0 (0, l, k)
  · exact derivAt_pull a p u z 1 (0, l, k)
  · exact derivAt_pull a p u z 2 (0, l, k)

theorem partialB_pull (a p : ℝ) (u : SliceCorrection) (z : SpatialPoint) (l i : Fin 4) :
    partialB (knotPull a p u) z l i = gaugeVec a p (partialB u (tau p z) l i) := by
  funext k
  fin_cases i
  · simp [partialB, gaugeVec]
  · exact derivAt_pull a p u z 0 (1, l, k)
  · exact derivAt_pull a p u z 1 (1, l, k)
  · exact derivAt_pull a p u z 2 (1, l, k)

/-- The knot background is the g_p-gauged corpus background at τ_p^{-1} z (|c_p| cancels). -/
theorem knotA_eq (a p : ℝ) (ha : 0 < a) (hp : p = a ∨ p = -a) (z : SpatialPoint) (i : Fin 4) :
    knotA p z i = gaugeVec a p (spatialA (tauInv p z) i) := by
  have hR : knotR p z = spatialR (tauInv p z) := by
    simp [knotR, spatialR, tauInv, tau, knotShift, sub_eq_add_neg,
      Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
  funext k
  rcases hp with rfl | rfl
  · rw [gaugeVec, knotGauge_pos p ha]
    fin_cases i <;> fin_cases k <;>
      simp [knotA, spatialA, hR, tauInv, tau, knotShift, sub_eq_add_neg,
        Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide)]
  · rw [gaugeVec, knotGauge_neg a ha]
    fin_cases i <;> fin_cases k <;>
      simp [knotA, spatialA, hR, tauInv, tau, knotShift, sub_eq_add_neg,
        Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide)]

theorem knotPhi_eq (a p : ℝ) (ha : 0 < a) (hp : p = a ∨ p = -a) (z : SpatialPoint) (i : Fin 4) :
    knotPhi p z i = gaugeVec a p (spatialPhi (tauInv p z) i) := by
  have hR : knotR p z = spatialR (tauInv p z) := by
    simp [knotR, spatialR, tauInv, tau, knotShift, sub_eq_add_neg,
      Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide),
      Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
  have h0 : tauInv p z 0 = z 0 - p := by simp [tauInv, tau, knotShift, sub_eq_add_neg]
  have h1 : tauInv p z 1 = z 1 := by
    simp [tauInv, tau, knotShift, Pi.single_eq_of_ne (show (1 : Fin 3) ≠ 0 by decide)]
  have h2 : tauInv p z 2 = z 2 := by
    simp [tauInv, tau, knotShift, Pi.single_eq_of_ne (show (2 : Fin 3) ≠ 0 by decide)]
  funext k
  rcases hp with rfl | rfl
  · have hne : p ≠ 0 := ha.ne'
    have hC : knotC p ≠ 0 := by simp [knotC, hne]
    have hc : |knotC p| = knotC p := abs_of_pos (by simp [knotC]; linarith)
    have hcd : ∀ x y : ℝ, knotC p * x / (|knotC p| * y) = x / y := fun x y => by
      rw [hc, mul_div_mul_left _ _ hC]
    rw [gaugeVec, knotGauge_pos p ha]
    fin_cases i <;> fin_cases k <;> simp [knotPhi, spatialPhi, hR, h0, h1, h2, hcd, neg_div] <;> ring
  · have hne : a ≠ 0 := ha.ne'
    have hC : knotC (-a) ≠ 0 := by simp [knotC, hne]
    have hc : |knotC (-a)| = -knotC (-a) := abs_of_neg (by simp [knotC]; linarith)
    have hcd : ∀ x y : ℝ, knotC (-a) * x / (|knotC (-a)| * y) = -(x / y) := fun x y => by
      rw [hc, neg_mul, ← mul_neg, mul_div_mul_left _ _ hC, div_neg]
    rw [gaugeVec, knotGauge_neg a ha]
    fin_cases i <;> fin_cases k <;> simp [knotPhi, spatialPhi, hR, h0, h1, h2, hcd, neg_div] <;> ring

end KWKnotModel110
