import A3HolderRows

/-! Finite gauge jets in physical coordinates. The right logarithmic derivative
is k=(dU)U^{-1}; its Maurer-Cartan equation has the positive bracket sign.
This module does not assert these supplied arrays are derivatives of a gauge. -/
noncomputable section
namespace KWA3GaugeJet
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol

private theorem bracket_add_left (a b c : Vec) : bracket (a+b) c=bracket a c+bracket b c := by
  ext i; fin_cases i <;> simp [bracket] <;> ring
private theorem bracket_sub_left (a b c : Vec) : bracket (a-b) c=bracket a c-bracket b c := by
  ext i; fin_cases i <;> simp [bracket] <;> ring
private theorem bracket_sub_right (a b c : Vec) : bracket a (b-c)=bracket a b-bracket a c := by
  ext i; fin_cases i <;> simp [bracket] <;> ring
private theorem bracket_skew (a b : Vec) : bracket a b= -bracket b a := by
  ext i; fin_cases i <;> simp [bracket] <;> ring

def mappedFields (L : Vec →ₗ[ℝ] Vec) (v : Fields) : Fields := fun i => L (v i)
def gaugeConnection (L : Vec →ₗ[ℝ] Vec) (k A : Fields) : Fields := fun i => L (A i)-k i
def homogeneousJets (L : Vec →ₗ[ℝ] Vec) (k v : Fields) (dv : Jets) : Jets :=
  fun i j => L (dv i j)+bracket (k i) (L (v j))
def connectionJets (L : Vec →ₗ[ℝ] Vec) (k A : Fields) (dA dk : Jets) : Jets :=
  fun i j => L (dA i j)+bracket (k i) (L (A j))-dk i j

variable (L : Vec →ₗ[ℝ] Vec)
variable (hL : ∀ v w : Vec, bracket (L v) (L w)=L (bracket v w))
include hL

/-- The gauge derivative cancels against the minus right logarithmic connection. -/
theorem covariant_jet (k A v : Fields) (dv : Jets) (i j : Fin 4) :
    cov (gaugeConnection L k A) (mappedFields L v) (homogeneousJets L k v dv) i j =
      L (cov A v dv i j) := by
  simp only [cov,gaugeConnection,mappedFields,homogeneousJets,bracket_sub_left,hL,map_add]
  abel

omit hL in
theorem hodge_map (F : Fin 4 → Fin 4 → Vec) (i j : Fin 4) :
    hodge (fun r s => L (F r s)) i j = L (hodge F i j) := by
  fin_cases i <;> fin_cases j <;> simp [hodge]

/-- Connection curvature covariance requires the actual Maurer-Cartan sign. -/
theorem curvature_jet (k A : Fields) (dA dk : Jets)
    (hMC : ∀ i j, dk i j-dk j i=bracket (k i) (k j)) (i j : Fin 4) :
    curvature (gaugeConnection L k A) (connectionJets L k A dA dk) i j =
      L (curvature A dA i j) := by
  simp only [curvature,gaugeConnection,connectionJets,bracket_sub_left,bracket_sub_right,hL,
    map_add,map_sub]
  rw [bracket_skew (L (A i)) (k j),←hMC i j]
  abel

/-- Exterior covariant differentiation of the Higgs field has no second gauge jet. -/
theorem exterior_jet (k A P : Fields) (dP : Jets) (i j : Fin 4) :
    KWStaticKWAlgebra.exterior (gaugeConnection L k A) (mappedFields L P)
      (homogeneousJets L k P dP) i j = L (KWStaticKWAlgebra.exterior A P dP i j) := by
  simp only [KWStaticKWAlgebra.exterior,gaugeConnection,mappedFields,homogeneousJets,
    bracket_sub_left,hL,map_add,map_sub]
  abel

theorem kw_jet (k A P : Fields) (dA dP dk : Jets)
    (hMC : ∀ i j, dk i j-dk j i=bracket (k i) (k j)) (i j : Fin 4) :
    kwRow (gaugeConnection L k A) (mappedFields L P)
      (connectionJets L k A dA dk) (homogeneousJets L k P dP) i j =
      L (kwRow A P dA dP i j) := by
  rw [kwRow,curvature_jet L hL k A dA dk hMC]
  simp only [mappedFields,hL]
  have he : KWStaticKWAlgebra.exterior (gaugeConnection L k A) (mappedFields L P)
      (homogeneousJets L k P dP) = fun i j => L (KWStaticKWAlgebra.exterior A P dP i j) := by
    funext i j; exact exterior_jet L hL k A P dP i j
  rw [he,hodge_map]
  simp [kwRow]

theorem codivergence_jet (k A P : Fields) (dP : Jets) :
    codivergence (gaugeConnection L k A) (mappedFields L P)
      (homogeneousJets L k P dP) = L (codivergence A P dP) := by
  change -(cov (gaugeConnection L k A) (mappedFields L P) (homogeneousJets L k P dP) 0 0 +
    cov (gaugeConnection L k A) (mappedFields L P) (homogeneousJets L k P dP) 1 1 +
    cov (gaugeConnection L k A) (mappedFields L P) (homogeneousJets L k P dP) 2 2 +
    cov (gaugeConnection L k A) (mappedFields L P) (homogeneousJets L k P dP) 3 3) = _
  simp only [covariant_jet L hL,map_neg,map_add]
  simp [codivergence,cov]

/-- The affine background gauge row transforms with the SAME homogeneous
correction. It is not replaced by gauge relative to a different reference. -/
theorem affine_gauge_jet (k A P a b : Fields) (da : Jets) :
    gaugeS (gaugeConnection L k A) (mappedFields L P) (mappedFields L a) (mappedFields L b)
      (homogeneousJets L k a da) = L (gaugeS A P a b da) := by
  simp only [gaugeS,covariant_jet L hL,mappedFields,hL,map_add]

end KWA3GaugeJet




