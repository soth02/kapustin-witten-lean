import ApproximationSource
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The actual augmented correction output and its coordinate pullback.
Rows01,02,03,12,13,23 transform as a two-form using the exterior-square
Jacobian. Physical negative codivergence G and background gauge S are
Lie-algebra-valued scalars and transform by composition. This is a pullback
of outputs, not covariance of the Euclidean KW operator under arbitrary
coordinate maps, and not a completed source or correction space. -/
noncomputable section
namespace KWAlignedAugmentedSource
open KWTargetPerturbation KWTargetSource KWStaticKWAlgebra

abbrev Value := Fin 8→Vec
abbrev Output := Point→Value

def appendGauge (E:SourceValue) (S:Vec) : Value :=
  ![E 0,E 1,E 2,E 3,E 4,E 5,E 6,S]

/-- Both the seven KW rows and the affine background gauge use the actual
fields and canonical coordinate derivatives from the staged target. -/
def augmentedSource (background v:Correction) : Output :=
  fun p=>appendGauge (source (addCorrection background v) p) (gaugeRow background v p)

def zeroGauge (E:Source) : Output := fun p=>appendGauge (E p) 0

def density (E:Value) : ℝ := ∑r:Fin 8,∑k:Fin 3,(E r k)^2

theorem zero_gauge_density (E:Source) (p:Point) :
    density (zeroGauge E p)=sourceDensity E p := by
  simp [density,zeroGauge,appendGauge,sourceDensity,Fin.sum_univ_succ,
    Matrix.vecHead,Matrix.vecTail,Fin.sum_univ_zero]

theorem augmented_zero (background:Correction) (p:Point) :
    augmentedSource background 0 p=zeroGauge (source background) p := by
  rw [augmentedSource,gauge_zero]
  simp [zeroGauge,addCorrection]

private theorem append_zero_iff (E:SourceValue) (S:Vec) :
    appendGauge E S=0 ↔ E=0 ∧ S=0 := by
  constructor
  · intro h
    constructor
    · funext i
      have hi:=congrFun h i.castSucc
      fin_cases i <;> exact hi
    · exact congrFun h 7
  · rintro ⟨rfl,rfl⟩
    simp [appendGauge]

/-- Zero augmented output is exactly all actual KW rows together with the
actual affine background-gauge equation at this physical point. -/
theorem augmented_zero_iff (background v:Correction) (p:Point) :
    augmentedSource background v p=0 ↔
      KWStaticKWReconstruction.FullKW (addCorrection background v).1
        (addCorrection background v).2 p ∧ gaugeRow background v p=0 := by
  rw [augmentedSource,append_zero_iff,source_zero_iff_FullKW]

def pairFirst : Fin 6→Fin 4 := ![0,0,0,1,1,2]
def pairSecond : Fin 6→Fin 4 := ![1,2,3,2,3,3]

/-- J has physical coordinate as its row and reference coordinate as its
column, so these are the actual covector pullback minors. -/
def minor (J:Matrix (Fin 4) (Fin 4) ℝ) (i j a b:Fin 4) : ℝ :=
  J a i*J b j-J b i*J a j

def pullbackValue (J:Matrix (Fin 4) (Fin 4) ℝ) (E:Value) : Value :=
  let two:Fin 6→Vec:=fun r=>∑a:Fin 6,
    minor J (pairFirst r) (pairSecond r) (pairFirst a) (pairSecond a) • E a.castSucc.castSucc
  ![two 0,two 1,two 2,two 3,two 4,two 5,E 6,E 7]

def jacobian (F:Point→Point) (p:Point) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun a i=>(fderiv ℝ F p (coordinateVector i)) a

def coordinatePullback (F:Point→Point) (E:Output) : Output :=
  fun p=>pullbackValue (jacobian F p) (E (F p))

theorem pullback_identity (E:Value) : pullbackValue 1 E=E := by
  ext r k
  fin_cases r <;>
    simp [pullbackValue,minor,pairFirst,pairSecond,Matrix.one_apply,
      Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail,Fin.sum_univ_zero]

theorem coordinate_pullback_id (E:Output) : coordinatePullback id E=E := by
  have hJ (p:Point):jacobian id p=1:=by
    ext a i
    simp [jacobian,coordinateVector,Pi.single_apply,Matrix.one_apply,eq_comm]
  funext p
  simp [coordinatePullback,hJ,pullback_identity]

/-- The two scalar output rows are composed with F, without a determinant
or one-form factor. The two-form rows retain all six Jacobian minors. -/
theorem scalar_pullback_rows (F:Point→Point) (E:Output) (p:Point) :
    coordinatePullback F E p 6=E (F p) 6 ∧
    coordinatePullback F E p 7=E (F p) 7 := by
  constructor <;> rfl

private theorem minor_bound (J:Matrix (Fin 4) (Fin 4) ℝ) (M:ℝ) (hM:0≤M)
    (hJ:∀a i,|J a i|≤M) (i j a b:Fin 4) : |minor J i j a b|≤2*M^2 := by
  calc
    _≤|J a i*J b j|+|J b i*J a j|:=abs_sub _ _
    _≤M*M+M*M:=by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul (hJ a i) (hJ b j) (abs_nonneg _) hM)
        (mul_le_mul (hJ b i) (hJ a j) (abs_nonneg _) hM)
    _=2*M^2:=by ring

theorem pullback_value_bound (J:Matrix (Fin 4) (Fin 4) ℝ) (E:Value)
    (M:ℝ) (hM:0≤M) (hJ:∀a i,|J a i|≤M) :
    ‖pullbackValue J E‖≤max (12*M^2) 1*‖E‖ := by
  have hC:0≤max (12*M^2) 1:=le_trans (by positivity) (le_max_left _ _)
  have ht (r:Fin 6):‖∑a:Fin 6,
      minor J (pairFirst r) (pairSecond r) (pairFirst a) (pairSecond a) • E a.castSucc.castSucc‖
        ≤max (12*M^2) 1*‖E‖:=by
    apply (norm_sum_le _ _).trans
    calc
      _≤∑_a:Fin 6,(2*M^2)*‖E‖:=by
        apply Finset.sum_le_sum
        intro a _
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul (minor_bound J M hM hJ _ _ _ _) (norm_le_pi_norm E _)
          (norm_nonneg _) (by positivity)
      _=12*M^2*‖E‖:=by simp; ring
      _≤max (12*M^2) 1*‖E‖:=mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hs (r:Fin 8):‖E r‖≤max (12*M^2) 1*‖E‖:=
    (norm_le_pi_norm E r).trans (by nlinarith [le_max_right (12*M^2) 1,norm_nonneg E])
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hC (norm_nonneg E))).mpr
  intro r
  fin_cases r
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact ht 3
  · exact ht 4
  · exact ht 5
  · exact hs 6
  · exact hs 7

private theorem density_nonneg (E:Value) : 0≤density E:=
  Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))

private theorem norm_sq_le_density (E:Value) : ‖E‖^2≤density E := by
  have hnon:=density_nonneg E
  have hentry (r:Fin 8) (k:Fin 3):(E r k)^2≤density E:=
    (Finset.single_le_sum (fun k _=>sq_nonneg (E r k)) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (fun r _=>Finset.sum_nonneg (fun k _=>sq_nonneg (E r k))) (Finset.mem_univ r))
  have hb:‖E‖≤Real.sqrt (density E):=by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro r
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
    intro k
    have hh:=hentry r k
    rw [Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _)).mp (by simpa [sq_abs,Real.sq_sqrt hnon] using hh)
  nlinarith [Real.sq_sqrt hnon,Real.sqrt_nonneg (density E),norm_nonneg E]

private theorem density_le_norm_sq (E:Value) : density E≤24*‖E‖^2 := by
  have hentry (r:Fin 8) (k:Fin 3):(E r k)^2≤‖E‖^2:=by
    have hh:|E r k|≤‖E‖:=(norm_le_pi_norm (E r) k).trans (norm_le_pi_norm E r)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hh 2
  calc
    _≤∑_r:Fin 8,∑_k:Fin 3,‖E‖^2:=
      Finset.sum_le_sum (fun r _=>Finset.sum_le_sum (fun k _=>hentry r k))
    _=24*‖E‖^2:=by simp; ring

/-- A deliberately non-sharp finite bound in the actual 24-component
Euclidean sum of squares. It neither asserts volume preservation nor
operator covariance. -/
theorem coordinate_density_bound (F:Point→Point) (E:Output) (p:Point)
    (M:ℝ) (hM:0≤M) (hJ:∀a i,|(fderiv ℝ F p (coordinateVector i)) a|≤M) :
    density (coordinatePullback F E p)≤
      24*(max (12*M^2) 1)^2*density (E (F p)) := by
  have hb:=pullback_value_bound (jacobian F p) (E (F p)) M hM hJ
  have hsq:=pow_le_pow_left₀ (norm_nonneg _) hb 2
  change ‖coordinatePullback F E p‖^2≤(max (12*M^2) 1*‖E (F p)‖)^2 at hsq
  calc
    _≤24*‖coordinatePullback F E p‖^2:=density_le_norm_sq _
    _≤24*(max (12*M^2) 1*‖E (F p)‖)^2:=mul_le_mul_of_nonneg_left hsq (by norm_num)
    _=24*(max (12*M^2) 1)^2*‖E (F p)‖^2:=by ring
    _≤24*(max (12*M^2) 1)^2*density (E (F p)):=
      mul_le_mul_of_nonneg_left (norm_sq_le_density _) (by positivity)

/-- A literal rank-one affine coordinate change. axis0,c1 is time dilation
by2; axis2,c is the shear t'=t+c*w. These maps preserve the height. -/
def rankOneMap (axis:Fin 4) (c:ℝ) (p:Point) : Point :=
  p+(c*p axis) • coordinateVector 0

private theorem rank_one_jacobian (axis:Fin 4) (c:ℝ) (p:Point) (a i:Fin 4) :
    jacobian (rankOneMap axis c) p a i=
      (if a=i then 1 else 0)+c*(if axis=i then 1 else 0)*(if a=0 then 1 else 0) := by
  have hh:=(hasFDerivAt_id p).add
    (((ContinuousLinearMap.proj axis:Point→L[ℝ]ℝ).hasFDerivAt.const_mul c).smul_const (coordinateVector 0))
  change HasFDerivAt (rankOneMap axis c) _ p at hh
  rw [jacobian,hh.fderiv]
  simp [coordinateVector,Pi.single_apply,eq_comm,mul_assoc]
  split_ifs <;> simp_all [Pi.single_apply]

def fixtureOutput : Output := fun _=>
  ![![1,0,0],0,0,0,0,0,![1,0,0],![1,0,0]]

/-- Genuine nonidentity coordinate test: dt∧dx doubles, while physical
negative codivergence and gauge remain scalar compositions. -/
theorem dilation_fixture (p:Point) :
    coordinatePullback (rankOneMap 0 1) fixtureOutput p 0 0=2 ∧
    coordinatePullback (rankOneMap 0 1) fixtureOutput p 6 0=1 ∧
    coordinatePullback (rankOneMap 0 1) fixtureOutput p 7 0=1 := by
  simp [coordinatePullback,pullbackValue,minor,rank_one_jacobian,fixtureOutput,
    pairFirst,pairSecond,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail]
  norm_num

/-- The exact shear dt'=dt+c*dw sends dt'∧dx to dt∧dx−c*dx∧dw.
This tests the negative minor summand using an actual derivative. -/
theorem shear_fixture (c:ℝ) (p:Point) :
    coordinatePullback (rankOneMap 2 c) fixtureOutput p 3 0= -c ∧
    coordinatePullback (rankOneMap 2 c) fixtureOutput p 0 0=1 ∧
    coordinatePullback (rankOneMap 2 c) fixtureOutput p 6 0=1 ∧
    coordinatePullback (rankOneMap 2 c) fixtureOutput p 7 0=1 := by
  simp [coordinatePullback,pullbackValue,minor,rank_one_jacobian,fixtureOutput,
    pairFirst,pairSecond,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail]

end KWAlignedAugmentedSource
