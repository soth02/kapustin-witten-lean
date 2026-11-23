import A1IntegralBound

/-! Actual height-weight differentiation on the compact coefficient core.
The weighted first-order coefficient shear is derived, not supplied. -/
noncomputable section
namespace KWA1IntegralWeight
open KWTargetPerturbation KWTargetEnergy KWTargetApproximation KWMinimumTarget
open KWAlignedAugmentedSource KWWeightedAugmentedSource KWA1IntegralBound
open KWRegularityImports KWCoreEnergyFinite KWQuadraticEnergy KWA2CoreSobolev
open KWStaticKWDerivatives (slice coordDeriv)
open KWStaticKWAlgebra MeasureTheory Set
open scoped ContDiff ENNReal

private theorem inverse_weight_derivative (nu y:ℝ) (hy:0<y) :
    HasDerivAt (fun z=> (weight nu z)⁻¹)
      (-nu/(y*(1+y))*(weight nu y)⁻¹) y := by
  have hd:HasDerivAt (fun z:ℝ=>z/(1+z)) ((1+y-y)/(1+y)^2) y:=by
    convert (hasDerivAt_id y).div ((hasDerivAt_const y (1:ℝ)).add (hasDerivAt_id y))
      (by linarith:1+y≠0) using 1; simp
  have hr:0<y/(1+y):=div_pos hy (by linarith)
  have hh:=hd.rpow_const (p:=-nu) (Or.inl (ne_of_gt hr))
  have he:((1+y-y)/(1+y)^2)*(-nu)*(y/(1+y))^(-nu-1)=
      -nu/(y*(1+y))*(weight nu y)⁻¹ := by
    rw [Real.rpow_sub hr,Real.rpow_one,Real.rpow_neg hr.le]
    unfold weight
    field_simp
    ring
  rw [he] at hh
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds hy] with z hz
  simp only [weight,Real.rpow_neg (div_pos hz (by linarith:0<1+z)).le]

private theorem coefficient_smooth (u:Correction) (hu:Core u) (i:Slot) :
    ContDiff ℝ (∞:WithTop ℕ∞) (fun p=>coefficient u p i) := by
  by_cases hi:i.1=0
  · simpa [coefficient,hi] using (contDiff_pi.mp ((contDiff_pi.mp hu.1.fst) i.2.1)) i.2.2
  · simpa [coefficient,hi] using (contDiff_pi.mp ((contDiff_pi.mp hu.1.snd) i.2.1)) i.2.2

private theorem scalar_weighted_derivative (nu:ℝ) (f:Point→ℝ)
    (hf:ContDiff ℝ (∞:WithTop ℕ∞) f) (p:Point) (hp:p∈halfSpace) (axis:Fin 4) :
    coordDeriv (fun q=>(weight nu (q 3))⁻¹*f q) p axis =
      (weight nu (p 3))⁻¹*coordDeriv f p axis-
        (if axis=3 then nu/(1+p 3)*((weight nu (p 3))⁻¹*f p/p 3) else 0) := by
  have hf':DifferentiableAt ℝ (slice f p axis) (p axis) := by
    have h0:DifferentiableAt ℝ f (Function.update p axis (p axis)):=by
      simpa using hf.differentiable (by simp) p
    exact h0.comp (p axis) (hasDerivAt_update p axis (p axis)).differentiableAt
  have hdf:HasDerivAt (slice f p axis) (coordDeriv f p axis) (p axis):=hf'.hasDerivAt
  by_cases ha:axis=3
  · subst axis
    have hh:=(inverse_weight_derivative nu (p 3) hp).mul hdf
    have hx:HasDerivAt (slice (fun q=>(weight nu (q 3))⁻¹*f q) p 3)
        (-nu/(p 3*(1+p 3))*(weight nu (p 3))⁻¹*f p+
          (weight nu (p 3))⁻¹*coordDeriv f p 3) (p 3):=by
      simpa [slice] using hh
    rw [show coordDeriv (fun q=>(weight nu (q 3))⁻¹*f q) p 3=_ from hx.deriv]
    simp only [ite_true]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  · have hh:=(hasDerivAt_const (p axis) ((weight nu (p 3))⁻¹)).mul hdf
    have hx:HasDerivAt (slice (fun q=>(weight nu (q 3))⁻¹*f q) p axis)
        ((weight nu (p 3))⁻¹*coordDeriv f p axis) (p axis):=by
      change HasDerivAt (fun t=>(weight nu ((Function.update p axis t) 3))⁻¹*
        f (Function.update p axis t)) _ _
      simpa only [slice,Function.update_of_ne (Ne.symm ha),zero_mul,zero_add] using hh
    rw [show coordDeriv (fun q=>(weight nu (q 3))⁻¹*f q) p axis=_ from hx.deriv]
    simp [ha]

private def heightShiftLinear : JetValue→ₗ[ℝ]JetValue where
  toFun x:=(WithLp.equiv 2 _).symm (fun i:Fin 5×Slot=>if i.1=4 then x (0,i.2) else 0)
  map_add' x y:=by ext i; simp; split <;> simp_all
  map_smul' c x:=by ext i; simp

def heightShift : JetValue→L[ℝ]JetValue := heightShiftLinear.toContinuousLinearMap

theorem heightShift_apply (x:JetValue) (i:Fin 5×Slot) :
    heightShift x i=if i.1=4 then x (0,i.2) else 0 := rfl

theorem heightShift_bound (x:JetValue) : ‖heightShift x‖≤‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hs:‖heightShift x‖^2=∑j:Slot,(x (0,j))^2 := by
    rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
    simp [heightShift_apply,Fintype.sum_prod_type,Fin.sum_univ_succ]
  rw [hs,EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _=>sq_nonneg _))]
  simp only [Real.norm_eq_abs,sq_abs]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.single_le_sum (s:=Finset.univ) (a:=(0:Fin 5))
    (f:=fun j:Fin 5=>∑k:Slot,(x (j,k))^2)
  · intro i hi; exact Finset.sum_nonneg (fun j hj=>sq_nonneg _)
  · exact Finset.mem_univ _

def jetShear (t:ℝ) : JetValue→L[ℝ]JetValue := ContinuousLinearMap.id ℝ _+t • heightShift

theorem jetShear_bound (t:ℝ) (x:JetValue) : ‖jetShear t x‖≤(1+|t|)*‖x‖ := by
  calc
    _≤‖x‖+|t| * ‖heightShift x‖ := by simpa [jetShear,norm_smul,Real.norm_eq_abs] using norm_add_le x (t • heightShift x)
    _≤‖x‖+|t| * ‖x‖ := by gcongr; exact heightShift_bound x
    _=_ := by ring

private theorem coefficient_weighted (nu:ℝ) (u:Correction) (p:Point) (i:Slot) :
    coefficient (weightedCorrection nu u) p i=(weight nu (p 3))⁻¹*coefficient u p i := by
  unfold coefficient weightedCorrection
  split <;> rfl

/-- Exact weighting of all120 actual jets. The shear adds the actual
logarithmic weight derivative in the height slot only. -/
theorem actual_weighted_jet (nu:ℝ) (u:Correction) (hu:Core u) (p:Point) (hp:p∈halfSpace) :
    (weight nu (p 3))⁻¹ • energyJet 0 u p=
      jetShear (nu/(1+p 3)) (energyJet nu u p) := by
  have hw:weightedCorrection 0 u=u:=by ext q i k <;> simp [weightedCorrection,weight]
  have hd (axis:Fin 4) (i:Slot) :
      (weight nu (p 3))⁻¹*energyJet 0 u p (axis.succ,i)=
        energyJet nu u p (axis.succ,i)+
          (if axis=3 then nu/(1+p 3)*energyJet nu u p (0,i) else 0) := by
    rw [energyJet_derivative,energyJet_derivative,energyJet_hardy,hw]
    have he:(fun q=>coefficient (weightedCorrection nu u) q i)=
        fun q=>(weight nu (q 3))⁻¹*coefficient u q i:=funext (fun q=>coefficient_weighted nu u q i)
    rw [he,scalar_weighted_derivative nu _ (coefficient_smooth u hu i) p hp axis,
      coefficient_weighted]
    split <;> ring
  ext i
  obtain ⟨j,i⟩:=i
  fin_cases j
  · change (weight nu (p 3))⁻¹*energyJet 0 u p (0,i)=
      energyJet nu u p (0,i)+nu/(1+p 3)*(if (0:Fin 5)=4 then energyJet nu u p (0,i) else 0)
    rw [if_neg (by decide:(0:Fin 5)≠4)]
    rw [energyJet_hardy,energyJet_hardy,hw,coefficient_weighted]
    norm_num
    ring
  · simpa [jetShear,heightShift_apply] using hd 0 i
  · simpa [jetShear,heightShift_apply] using hd 1 i
  · simpa [jetShear,heightShift_apply] using hd 2 i
  · simpa [jetShear,heightShift_apply] using hd 3 i

def conjugatedCoefficients (nu:ℝ) (A:Point→(JetValue→L[ℝ]Value))
    (p:Point) : JetValue→L[ℝ]Value :=
  (A p).comp (jetShear (nu/(1+p 3)))

/-- The actual weighted coefficient expansion is derived from the
unweighted expansion by the proved product rule. -/
theorem coefficientExpansion_weighted (d:Data) (s:Amplitude) (nu:ℝ)
    (A:Point→(JetValue→L[ℝ]Value)) (hexp:CoefficientExpansion d s 0 A) :
    CoefficientExpansion d s nu (conjugatedCoefficients nu A) := by
  intro u hu p hp
  have h0:operatorDifference d s u p=A p (energyJet 0 u p):=by
    simpa [weightedOutput,weight] using hexp u hu p hp
  calc
    _=(weight nu (p 3))⁻¹ • A p (energyJet 0 u p):=congrArg
      (fun z=>(weight nu (p 3))⁻¹ • z) h0
    _=A p ((weight nu (p 3))⁻¹ • energyJet 0 u p):=by simp
    _=conjugatedCoefficients nu A p (energyJet nu u p):=by
      rw [actual_weighted_jet nu u hu p hp]
      rfl

theorem conjugated_coefficient_bound (s:Amplitude) (nu K:ℝ) (hnu:0≤nu) (hK:0≤K)
    (A:Point→(JetValue→L[ℝ]Value))
    (hA:∀p∈halfSpace,‖A p‖≤K*amplitudeSize s) (p:Point) (hp:p∈halfSpace) :
    ‖conjugatedCoefficients nu A p‖≤(K*(1+nu))*amplitudeSize s := by
  have hr:0≤amplitudeSize s:=by unfold amplitudeSize; positivity
  have hy:0<p 3:=hp
  have ht:|nu/(1+p 3)|≤nu := by
    rw [abs_of_nonneg (div_nonneg hnu (by linarith))]
    exact div_le_self hnu (by linarith)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  calc
    _≤‖A p‖*‖jetShear (nu/(1+p 3)) x‖:=(A p).le_opNorm _
    _≤K*amplitudeSize s*((1+|nu/(1+p 3)|)*‖x‖):=by
      gcongr
      · exact hA p hp
      · exact jetShear_bound _ x
    _≤K*amplitudeSize s*((1+nu)*‖x‖):=by gcongr
    _=((K*(1+nu))*amplitudeSize s)*‖x‖:=by ring

/-- Actual weighted L2 perturbation estimate from only the unweighted
coefficient expansion/bounds. Weight differentiation supplies1+nu. -/
theorem actual_weighted_from_unweighted (d:Data) (s:Amplitude) (nu K:ℝ)
    (hnu:0≤nu) (hK:0≤K) (A:Point→(JetValue→L[ℝ]Value))
    (hexp:CoefficientExpansion d s 0 A)
    (hA:∀p∈halfSpace,‖A p‖≤K*amplitudeSize s) (u:Correction) (hu:Core u) :
    sourceNorm (weightedOutput nu (operatorDifference d s u))≤
      ENNReal.ofReal (5*(K*(1+nu))*amplitudeSize s)*weightedEnergy nu u ∧
    sourceNorm (weightedOutput nu (operatorDifference d s u))<⊤ :=
  actual_weighted_operator_bound d s nu (K*(1+nu)) (by positivity)
    (conjugatedCoefficients nu A) (coefficientExpansion_weighted d s nu A hexp)
    (conjugated_coefficient_bound s nu K hnu hK A hA) u hu

end KWA1IntegralWeight
