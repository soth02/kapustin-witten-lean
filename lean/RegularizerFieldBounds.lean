import OrdinaryReferenceBounds
import ActualRemainderJets

noncomputable section
namespace KWRegularizerFieldBounds
open KWTargetApproximation KWTargetPerturbation KWStaticKWAlgebra
open KWTargetFermiConnectionJets KWTargetFermiResidualProfile KWTargetFermiProfileTangential
open KWTargetFermiRegularizerBounds KWOrdinaryReferenceBounds KWOrdinaryTransitionRegion
open KWActualRemainderJets KWTargetBoundary
open KWStaticKWDerivatives (coordDeriv HasCoordDeriv coordDeriv_eq)

/-- Total field identity; at a root both polynomial numerators vanish. -/
theorem regularizer_phase (d : Data) (p : Point) :
    regularizer d p=modulusRatio d p • boundaryT1 d (boundaryPoint p) := by
  have hr : Pr d (extendPoint (boundaryPoint p) 0)=Pr d p := rfl
  have hi : Pi d (extendPoint (boundaryPoint p) 0)=Pi d p := rfl
  by_cases hb : boundaryModulus d (boundaryPoint p)=0
  · have hsq := Real.sq_sqrt (add_nonneg (sq_nonneg (Pr d p)) (sq_nonneg (Pi d p)))
    have hm : Real.sqrt ((Pr d p)^2+(Pi d p)^2)=0 := by
      simpa [boundaryModulus,hr,hi] using hb
    rw [hm] at hsq
    have hpr : Pr d p=0 := by nlinarith [sq_nonneg (Pi d p)]
    have hpi : Pi d p=0 := by nlinarith [sq_nonneg (Pr d p)]
    simp [regularizer,modulusRatio,hb,M1,hpr,hpi]
  · ext k
    fin_cases k <;>
      simp [regularizer,modulusRatio,boundaryT1,M1,hr,hi,Pi.smul_apply,smul_eq_mul]
    all_goals
      ring_nf
      simp only [mul_assoc,mul_inv_cancel₀ hb,mul_one]

private theorem ratio_has_coord (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) (axis : Fin 4) :
    HasCoordDeriv (modulusRatio d) p axis (coordDeriv (modulusRatio d) p axis) := by
  have h : DifferentiableAt ℝ (modulusRatio d) (Function.update p axis (p axis)) := by
    simpa using (ratio_smooth_at d p hp ho).differentiableAt (by norm_num)
  exact (h.comp (p axis) (hasDerivAt_update p axis (p axis)).differentiableAt).hasDerivAt

theorem regularizer_jets (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) (axis : Fin 4) (k : Fin 3) :
    coordDeriv (fun q=>regularizer d q k) p axis=
      coordDeriv (modulusRatio d) p axis*boundaryT1 d (boundaryPoint p) k+
      modulusRatio d p*coordDeriv (fun q=>boundaryT1 d (boundaryPoint q) k) p axis := by
  have he : (fun q=>regularizer d q k)=
      (fun q=>modulusRatio d q*boundaryT1 d (boundaryPoint q) k) := by
    funext q
    exact congrFun (regularizer_phase d q) k
  rw [he]
  have hphase := phase_has_coord_derivatives d p ho axis k
  rw [coordDeriv_eq (KWStaticKWDerivatives.hasCoordDeriv_mul (ratio_has_coord d p hp ho axis) hphase),
    coordDeriv_eq hphase]

/-- Actual J1,J2 values and all four canonical first derivatives, uniform
down to positive height zero on the fixed ordinary region. -/
theorem regularizer_field_bounds (d : Data) (hd : ValidData d) :
    ∃C : ℝ, 0≤C ∧ ∀q∈ordinaryRegion d, ∀y : ℝ, 0<y → y≤d.Y →
      ∀axis : Fin 4, ∀k : Fin 3,
        |regularizer d (extendPoint q y) k|≤1 ∧
        |secondRegularizer d (extendPoint q y) k|≤1 ∧
        |coordDeriv (fun p=>regularizer d p k) (extendPoint q y) axis|≤C ∧
        |coordDeriv (fun p=>secondRegularizer d p k) (extendPoint q y) axis|≤C := by
  obtain ⟨P,hP,hphase⟩ := phase_bounds d hd
  obtain ⟨hR,hratio⟩ := regularizer_bounds d hd
  have hY : 0<d.Y := hd.2.2.2.2.1
  let C := regularizerDerivativeConstant d*d.Y+P
  have hC : 0≤C := add_nonneg (mul_nonneg hR hY.le) hP
  refine ⟨C,hC,?_⟩
  intro q hq y hy hyY axis k
  have hproj : boundaryPoint (extendPoint q y)=q := by ext j; fin_cases j <;> rfl
  have ho : boundaryPoint (extendPoint q y)∈ordinaryBoundary d := by
    rw [hproj]; exact ordinary_region_off_roots d hd hq
  obtain ⟨hm,hm1⟩ := modulus_ratio_bounds d (extendPoint q y) hy ho
  have hv (j : Fin 3) : |regularizer d (extendPoint q y) j|≤1 := by
    rw [regularizer_phase]
    change |modulusRatio d (extendPoint q y)*boundaryT1 d (boundaryPoint (extendPoint q y)) j|≤1
    rw [abs_mul,abs_of_pos hm,hproj]
    exact (mul_le_mul hm1 (hphase q hq y axis j).1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hj (j : Fin 3) : |coordDeriv (fun p=>regularizer d p j) (extendPoint q y) axis|≤C := by
    rw [regularizer_jets d _ hy ho]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have hleft := mul_le_mul ((hratio q hq y hy hyY).2 axis)
      (by simpa [hproj] using (hphase q hq y axis j).1) (abs_nonneg _) (mul_nonneg hR hy.le)
    have hright := mul_le_mul (show |modulusRatio d (extendPoint q y)|≤1 by rwa [abs_of_pos hm])
      (hphase q hq y axis j).2.2.1 (abs_nonneg _) (by norm_num)
    have hheight := mul_le_mul_of_nonneg_left hyY hR
    rw [hproj]
    dsimp [C]
    nlinarith
  refine ⟨hv k,?_,hj k,?_⟩
  · fin_cases k <;> simp [secondRegularizer,abs_neg] <;> exact hv _
  · fin_cases k
    · change |deriv (fun _ : ℝ=>(0:ℝ)) ((extendPoint q y) axis)|≤C
      simpa using hC
    · change |coordDeriv (fun p=>-regularizer d p 2) (extendPoint q y) axis|≤C
      change |deriv (fun t : ℝ => -(regularizer d
        (Function.update (extendPoint q y) axis t) 2)) ((extendPoint q y) axis)|≤C
      rw [deriv.neg,abs_neg]
      exact hj 2
    · exact hj 1

end KWRegularizerFieldBounds
