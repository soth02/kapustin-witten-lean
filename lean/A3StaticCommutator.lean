import A3PrincipalCross
import A3NormIntegrals

/-! The literal scalar product rule for all eight static rows. The cutoff
derivatives are actual derivatives, never supplied jet identities. -/
noncomputable section
namespace KWA3StaticCommutator
open KWTargetPerturbation KWTargetApproximation KWTargetEnergy
open KWStaticKWAlgebra KWOperatorConjugation KWPrincipalSymbol KWAlignedAugmentedSource
open KWStaticKWDerivatives (coordDeriv)
open KWStaticKWReconstruction (derivatives)
open KWA1Operator KWA3OutputL2 KWA3TransverseSymmetry
open KWRegularityImports KWA3NormIntegrals
open MeasureTheory Set
open scoped ContDiff InnerProductSpace

def scalarMultiply (c : Point → ℝ) (u : Correction) : Correction :=
  (fun p => c p • u.1 p,fun p => c p • u.2 p)

def cutoffGradient (c : Point → ℝ) (p : Point) : Fin 4 → ℝ :=
  fun i => coordDeriv c p i

def commutator (g : Fin 4 → ℝ) (a b : Fields) : Value :=
  orderedRows 0 0 0 0 (fun i j k => g i*a j k) (fun i j k => g i*b j k)

set_option maxHeartbeats 0 in
theorem commutator_symbol (g : Fin 4 → ℝ) (a b : Fields) :
    commutator g a b=∑ i : Fin 4, g i • matrixAction (symbol i) (fieldValue a b) := by
  have bz (v : Vec) : bracket 0 v=0 := by ext k; fin_cases k <;> simp [bracket]
  have b0 (v : Vec) : bracket v 0=0 := by ext k; fin_cases k <;> simp [bracket]
  have hs (i : Fin 4) : matrixAction (symbol i) (fieldValue a b)=
      orderedRows 0 0 0 0 (connectionJets i (fieldValue a b)) (higgsJets i (fieldValue a b)) := by
    ext r k
    exact symbol_matches_rows i (fieldValue a b) r k
  simp_rw [hs]
  ext r k
  fin_cases r <;>
    simp [commutator,orderedRows,connectionJets,higgsJets,fieldValue,linearQ,linearC,
      linearB,linearG,gaugeS,cov,hodge,bz,b0,Fin.sum_univ_succ,
      Matrix.vecHead,Matrix.vecTail] <;> ring

private theorem coordinate_line (p : Point) (i : Fin 4) :
    HasDerivAt (fun t : ℝ => Function.update p i t) (coordinateVector i) (p i) := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases hj : j=i
  · subst j; simpa [coordinateVector] using hasDerivAt_id (p i)
  · simpa [coordinateVector,Function.update_of_ne hj,Pi.single_eq_of_ne hj] using
      hasDerivAt_const (p i) (p j)

theorem coordDeriv_product (c f : Point → ℝ) (p : Point) (i : Fin 4)
    (hc : DifferentiableAt ℝ c p) (hf : DifferentiableAt ℝ f p) :
    coordDeriv (fun q => c q*f q) p i=
      c p*coordDeriv f p i+coordDeriv c p i*f p := by
  have h1 := hc.hasFDerivAt.comp_hasDerivAt_of_eq (p i) (coordinate_line p i) (by simp)
  have h2 := hf.hasFDerivAt.comp_hasDerivAt_of_eq (p i) (coordinate_line p i) (by simp)
  change deriv (fun t => c (Function.update p i t)*f (Function.update p i t)) (p i)=_
  have hc' : coordDeriv c p i=fderiv ℝ c p (coordinateVector i) := h1.deriv
  have hf' : coordDeriv f p i=fderiv ℝ f p (coordinateVector i) := h2.deriv
  rw [hc',hf']
  simpa [Function.comp_def,add_comm,mul_comm] using (h1.mul h2).deriv

theorem derivatives_scalarMultiply (c : Point → ℝ) (u : Correction) (p : Point)
    (hc : DifferentiableAt ℝ c p) (hu : DifferentiableAt ℝ (correctionValue u) p) :
    derivatives (scalarMultiply c u).1 p=
      (fun i j k => c p*derivatives u.1 p i j k+cutoffGradient c p i*u.1 p j k) ∧
    derivatives (scalarMultiply c u).2 p=
      (fun i j k => c p*derivatives u.2 p i j k+cutoffGradient c p i*u.2 p j k) := by
  constructor
  · ext i j k
    exact coordDeriv_product c (fun q => u.1 q j k) p i hc
      ((differentiableAt_pi.mp ((differentiableAt_pi.mp hu.fst) j)) k)
  · ext i j k
    exact coordDeriv_product c (fun q => u.2 q j k) p i hc
      ((differentiableAt_pi.mp ((differentiableAt_pi.mp hu.snd) j)) k)

set_option maxHeartbeats 0 in
theorem rows_scalar_product (A P a b : Fields) (da db : Jets) (c : ℝ) (g : Fin 4 → ℝ) :
    orderedRows A P (c • a) (c • b)
      (fun i j k => c*da i j k+g i*a j k) (fun i j k => c*db i j k+g i*b j k)=
    c • orderedRows A P a b da db+commutator g a b := by
  have bz (v : Vec) : bracket 0 v=0 := by ext k; fin_cases k <;> simp [bracket]
  have b0 (v : Vec) : bracket v 0=0 := by ext k; fin_cases k <;> simp [bracket]
  have bl (v w : Vec) : bracket (c • v) w=c • bracket v w := by
    ext k; fin_cases k <;> simp [bracket] <;> ring
  have br (v w : Vec) : bracket v (c • w)=c • bracket v w := by
    ext k; fin_cases k <;> simp [bracket] <;> ring
  ext r k
  fin_cases r <;>
    simp [orderedRows,commutator,linearQ,linearC,linearB,linearG,gaugeS,
      cov,hodge,bz,b0,bl,br,Matrix.vecHead,Matrix.vecTail] <;> ring

theorem static_product_rule (d : Data) (c : Point → ℝ) (u : Correction) (p : Point)
    (hc : DifferentiableAt ℝ c p) (hu : DifferentiableAt ℝ (correctionValue u) p) :
    staticLinear d (scalarMultiply c u) p=
      c p • staticLinear d u p+commutator (cutoffGradient c p) (u.1 p) (u.2 p) := by
  obtain ⟨ha,hb⟩ := derivatives_scalarMultiply c u p hc hu
  change orderedRows ((staticBackground d).1 p) ((staticBackground d).2 p)
    ((scalarMultiply c u).1 p) ((scalarMultiply c u).2 p)
    (derivatives (scalarMultiply c u).1 p) (derivatives (scalarMultiply c u).2 p)=_
  rw [ha,hb]
  exact rows_scalar_product _ _ _ _ _ _ _ _

theorem static_product_rule_on_halfSpace (d : Data) (c : Point → ℝ) (u : Correction)
    (hc : ContDiffOn ℝ (∞ : WithTop ℕ∞) c halfSpace)
    (hu : ContDiffOn ℝ (∞ : WithTop ℕ∞) (correctionValue u) halfSpace)
    (p : Point) (hp : p ∈ halfSpace) :
    staticLinear d (scalarMultiply c u) p=
      c p • staticLinear d u p+commutator (cutoffGradient c p) (u.1 p) (u.2 p) := by
  have ho : IsOpen halfSpace := isOpen_lt continuous_const (continuous_apply 3)
  exact static_product_rule d c u p
    (((hc p hp).differentiableWithinAt (by simp)).differentiableAt (ho.mem_nhds hp))
    (((hu p hp).differentiableWithinAt (by simp)).differentiableAt (ho.mem_nhds hp))


set_option maxHeartbeats 0 in
theorem commutator_column_square (g : Fin 4 → ℝ) (a b : Fields) (k : Fin 3) :
    (∑ r : Fin 8, (commutator g a b r k)^2)=
      (∑ i : Fin 4, (g i)^2)*(∑ r : Fin 8, (fieldValue a b r k)^2) := by
  have bz (v : Vec) : bracket 0 v=0 := by ext k; fin_cases k <;> simp [bracket]
  have b0 (v : Vec) : bracket v 0=0 := by ext k; fin_cases k <;> simp [bracket]
  simp [commutator,orderedRows,fieldValue,linearQ,linearC,linearB,linearG,gaugeS,
    cov,hodge,bz,b0,Fin.sum_univ_succ,Matrix.vecHead,Matrix.vecTail]
  ring

theorem commutator_norm_sq (g : Fin 4 → ℝ) (a b : Fields) :
    ‖pack (commutator g a b)‖^2=(∑ i : Fin 4, (g i)^2)*‖pack (fieldValue a b)‖^2 := by
  rw [pack_norm_sq,pack_norm_sq]
  unfold KWAlignedAugmentedSource.density
  rw [Finset.sum_comm]
  simp_rw [commutator_column_square]
  rw [←Finset.mul_sum]
  congr 1
  exact Finset.sum_comm

theorem commutator_norm (g : Fin 4 → ℝ) (a b : Fields) :
    ‖pack (commutator g a b)‖=Real.sqrt (∑ i : Fin 4, (g i)^2)*‖pack (fieldValue a b)‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),commutator_norm_sq]

theorem coefficient_scalarMultiply (c : Point → ℝ) (u : Correction) (p : Point) (i : Slot) :
    coefficient (scalarMultiply c u) p i=c p*coefficient u p i := by
  simp only [coefficient,scalarMultiply,Pi.smul_apply,smul_eq_mul]
  split <;> rfl

theorem coefficient_differentiable (u : Correction) (p : Point)
    (hu : DifferentiableAt ℝ (correctionValue u) p) (i : Slot) :
    DifferentiableAt ℝ (fun q => coefficient u q i) p := by
  by_cases hi : i.1=0
  · simpa [coefficient,hi] using
      (differentiableAt_pi.mp ((differentiableAt_pi.mp hu.fst) i.2.1)) i.2.2
  · simpa [coefficient,hi] using
      (differentiableAt_pi.mp ((differentiableAt_pi.mp hu.snd) i.2.1)) i.2.2

def jetCommutator (g : Fin 4 → ℝ) (u : Correction) (p : Point) : JetValue :=
  (WithLp.equiv 2 _).symm (fun i : Fin 5×Slot =>
    if h:i.1.val=0 then 0 else g ⟨i.1.val-1,by omega⟩*coefficient u p i.2)

theorem jetCommutator_hardy (g : Fin 4 → ℝ) (u : Correction) (p : Point) (i : Slot) :
    jetCommutator g u p (0,i)=0 := rfl

theorem jetCommutator_derivative (g : Fin 4 → ℝ) (u : Correction) (p : Point)
    (i : Slot) (axis : Fin 4) : jetCommutator g u p (axis.succ,i)=g axis*coefficient u p i := by
  simp [jetCommutator]

theorem energyJet0_product_rule (c : Point → ℝ) (u : Correction) (p : Point)
    (hc : DifferentiableAt ℝ c p) (hu : DifferentiableAt ℝ (correctionValue u) p) :
    energyJet 0 (scalarMultiply c u) p=
      c p • energyJet 0 u p+jetCommutator (cutoffGradient c p) u p := by
  ext i
  rcases i with ⟨i,a⟩
  change energyJet 0 (scalarMultiply c u) p (i,a)=
    c p*energyJet 0 u p (i,a)+jetCommutator (cutoffGradient c p) u p (i,a)
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [energyJet_hardy,energyJet_hardy,weightedCorrection_zero,weightedCorrection_zero,
      coefficient_scalarMultiply,jetCommutator_hardy]
    ring
  · rw [energyJet_derivative,energyJet_derivative,weightedCorrection_zero,weightedCorrection_zero,
      jetCommutator_derivative]
    simp only [coefficient_scalarMultiply]
    exact coordDeriv_product c (fun q => coefficient u q a) p j hc (coefficient_differentiable u p hu a)

set_option maxHeartbeats 0 in
theorem jetCommutator_norm_sq (g : Fin 4 → ℝ) (u : Correction) (p : Point) :
    ‖jetCommutator g u p‖^2=(∑ i : Fin 4, (g i)^2)*‖pack (fieldValue (u.1 p) (u.2 p))‖^2 := by
  rw [EuclideanSpace.norm_eq,Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _)),pack_norm_sq]
  simp [jetCommutator,KWAlignedAugmentedSource.density,fieldValue,coefficient,
    Fintype.sum_prod_type,Fin.sum_univ_succ,Real.norm_eq_abs,sq_abs]
  ring

/-- The positive affine-gauge row sees a positive time cutoff derivative
on a constant a_t=T field. This fixes the relative commutator sign. -/
theorem commutator_gauge_fixture :
    commutator ![1,0,0,0] ![![1,0,0],0,0,0] 0 7 0=1 := by
  simp [commutator,orderedRows,gaugeS,cov,bracket,Matrix.vecHead,Matrix.vecTail]


end KWA3StaticCommutator

#print axioms KWA3StaticCommutator.static_product_rule
#print axioms KWA3StaticCommutator.static_product_rule_on_halfSpace
#print axioms KWA3StaticCommutator.commutator_symbol
#print axioms KWA3StaticCommutator.commutator_norm
#print axioms KWA3StaticCommutator.energyJet0_product_rule
#print axioms KWA3StaticCommutator.jetCommutator_norm_sq
#print axioms KWA3StaticCommutator.commutator_gauge_fixture
