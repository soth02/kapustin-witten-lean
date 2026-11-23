import MinimumTarget
import OrdinaryTraceBridge

/-! The ordinary leading Higgs limit from the scalar value trace and one
explicit normal derivative trace. No elliptic boundary estimate is imported
or asserted here. The connection part is supplied separately by the trace
bridge. -/
noncomputable section
namespace KWTargetOrdinaryLeading
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open Filter Set
open scoped Topology

/-- The remaining normal derivative estimate is stated on every ordinary
compact set, with the same height filter as O1. -/
def NormalDerivativeTrace (d : Data) : Prop :=
  ∀ K : Set BoundaryPoint, IsCompact K → K ⊆ ordinaryBoundary d →
    TendstoUniformlyOn
      (fun y q => y * KWStaticKWReconstruction.gradient (U d) 2 (extendPoint q y))
      (fun _ => 1) (𝓝[>] 0) K

def normalizedExponential (d : Data) (y : ℝ) (q : BoundaryPoint) : ℝ :=
  y * boundaryModulus d q * Real.exp (-U d (extendPoint q y))

private theorem polynomial_height (d : Data) (q : BoundaryPoint) (y : ℝ) :
    Pr d (extendPoint q y) = Pr d (extendPoint q 0) ∧
      Pi d (extendPoint q y) = Pi d (extendPoint q 0) := by
  constructor <;> rfl

/-- The scalar value remainder controls the nonlinear exponential factor
exactly; no derivative of a convergent family is taken. -/
theorem normalized_exponential_identity (d : Data) (q : BoundaryPoint)
    (y : ℝ) (hy : 0 < y) (hq : q ∈ ordinaryBoundary d) :
    normalizedExponential d y q =
      Real.exp (-(U d (extendPoint q y)-Real.log (y*boundaryModulus d q))) := by
  have hb : 0 < boundaryModulus d q := hq
  rw [neg_sub, Real.exp_sub, Real.exp_log (mul_pos hy hb)]
  simp [normalizedExponential, Real.exp_neg, div_eq_mul_inv]

theorem normalized_exponential_limit (d : Data) (hS3 : S3 d)
    (K : Set BoundaryPoint) (hK : IsCompact K) (ho : K ⊆ ordinaryBoundary d) :
    TendstoUniformlyOn (normalizedExponential d) (fun _ => 1) (𝓝[>] 0) K := by
  have hr : Tendsto
      (fun z : ℝ × BoundaryPoint => U d (extendPoint z.2 z.1)-
        Real.log (z.1*boundaryModulus d z.2))
      (𝓝[>] 0 ×ˢ 𝓟 K) (𝓝 0) := tendsto_prod_principal_iff.mpr (hS3 K hK ho)
  have he := Real.continuous_exp.continuousAt.tendsto.comp hr.neg
  have he' : TendstoUniformlyOn
      (fun y q => Real.exp (-(U d (extendPoint q y)-Real.log (y*boundaryModulus d q))))
      (fun _ => 1) (𝓝[>] 0) K := by
    apply tendsto_prod_principal_iff.mp
    simpa [Function.comp_def] using he
  apply he'.congr
  filter_upwards [self_mem_nhdsWithin] with y hy q hq
  exact (normalized_exponential_identity d q y hy (ho hq)).symm

private theorem normalized_component_bound (d : Data) (q : BoundaryPoint)
    (hq : q ∈ ordinaryBoundary d) :
    |Pr d (extendPoint q 0)/boundaryModulus d q| ≤ 1 ∧
      |Pi d (extendPoint q 0)/boundaryModulus d q| ≤ 1 := by
  have hb : 0 < boundaryModulus d q := hq
  have hs : (boundaryModulus d q)^2 =
      (Pr d (extendPoint q 0))^2+(Pi d (extendPoint q 0))^2 := by
    unfold boundaryModulus
    apply Real.sq_sqrt
    positivity
  constructor <;> rw [abs_div, abs_of_pos hb, div_le_one hb]
  · exact (abs_le.mpr ⟨by nlinarith [sq_nonneg (Pi d (extendPoint q 0))],
      by nlinarith [sq_nonneg (Pi d (extendPoint q 0))]⟩)
  · exact (abs_le.mpr ⟨by nlinarith [sq_nonneg (Pr d (extendPoint q 0))],
      by nlinarith [sq_nonneg (Pr d (extendPoint q 0))]⟩)

private theorem exponential_component (d : Data) (q : BoundaryPoint) (y v : ℝ)
    (hq : q ∈ ordinaryBoundary d) :
    y * Real.exp (-U d (extendPoint q y)) * v - v / boundaryModulus d q =
      (normalizedExponential d y q-1)*(v/boundaryModulus d q) := by
  have hb : boundaryModulus d q ≠ 0 := ne_of_gt hq
  unfold normalizedExponential
  field_simp
  ring

/-- The actual reconstructed Higgs coefficients have the prescribed
ordinary leading field, from scalar S3 and the explicitly supplied normal
derivative estimate. No scalar PDE or regularity theorem is used. -/
theorem higgs_leading_limit (d : Data) (hS3 : S3 d) (hn : NormalDerivativeTrace d)
    (K : Set BoundaryPoint) (hK : IsCompact K) (ho : K ⊆ ordinaryBoundary d) :
    TendstoUniformlyOn
      (fun y q => y • ordinaryRead d 0 (staticBackground d).2 q y)
      (ordinaryTauFrame d) (𝓝[>] 0) K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have he := Metric.tendstoUniformlyOn_iff.mp
    (normalized_exponential_limit d hS3 K hK ho) ε hε
  have hn' := Metric.tendstoUniformlyOn_iff.mp (hn K hK ho) ε hε
  filter_upwards [he,hn'] with y hy hyn q hq
  have heq : |normalizedExponential d y q-1| < ε := by
    simpa [Real.dist_eq, abs_sub_comm] using hy q hq
  have hnq : |y*KWStaticKWReconstruction.gradient (U d) 2 (extendPoint q y)-1| < ε := by
    simpa [Real.dist_eq, abs_sub_comm] using hyn q hq
  obtain ⟨hp,hpi⟩ := normalized_component_bound d q (ho hq)
  have hcp := exponential_component d q y (Pr d (extendPoint q 0)) (ho hq)
  have hci := exponential_component d q y (Pi d (extendPoint q 0)) (ho hq)
  have hpr : |y*Real.exp (-U d (extendPoint q y))*Pr d (extendPoint q 0)-
      Pr d (extendPoint q 0)/boundaryModulus d q| < ε := by
    rw [hcp,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hp).trans_lt heq
  have him : |y*Real.exp (-U d (extendPoint q y))*Pi d (extendPoint q 0)-
      Pi d (extendPoint q 0)/boundaryModulus d q| < ε := by
    rw [hci,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hpi).trans_lt heq
  rw [dist_pi_lt_iff hε]
  intro i
  rw [dist_pi_lt_iff hε]
  intro k
  rw [ordinaryRead_zero]
  obtain ⟨hph,hpih⟩ := polynomial_height d q y
  fin_cases i <;> fin_cases k <;>
    simp [ordinaryTauFrame,T,boundaryT1,boundaryT2,M1,M2,staticBackground,
      KWStaticKWReconstruction.higgs,KWStaticKWDerivatives.reconstructedPhi,
      KWStaticKWAlgebra.staticPhi,Real.dist_eq,Pi.smul_apply,
      hph,hpih,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm,abs_sub_comm] at * <;>
    assumption

/-- O1 genuinely contains the scaled normal derivative trace: projecting
the actual longitudinal Higgs component recovers it. -/
theorem O1_implies_normal_trace (d : Data) (h : O1 d 0 (staticBackground d)) :
    NormalDerivativeTrace d := by
  intro K hK ho
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h K hK ho).1 ε hε] with y hy q hq
  have hc := (dist_pi_lt_iff hε).mp ((dist_pi_lt_iff hε).mp (hy q hq) 0) 0
  simpa [ordinaryRead_zero,ordinaryTauFrame,T,staticBackground,
    KWStaticKWReconstruction.higgs,KWStaticKWDerivatives.reconstructedPhi,
    KWStaticKWAlgebra.staticPhi,Pi.smul_apply] using hc

/-- Under the scalar value trace S3, the two ordinary field conditions are
equivalent to two explicit scalar derivative traces. Neither derivative
trace is inferred by differentiating S3. -/
theorem ordinary_boundary_iff (d : Data) (hS3 : S3 d) :
    (O1 d 0 (staticBackground d) ∧ O2 d 0 (staticBackground d)) ↔
      (NormalDerivativeTrace d ∧ KWTargetOrdinaryTrace.ScalarTangentialTrace d) := by
  constructor
  · rintro ⟨ho1,ho2⟩
    exact ⟨O1_implies_normal_trace d ho1, (KWTargetOrdinaryTrace.trace_iff_O2 d).mpr ho2⟩
  · rintro ⟨hn,ht⟩
    have ho2 := (KWTargetOrdinaryTrace.trace_iff_O2 d).mp ht
    refine ⟨?_,ho2⟩
    intro K hK ho
    exact ⟨higgs_leading_limit d hS3 hn K hK ho,
      KWTargetOrdinaryTrace.O2_implies_weighted_connection d ho2 K hK ho⟩

end KWTargetOrdinaryLeading
