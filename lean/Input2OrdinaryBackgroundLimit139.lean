import Input2OrdinaryExponentialLimit139
import Input2OrdinaryScaledGradient137
set_option autoImplicit false
open Filter Set KWTargetApproximation KWTargetBoundary
open scoped Topology
namespace Input2OrdinaryBackgroundLimit139

/-- The root polynomial's real part reads only the spatial coordinates `x, w`;
in particular it ignores the height `y` of `extendPoint q y`. -/
theorem Pr_height (d : KWTargetApproximation.Data) (q : BoundaryPoint) (y : ℝ) :
    KWTargetApproximation.Pr d (extendPoint q y) =
      KWTargetApproximation.Pr d (extendPoint q 0) := by
  rfl

/-- The root polynomial's imaginary part ignores the height. -/
theorem Pi_height (d : KWTargetApproximation.Data) (q : BoundaryPoint) (y : ℝ) :
    KWTargetApproximation.Pi d (extendPoint q y) =
      KWTargetApproximation.Pi d (extendPoint q 0) := by
  rfl

/-- First discriminator, connection half: the literal height-scaled connection is
`staticA` of the height-scaled gradient; only gradient components `0` and `1`
occur, in the `T`-slots of the `x` and `w` legs. -/
theorem scaled_connection_eq (d : KWTargetApproximation.Data) (q : BoundaryPoint) (y : ℝ) :
    y • (staticBackground d).1 (extendPoint q y) =
      KWStaticKWAlgebra.staticA
        (fun j => y * KWStaticKWReconstruction.gradient (U d) j (extendPoint q y)) := by
  funext i k
  fin_cases i <;> fin_cases k <;>
    simp [staticBackground, KWStaticKWReconstruction.connection,
      KWStaticKWDerivatives.reconstructedA, KWStaticKWAlgebra.staticA]

/-- First discriminator, P0 normal component: the `t`-leg of the height-scaled Higgs
field is `+ y ∂_y U` along `T`, with no other entry. -/
theorem scaled_P0_eq (d : KWTargetApproximation.Data) (q : BoundaryPoint) (y : ℝ) :
    (y • (staticBackground d).2 (extendPoint q y)) 0 =
      ![y * KWStaticKWReconstruction.gradient (U d) 2 (extendPoint q y), 0, 0] := by
  funext k
  fin_cases k <;>
    simp [staticBackground, KWStaticKWReconstruction.higgs,
      KWStaticKWDerivatives.reconstructedPhi, KWStaticKWAlgebra.staticPhi]

/-- The whole literal height-scaled Higgs field, with the height-invariant
boundary values of `Pr`, `Pi` and the transverse amplitude `y exp(-U)`. -/
theorem scaled_higgs_eq (d : KWTargetApproximation.Data) (q : BoundaryPoint) (y : ℝ) :
    y • (staticBackground d).2 (extendPoint q y) =
      KWStaticKWAlgebra.staticPhi 1
        (y * Real.exp (-(U d (extendPoint q y))) * KWTargetApproximation.Pr d (extendPoint q 0))
        (y * Real.exp (-(U d (extendPoint q y))) * KWTargetApproximation.Pi d (extendPoint q 0))
        (fun j => y * KWStaticKWReconstruction.gradient (U d) j (extendPoint q y)) := by
  rw [← Pr_height d q y, ← Pi_height d q y]
  funext i k
  fin_cases i <;> fin_cases k <;>
    simp [staticBackground, KWStaticKWReconstruction.higgs,
      KWStaticKWDerivatives.reconstructedPhi, KWStaticKWAlgebra.staticPhi, mul_assoc]

/-- `|Pr(q,0)| ≤ B(q)` from `B = √(Pr² + Pi²)`. -/
theorem abs_Pr_le (d : KWTargetApproximation.Data) (q : BoundaryPoint) :
    |KWTargetApproximation.Pr d (extendPoint q 0)| ≤ boundaryModulus d q :=
  Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

/-- `|Pi(q,0)| ≤ B(q)` from `B = √(Pr² + Pi²)`. -/
theorem abs_Pi_le (d : KWTargetApproximation.Data) (q : BoundaryPoint) :
    |KWTargetApproximation.Pi d (extendPoint q 0)| ≤ boundaryModulus d q :=
  Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

/-- Transverse amplitude limit: for any height-independent phase `P` with `|P| ≤ B`,
`y exp(-U) P → P / B` uniformly on `K`. The error is the phase `P / B` (of modulus
at most `1`) times the exponential error `1 - y B exp(-U)` of ORD-EXP. -/
theorem scaled_phase_limit
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ ordinaryBoundary d)
    (P : BoundaryPoint → ℝ) (hP : ∀ q, |P q| ≤ boundaryModulus d q) :
    TendstoUniformlyOn
      (fun (y : ℝ) (q : BoundaryPoint) => y * Real.exp (-(U d (extendPoint q y))) * P q)
      (fun q => P q / boundaryModulus d q) (𝓝[>] (0 : ℝ)) K := by
  have hE := Metric.tendstoUniformlyOn_iff.mp
    (Input2OrdinaryExponentialLimit139.ordinary_scaled_exponential d hs K hK hOrd)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hE ε hε] with y hy q hq
  have hB : 0 < boundaryModulus d q := hOrd hq
  have hB0 : boundaryModulus d q ≠ 0 := hB.ne'
  have hratio : |P q / boundaryModulus d q| ≤ 1 := by
    rw [abs_div, abs_of_pos hB]
    exact div_le_one_of_le₀ (hP q) hB.le
  have hid : P q / boundaryModulus d q - y * Real.exp (-(U d (extendPoint q y))) * P q =
      P q / boundaryModulus d q *
        (1 - y * boundaryModulus d q * Real.exp (-(U d (extendPoint q y)))) := by
    field_simp
    ring
  have h1 := hy q hq
  rw [Real.dist_eq] at h1 ⊢
  rw [hid, abs_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hratio) h1

theorem ordinary_scaled_background
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ ordinaryBoundary d) :
    TendstoUniformlyOn
      (fun (y : ℝ) (q : BoundaryPoint) =>
        (y • (staticBackground d).1 (extendPoint q y),
         y • (staticBackground d).2 (extendPoint q y)))
      (fun q : BoundaryPoint =>
        ((0 : KWStaticKWAlgebra.Fields),
         KWStaticKWAlgebra.staticPhi 1
           (KWTargetApproximation.Pr d (extendPoint q 0) / boundaryModulus d q)
           (KWTargetApproximation.Pi d (extendPoint q 0) / boundaryModulus d q)
           ![0, 0, 1]))
      (𝓝[>] (0 : ℝ)) K := by
  have hg := fun j : Fin 3 => Metric.tendstoUniformlyOn_iff.mp
    (Input2OrdinaryScaledGradient137.ordinary_scaled_gradient d hs K hK hOrd j)
  have hR := Metric.tendstoUniformlyOn_iff.mp
    (scaled_phase_limit d hs K hK hOrd
      (fun q => KWTargetApproximation.Pr d (extendPoint q 0)) (abs_Pr_le d))
  have hI := Metric.tendstoUniformlyOn_iff.mp
    (scaled_phase_limit d hs K hK hOrd
      (fun q => KWTargetApproximation.Pi d (extendPoint q 0)) (abs_Pi_le d))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hg 0 ε hε, hg 1 ε hε, hg 2 ε hε, hR ε hε, hI ε hε]
    with y e0 e1 e2 eR eI q hq
  have g0 := e0 q hq
  have g1 := e1 q hq
  have g2 := e2 q hq
  have gR := eR q hq
  have gI := eI q hq
  rw [if_neg (by decide)] at g0 g1
  rw [if_pos rfl] at g2
  simp only [scaled_connection_eq, scaled_higgs_eq]
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨(dist_pi_lt_iff hε).2 fun i => (dist_pi_lt_iff hε).2 fun k => ?_,
    (dist_pi_lt_iff hε).2 fun i => (dist_pi_lt_iff hε).2 fun k => ?_⟩ <;>
  fin_cases i <;> fin_cases k <;>
  first
  | simpa [KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi, Real.dist_eq,
      abs_sub_comm] using hε
  | simpa [KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi, Real.dist_eq,
      abs_sub_comm] using g0
  | simpa [KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi, Real.dist_eq,
      abs_sub_comm] using g1
  | simpa [KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi, Real.dist_eq,
      abs_sub_comm] using g2
  | simpa [KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi, Real.dist_eq,
      abs_sub_comm] using gR
  | simpa [KWStaticKWAlgebra.staticA, KWStaticKWAlgebra.staticPhi, Real.dist_eq,
      abs_sub_comm] using gI

/-- T6 control (variant named in attempt A1, before its first build): flipping the sign of the normal
Higgs limit (`![0, 0, -1]` for `![0, 0, 1]`) gives a false statement, for every
nonempty compact ordinary `K`, under the same kept hypotheses. -/
theorem wrong_normal_sign_false
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarData d)
    (K : Set BoundaryPoint) (hK : IsCompact K)
    (hOrd : K ⊆ ordinaryBoundary d) (hne : K.Nonempty) :
    ¬ TendstoUniformlyOn
      (fun (y : ℝ) (q : BoundaryPoint) =>
        (y • (staticBackground d).1 (extendPoint q y),
         y • (staticBackground d).2 (extendPoint q y)))
      (fun q : BoundaryPoint =>
        ((0 : KWStaticKWAlgebra.Fields),
         KWStaticKWAlgebra.staticPhi 1
           (KWTargetApproximation.Pr d (extendPoint q 0) / boundaryModulus d q)
           (KWTargetApproximation.Pi d (extendPoint q 0) / boundaryModulus d q)
           ![0, 0, -1]))
      (𝓝[>] (0 : ℝ)) K := by
  intro hbad
  obtain ⟨q, hq⟩ := hne
  have h1 := (ordinary_scaled_background d hs K hK hOrd).tendsto_at hq
  have h2 := hbad.tendsto_at hq
  have heq := tendsto_nhds_unique h1 h2
  have h00 := congrArg
    (fun z : KWStaticKWAlgebra.Fields × KWStaticKWAlgebra.Fields => z.2 0 0) heq
  norm_num [KWStaticKWAlgebra.staticPhi] at h00
  have h' : (1 : ℝ) = -1 := h00
  norm_num at h'

end Input2OrdinaryBackgroundLimit139
