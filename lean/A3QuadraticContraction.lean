import Mathlib.Topology.MetricSpace.Contracting
import A2CompletedQuadratic

/-! Quantitative contraction for an actual bounded bilinear nonlinearity.
No inverse, forcing, or KW hypotheses are manufactured by this generic lemma. -/
noncomputable section
namespace KWA3QuadraticContraction
open Set Metric
open scoped NNReal
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def phi (R:F→L[ℝ]E) (B:E→L[ℝ]E→L[ℝ]F) (f:F) (X:E) : E := R (-f-B X X)

omit [CompleteSpace E] in
private theorem bilinear_bound (B:E→L[ℝ]E→L[ℝ]F) (K:ℝ) (hB:‖B‖≤K) (X Y:E) :
    ‖B X Y‖≤K*‖X‖*‖Y‖ :=
  (B.le_opNorm₂ X Y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (norm_nonneg _)) (norm_nonneg _))

omit [CompleteSpace E] in
private theorem phi_bound (R:F→L[ℝ]E) (B:E→L[ℝ]E→L[ℝ]F) (f:F)
    (A K:ℝ) (hA:0≤A) (hR:‖R‖≤A) (hB:‖B‖≤K) (X:E) :
    ‖phi R B f X‖≤A*‖f‖+A*K*‖X‖*‖X‖ := by
  calc
    _≤A*‖-f-B X X‖ := (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
    _≤A*(‖f‖+K*‖X‖*‖X‖) := mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (by simpa only [norm_neg] using add_le_add_left (bilinear_bound B K hB X X) ‖f‖)) hA
    _=_ := by ring

omit [CompleteSpace E] in
private theorem phi_lipschitz (R:F→L[ℝ]E) (B:E→L[ℝ]E→L[ℝ]F) (f:F)
    (A K r:ℝ) (hA:0≤A) (hK:0≤K) (hR:‖R‖≤A) (hB:‖B‖≤K)
    (hs:A*K*r≤1/4) (X Y:E) (hX:‖X‖≤r) (hY:‖Y‖≤r) :
    ‖phi R B f X-phi R B f Y‖≤(1/2:ℝ)*‖X-Y‖ := by
  have he : phi R B f X-phi R B f Y=R (-(B X (X-Y)+B (X-Y) Y)) := by
    simp only [phi,map_sub,map_neg,map_add,ContinuousLinearMap.sub_apply]
    abel
  rw [he]
  calc
    _≤A*‖-(B X (X-Y)+B (X-Y) Y)‖ :=
      (R.le_opNorm _).trans (mul_le_mul_of_nonneg_right hR (norm_nonneg _))
    _≤A*(K*‖X‖*‖X-Y‖+K*‖X-Y‖*‖Y‖) := by
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
        (add_le_add (bilinear_bound B K hB X (X-Y)) (bilinear_bound B K hB (X-Y) Y))) hA
    _≤A*(K*r*‖X-Y‖+K*‖X-Y‖*r) := by gcongr
    _≤(1/2:ℝ)*‖X-Y‖ := by nlinarith [norm_nonneg (X-Y)]

/-- A unique fixed point in the prescribed closed ball, with a sharper
forcing-dependent norm bound. Completeness is needed only for E. -/
theorem fixed_point_exists (R:F→L[ℝ]E) (B:E→L[ℝ]E→L[ℝ]F) (f:F)
    (A K r:ℝ) (hA:0≤A) (hK:0≤K) (hr:0<r) (hR:‖R‖≤A) (hB:‖B‖≤K)
    (hs:A*K*r≤1/4) (hf:A*‖f‖≤r/2) :
    ∃X:E, phi R B f X=X ∧ ‖X‖≤r ∧ ‖X‖≤2*A*‖f‖ ∧
      ∀Y:E,phi R B f Y=Y → ‖Y‖≤r → Y=X := by
  let S := closedBall (0:E) r
  have hm : MapsTo (phi R B f) S S := by
    intro X hX
    have hx:‖X‖≤r:=by simpa [S,mem_closedBall,dist_zero_right] using hX
    have hq:A*K*‖X‖*‖X‖≤r/4 := by
      calc
        _≤A*K*r*‖X‖ := by gcongr
        _≤(1/4:ℝ)*‖X‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
        _≤r/4 := by linarith
    have hb:=phi_bound R B f A K hA hR hB X
    simp only [S,mem_closedBall,dist_zero_right]
    linarith
  have hc : ContractingWith (1/2:ℝ≥0) (hm.restrict (phi R B f) S S) := by
    refine ⟨by exact_mod_cast (show (1/2:ℝ)<1 by norm_num), LipschitzWith.of_dist_le_mul ?_⟩
    intro X Y
    change dist (phi R B f X.val) (phi R B f Y.val)≤_ * dist X.val Y.val
    simp only [dist_eq_norm,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    exact phi_lipschitz R B f A K r hA hK hR hB hs X Y
      (by simpa only [S,mem_closedBall,dist_zero_right] using X.property)
      (by simpa only [S,mem_closedBall,dist_zero_right] using Y.property)
  obtain ⟨X,hX,hfix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete hm hc
    (show (0:E)∈S by simpa [S,mem_closedBall] using hr.le) (edist_ne_top _ _)
  have hx:‖X‖≤r:=by simpa [S,mem_closedBall,dist_zero_right] using hX
  have hxfix:phi R B f X=X:=hfix
  refine ⟨X,hxfix,hx,?_,?_⟩
  · have hb:=phi_bound R B f A K hA hR hB X
    rw [hxfix] at hb
    have hq:A*K*‖X‖*‖X‖≤(1/4:ℝ)*‖X‖ := by
      calc
        _≤A*K*r*‖X‖ := by gcongr
        _≤_ := mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    nlinarith [mul_nonneg hA (norm_nonneg f)]
  · intro Y hY hy
    have hh:=phi_lipschitz R B f A K r hA hK hR hB hs Y X hy hx
    rw [hY,hxfix] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (Y-X)]))

end KWA3QuadraticContraction
