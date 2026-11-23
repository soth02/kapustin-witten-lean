import A2EnergyBilinear

/-! The diagonal of a bounded bilinear map is locally Lipschitz. No symmetry
hypothesis or inverse is needed for this two-term difference identity. -/
noncomputable section
namespace KWA2QuadraticContinuity
variable {E F:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem diagonal_difference (B:E→L[ℝ]E→L[ℝ]F) (X Y:E) :
    B X X-B Y Y = B (X-Y) X+B Y (X-Y) := by
  simp only [map_sub,ContinuousLinearMap.sub_apply]
  abel

theorem diagonal_difference_bound (B:E→L[ℝ]E→L[ℝ]F) (C:ℝ)
    (hC:‖B‖≤C) (X Y:E) :
    ‖B X X-B Y Y‖≤C*(‖X‖+‖Y‖)*‖X-Y‖ := by
  rw [diagonal_difference]
  calc
    _≤‖B (X-Y) X‖+‖B Y (X-Y)‖:=norm_add_le _ _
    _≤C*‖X-Y‖*‖X‖+C*‖Y‖*‖X-Y‖:=add_le_add
      (KWA2L4Bilinear.pointwise_bound B C hC _ _)
      (KWA2L4Bilinear.pointwise_bound B C hC _ _)
    _=_:=by ring

theorem diagonal_continuous (B:E→L[ℝ]E→L[ℝ]F) : Continuous (fun X=>B X X) :=
  (B.continuous.comp continuous_id).clm_apply continuous_id

theorem diagonal_tendsto (B:E→L[ℝ]E→L[ℝ]F) (X:ℕ→E) (x:E)
    (h:Filter.Tendsto X Filter.atTop (nhds x)) :
    Filter.Tendsto (fun n=>B (X n) (X n)) Filter.atTop (nhds (B x x)) :=
  ((diagonal_continuous B).tendsto x).comp h

end KWA2QuadraticContinuity
