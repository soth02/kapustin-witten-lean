import A1StaticLocal

/-! The actual static reconstructed field is uniformly bounded after
multiplication by height on every fixed compact boundary window. The cover
contains both complete root corners and the ordinary boundary, and closes
with an actual positive-height compactness argument. -/
noncomputable section
namespace KWA1StaticBounds
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetScalarImport KWTargetOrdinaryBound KWA1StaticLocal Set

private theorem planar_continuous (d:Data) (j:Fin 2) :
    Continuous (planarDistance d j) := by
  unfold planarDistance
  fun_prop

private theorem distance_le_planar_add (d:Data) (j:Fin 2) (q:BoundaryPoint)
    (y:ℝ) (hy:0≤y) : distance d j (extendPoint q y)≤planarDistance d j q+y := by
  have hd : 0≤planarDistance d j q := Real.sqrt_nonneg _
  have hr : 0≤distance d j (extendPoint q y) := Real.sqrt_nonneg _
  have hds : (planarDistance d j q)^2=(q 1-center d j)^2+(q 2)^2 :=
    Real.sq_sqrt (by positivity)
  have hrs : (distance d j (extendPoint q y))^2=(q 1-center d j)^2+(q 2)^2+y^2 :=
    Real.sq_sqrt (by positivity)
  nlinarith [mul_nonneg hd hy]

private theorem extend_continuous :
    Continuous (fun z:BoundaryPoint×ℝ => extendPoint z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [extendPoint] <;> fun_prop

/-- A genuine compact positive-height slab, evaluated in the physical static
background. This uses scalar smoothness, without a field-bound hypothesis. -/
theorem positive_height_compact (d:Data) (hs:ScalarSmooth d)
    (K:Set BoundaryPoint) (hK:IsCompact K) (eta H:ℝ) (heta:0<eta) :
    ∃C:ℝ, 0≤C ∧ ∀q∈K, ∀y∈Icc eta H,
      ‖y • correctionValue (staticBackground d) (extendPoint q y)‖≤C := by
  have hc : ContinuousOn (fun z:BoundaryPoint×ℝ =>
      z.2 • correctionValue (staticBackground d) (extendPoint z.1 z.2))
      (K ×ˢ Icc eta H) := by
    intro z hz
    have hy : 0<(extendPoint z.1 z.2) 3 := heta.trans_le hz.2.1
    have hf : ContinuousAt (fun z:BoundaryPoint×ℝ =>
        correctionValue (staticBackground d) (extendPoint z.1 z.2)) z :=
      by
        have hstatic := (KWTargetJointApproximation.static_smooth_at d hs
          (extendPoint z.1 z.2) hy).continuousAt
        simpa only [Function.comp_def] using
          hstatic.comp (x := z) extend_continuous.continuousAt
    have hh : ContinuousAt (fun z:BoundaryPoint×ℝ => z.2) z := continuous_snd.continuousAt
    exact (hh.smul hf).continuousWithinAt
  obtain ⟨C,hC⟩ := (hK.prod isCompact_Icc).exists_bound_of_continuousOn hc
  refine ⟨max 0 C,le_max_left _ _,?_⟩
  intro q hq y hy
  exact (hC (q,y) ⟨hq,hy⟩).trans (le_max_right _ _)

/-- Uniform height-scaled bound on the literal reconstructed static pair.
All constants are chosen before the boundary point and height. I0 remains
visible: this does not obtain boundary derivative bounds from S2 alone. -/
theorem compact_static_bound (d:Data) (hd:ValidData d) (hI0:I0 d)
    (K:Set BoundaryPoint) (hK:IsCompact K) (H:ℝ) :
    ∃C:ℝ, 0≤C ∧ ∀q∈K, ∀y:ℝ, 0<y → y≤H →
      ‖y • correctionValue (staticBackground d) (extendPoint q y)‖≤C := by
  obtain ⟨T0,hT0⟩ := hK.exists_bound_of_continuousOn
    ((continuous_apply 0 : Continuous (fun q:BoundaryPoint => q 0)).continuousOn)
  let T := max 0 T0
  have hT : 0≤T := le_max_left _ _
  have htime : ∀q∈K, q 0∈Icc (-T) T := by
    intro q hq
    have hh : |q 0|≤T := (hT0 q hq).trans (le_max_right _ _)
    exact abs_le.mp hh
  obtain ⟨C0,hC0,e0,he0,hroot0⟩ :=
    knot_scaled_static_bound d hd.1 hI0 0 (-T) T (by linarith)
  obtain ⟨C1,hC1,e1,he1,hroot1⟩ :=
    knot_scaled_static_bound d hd.1 hI0 1 (-T) T (by linarith)
  let b := min e0 e1/4
  have hb : 0<b := div_pos (lt_min he0 he1) (by norm_num)
  have hb0 : 4*b≤e0 := by dsimp [b]; linarith [min_le_left e0 e1]
  have hb1 : 4*b≤e1 := by dsimp [b]; linarith [min_le_right e0 e1]
  let Ko := K ∩ {q | b≤planarDistance d 0 q} ∩ {q | b≤planarDistance d 1 q}
  have hKo : IsCompact Ko :=
    (hK.inter_right (isClosed_le continuous_const (planar_continuous d 0))).inter_right
      (isClosed_le continuous_const (planar_continuous d 1))
  have hOrd : Ko⊆ordinaryBoundary d := by
    intro q hq
    change 0<boundaryModulus d q
    rw [modulus_product]
    exact mul_pos (hb.trans_le hq.1.2) (hb.trans_le hq.2)
  obtain ⟨eo,heo,ho⟩ := ordinary_scaled_static_bound d hI0 Ko hKo hOrd
  let eta := min b eo
  have heta : 0<eta := lt_min hb heo
  obtain ⟨Ci,hCi,hi⟩ := positive_height_compact d hI0.smooth K hK eta H heta
  let C := max (max C0 C1) (max 2 Ci)
  refine ⟨C,le_trans (le_trans hC0 (le_max_left _ _)) (le_max_left _ _),?_⟩
  intro q hq y hy hyH
  by_cases hlow : y<eta
  · have hyb : y<b := lt_of_lt_of_le hlow (min_le_left _ _)
    by_cases hq0 : b≤planarDistance d 0 q
    · by_cases hq1 : b≤planarDistance d 1 q
      · exact (ho q ⟨⟨hq,hq0⟩,hq1⟩ y hy
          (lt_of_lt_of_le hlow (min_le_right _ _))).trans
          ((le_max_left 2 Ci).trans (le_max_right _ _))
      · have hr : distance d 1 (extendPoint q y)<e1 :=
          (distance_le_planar_add d 1 q y hy.le).trans_lt (by
            have hqd : planarDistance d 1 q<b := lt_of_not_ge hq1
            linarith)
        exact (hroot1 (extendPoint q y) hy (htime q hq) hr).trans
          ((le_max_right C0 C1).trans (le_max_left _ _))
    · have hr : distance d 0 (extendPoint q y)<e0 :=
        (distance_le_planar_add d 0 q y hy.le).trans_lt (by
          have hqd : planarDistance d 0 q<b := lt_of_not_ge hq0
          linarith)
      exact (hroot0 (extendPoint q y) hy (htime q hq) hr).trans
        ((le_max_left C0 C1).trans (le_max_left _ _))
  · exact (hi q hq y ⟨le_of_not_gt hlow,hyH⟩).trans
      ((le_max_right 2 Ci).trans (le_max_right _ _))

/-- The height cap used by the aligned-operator estimate. -/
theorem capped_static_bound (d:Data) (hd:ValidData d) (hI0:I0 d)
    (K:Set BoundaryPoint) (hK:IsCompact K) :
    ∃C:ℝ, 0≤C ∧ ∀q∈K, ∀y:ℝ, 0<y → y≤4*d.Y →
      ‖y • correctionValue (staticBackground d) (extendPoint q y)‖≤C :=
  compact_static_bound d hd hI0 K hK (4*d.Y)

/-- The same estimate at an actual physical point, in the multiplication
form used by the zeroth-order aligned-operator coefficients. -/
theorem capped_static_bound_at (d:Data) (hd:ValidData d) (hI0:I0 d)
    (K:Set BoundaryPoint) (hK:IsCompact K) :
    ∃C:ℝ, 0≤C ∧ ∀p:Point, boundaryPoint p∈K → p∈halfSpace → p 3≤4*d.Y →
      p 3*‖correctionValue (staticBackground d) p‖≤C := by
  obtain ⟨C,hC,h⟩ := capped_static_bound d hd hI0 K hK
  refine ⟨C,hC,?_⟩
  intro p hp hy hcap
  have he : extendPoint (boundaryPoint p) (p 3)=p := by
    ext i
    fin_cases i <;> simp [extendPoint,boundaryPoint]
  have hh := h (boundaryPoint p) hp (p 3) hy hcap
  simpa only [he,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0<p 3 from hy)] using hh

end KWA1StaticBounds
