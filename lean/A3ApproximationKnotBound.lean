import A3ApproximationKnotFrame
import A3BoundaryDecayKnotGeometry

noncomputable section
namespace KWA3ApproximationKnotBound
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWStaticKWAlgebra
open KWTargetFermiCoreGeometry KWTargetFermiCoreFields KWA3ApproximationKnotFrame
open KWA3BoundaryDecayKnotGeometry KWMinimumTarget Set

theorem spinRemainder_bound (d : Data) (s : Amplitude) (j : Fin 2) (p : Point)
    (hp : p ∈ halfSpace) : ‖spinRemainder d s j p‖ ≤ |coreCoefficient d s j p| := by
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr
  intro k
  have h := KWTargetFermiRegularizerNorthBounds.regularizer_component_bound d p hp k
  change |(distanceProduct d p)⁻¹ * M1 d p k| ≤ 1 at h
  fin_cases i <;> simp only [spinRemainder,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
  · change ‖(-coreCoefficient d s j p) * ((distanceProduct d p)⁻¹ * M1 d p k)‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul,abs_neg]
    exact (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq (mul_one _)
  all_goals simp [abs_nonneg]

theorem knotPoint_core (d : Data) (_hd : ValidData d) (j : Fin 2) (r : ℝ)
    (hr : 0 < r) (hrr : r < d.r1) (q : ℝ × (Fin 3 → ℝ))
    (hq : q.2 ∈ hemisphere) : boundaryPoint (knotPoint d j r q) ∈ core d j := by
  have hs := hq.1
  change (center d j+r*q.2 0-center d j)^2+(r*q.2 1)^2 < d.r1^2
  have hsq : r^2 < d.r1^2 := by nlinarith [_hd.2.1]
  nlinarith [sq_nonneg (r*q.2 2),sq_nonneg (q.2 2)]

theorem knotRead_static_difference (d : Data) (hd : ValidData d) (s : Amplitude)
    (hg : ValidGeometry d s) (j : Fin 2) (p : Point)
    (hp : boundaryPoint p ∈ core d j) (hy : p 3 ≤ d.Y) :
    knotRead d s j (approximation d s) p - correctionValue (staticBackground d) p =
      (spinRemainder d s j p, (0 : Fields)) := by
  rw [knotRead_on_core d hd s hg j p hp hy]
  exact Prod.ext (core_difference d s j p) (sub_self _)

theorem small_knot_difference_bound (d : Data) (hd : ValidData d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ rho : ℝ, 0 < rho ∧ ∀ s : Amplitude,
      amplitudeSize s < rho → ValidGeometry d s → ∀ j : Fin 2,
      ∀ r : ℝ, 0 < r → r < min d.r1 d.Y → ∀ q : ℝ × (Fin 3 → ℝ),
      q.2 ∈ hemisphere →
      ‖(r*q.2 2) • (knotRead d s j (approximation d s) (knotPoint d j r q) -
        correctionValue (staticBackground d) (knotPoint d j r q))‖ ≤
        C*amplitudeSize s*r := by
  obtain ⟨C,hC,rho,hrho,hc⟩ := KWTargetFermiCurvatureBounds.curvature_bound d hd
  refine ⟨C,hC,rho,hrho,?_⟩
  intro s hs hg j r hr hrr q hq
  have hp := knotPoint_core d hd j r hr (hrr.trans_le (min_le_left _ _)) q hq
  have hw : q.2 2 ≤ 1 := (abs_le.mp (hemisphere_component_bound q.2 hq 2)).2
  have hy : 0 < r*q.2 2 := mul_pos hr hq.2
  have hyr : r*q.2 2 ≤ r := by nlinarith
  have hpY : (knotPoint d j r q) 3 ≤ d.Y := hyr.trans (hrr.trans_le (min_le_right _ _)).le
  rw [knotRead_static_difference d hd s hg j _ hp hpY,norm_smul,
    Real.norm_eq_abs,abs_of_pos hy,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
  have hb := spinRemainder_bound d s j (knotPoint d j r q) hy
  have hc' : |coreCoefficient d s j (knotPoint d j r q)| ≤ C*amplitudeSize s := hc s hs j _ hp
  have ha : 0 ≤ amplitudeSize s := by unfold amplitudeSize; positivity
  exact (mul_le_mul_of_nonneg_left (hb.trans hc') hy.le).trans
    (by nlinarith [mul_nonneg hC ha])

end KWA3ApproximationKnotBound
