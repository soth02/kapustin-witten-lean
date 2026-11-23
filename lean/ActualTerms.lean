import CConeFubini

/-! Review addition: instantiate domination for the three actual cone energies. -/

noncomputable section

namespace KWCReview008Completion

open MeasureTheory Measure Set Metric Finset
open KWA3StaticSlices KWA3SliceCore KWA3SliceMeasure KWA3SliceEnergy
open KWPhysPolar KWPhysDeriv KWPhysConeEnergy KWConeFubini KWCSliceJets
open KWRegularityImports
open scoped ContDiff ENNReal

variable {v : SliceCorrection}

def radialEnergy (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) : ℝ :=
  ∑ s : Slot, r ^ 2 * (radialDeriv (fun q => sliceCoefficient v q s) u r) ^ 2

def tangentialEnergy (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) : ℝ :=
  ∑ s : Slot, ∑ j : Fin 3, (angularDeriv (fun q => sliceCoefficient v q s) u r j) ^ 2

def hardyEnergy (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) : ℝ :=
  ∑ s : Slot, (sliceCoefficient v (polarR r u) s / (u : E3) 2) ^ 2

theorem coneDensity_split (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    coneDensity v r u = radialEnergy v r u + tangentialEnergy v r u + hardyEnergy v r u := by
  simp only [coneDensity, radialEnergy, tangentialEnergy, hardyEnergy, Finset.sum_add_distrib]

theorem radialEnergy_nonneg (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    0 ≤ radialEnergy v r u := by
  unfold radialEnergy
  positivity

theorem tangentialEnergy_nonneg (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    0 ≤ tangentialEnergy v r u := by
  unfold tangentialEnergy
  positivity

theorem hardyEnergy_nonneg (v : SliceCorrection) (r : ℝ) (u : sphere (0 : E3) 1) :
    0 ≤ hardyEnergy v r u := by
  unfold hardyEnergy
  positivity

theorem sphere_coord_measurable (i : Fin 3) :
    Measurable (fun p : ℝ × sphere (0 : E3) 1 => (p.2 : E3) i) :=
  (measurable_pi_apply i).comp (measurable_subtype_coe.comp measurable_snd)

theorem transported_coordDeriv_measurable (hv : SliceCore v) (s : Slot) (i : Fin 3) :
    Measurable (fun p : ℝ × sphere (0 : E3) 1 =>
      spatialCoordDeriv (fun q => sliceCoefficient v q s) (polarR p.1 p.2) i) :=
  (coordDeriv_continuous (sliceCoefficient_core v hv s).1 i).measurable.comp
    polarR_prod_measurable

theorem actual_radialDeriv_measurable (hv : SliceCore v) (s : Slot) :
    Measurable (fun p : ℝ × sphere (0 : E3) 1 =>
      radialDeriv (fun q => sliceCoefficient v q s) p.2 p.1) := by
  have heq : (fun p : ℝ × sphere (0 : E3) 1 =>
      radialDeriv (fun q => sliceCoefficient v q s) p.2 p.1) =
      (fun p => ∑ i : Fin 3, (p.2 : E3) i *
        spatialCoordDeriv (fun q => sliceCoefficient v q s) (polarR p.1 p.2) i) := by
    funext p
    exact radialDeriv_eq (sliceCoefficient_core v hv s).1 p.2 p.1
  rw [heq]
  exact Finset.measurable_sum _ (fun i _ =>
    (sphere_coord_measurable i).mul (transported_coordDeriv_measurable hv s i))

theorem actual_angularDeriv_measurable (hv : SliceCore v) (s : Slot) (j : Fin 3) :
    Measurable (fun p : ℝ × sphere (0 : E3) 1 =>
      angularDeriv (fun q => sliceCoefficient v q s) p.2 p.1 j) := by
  have heq : (fun p : ℝ × sphere (0 : E3) 1 =>
      angularDeriv (fun q => sliceCoefficient v q s) p.2 p.1 j) =
      (fun p => p.1 *
        (spatialCoordDeriv (fun q => sliceCoefficient v q s) (polarR p.1 p.2) j -
          (p.2 : E3) j * radialDeriv (fun q => sliceCoefficient v q s) p.2 p.1)) := by
    funext p
    rw [angularDeriv_eq (sliceCoefficient_core v hv s).1,
      radialDeriv_eq (sliceCoefficient_core v hv s).1]
  rw [heq]
  exact measurable_fst.mul ((transported_coordDeriv_measurable hv s j).sub
    ((sphere_coord_measurable j).mul (actual_radialDeriv_measurable hv s)))

theorem radialEnergy_measurable (hv : SliceCore v) :
    Measurable (fun p : ℝ × sphere (0 : E3) 1 => radialEnergy v p.1 p.2) := by
  exact Finset.measurable_sum _ (fun s _ =>
    (measurable_fst.pow_const 2).mul ((actual_radialDeriv_measurable hv s).pow_const 2))

theorem tangentialEnergy_measurable (hv : SliceCore v) :
    Measurable (fun p : ℝ × sphere (0 : E3) 1 => tangentialEnergy v p.1 p.2) := by
  exact Finset.measurable_sum _ (fun s _ => Finset.measurable_sum _ (fun j _ =>
    (actual_angularDeriv_measurable hv s j).pow_const 2))

theorem hardyEnergy_measurable (hv : SliceCore v) :
    Measurable (fun p : ℝ × sphere (0 : E3) 1 => hardyEnergy v p.1 p.2) := by
  exact Finset.measurable_sum _ (fun s _ =>
    (((sliceCoefficient_core v hv s).1.continuous.measurable.comp
      polarR_prod_measurable).div (sphere_coord_measurable 2)).pow_const 2)

theorem radialEnergy_integrable (hv : SliceCore v) :
    Integrable (fun p : ℝ × sphere (0 : E3) 1 => radialEnergy v p.1 p.2) coneProd := by
  apply term_integrable hv (radialEnergy v) (radialEnergy_measurable hv) (radialEnergy_nonneg v)
  intro r u
  rw [coneDensity_split]
  have ht := tangentialEnergy_nonneg v r u
  have hh := hardyEnergy_nonneg v r u
  linarith

theorem tangentialEnergy_integrable (hv : SliceCore v) :
    Integrable (fun p : ℝ × sphere (0 : E3) 1 => tangentialEnergy v p.1 p.2) coneProd := by
  apply term_integrable hv (tangentialEnergy v) (tangentialEnergy_measurable hv)
    (tangentialEnergy_nonneg v)
  intro r u
  rw [coneDensity_split]
  have hr := radialEnergy_nonneg v r u
  have hh := hardyEnergy_nonneg v r u
  linarith

theorem hardyEnergy_integrable (hv : SliceCore v) :
    Integrable (fun p : ℝ × sphere (0 : E3) 1 => hardyEnergy v p.1 p.2) coneProd := by
  apply term_integrable hv (hardyEnergy v) (hardyEnergy_measurable hv) (hardyEnergy_nonneg v)
  intro r u
  rw [coneDensity_split]
  have hr := radialEnergy_nonneg v r u
  have ht := tangentialEnergy_nonneg v r u
  linarith

/-- The actual physical real energy splits into three finite real product integrals. -/
theorem physical_energy_split (hv : SliceCore v) :
    ∫ z, spatialDensity v z ∂spatialMeasure =
      (∫ p, radialEnergy v p.1 p.2 ∂coneProd) +
      (∫ p, tangentialEnergy v p.1 p.2 ∂coneProd) +
      (∫ p, hardyEnergy v p.1 p.2 ∂coneProd) := by
  rw [← integral_cone_prod_eq hv]
  simp_rw [coneDensity_split]
  calc
    _ = (∫ p, radialEnergy v p.1 p.2 + tangentialEnergy v p.1 p.2 ∂coneProd) +
        (∫ p, hardyEnergy v p.1 p.2 ∂coneProd) :=
      integral_add ((radialEnergy_integrable hv).add (tangentialEnergy_integrable hv))
        (hardyEnergy_integrable hv)
    _ = _ := by
      congr 1
      exact integral_add (radialEnergy_integrable hv) (tangentialEnergy_integrable hv)

end KWCReview008Completion

#print axioms KWCReview008Completion.radialEnergy_integrable
#print axioms KWCReview008Completion.tangentialEnergy_integrable
#print axioms KWCReview008Completion.hardyEnergy_integrable
#print axioms KWCReview008Completion.physical_energy_split
