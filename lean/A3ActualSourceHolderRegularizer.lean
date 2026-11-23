import A3ActualSourceHolderPolynomial
import A3ActualBackgroundHolderRatio
import RegularizerFieldBounds

noncomputable section
namespace KWA3ActualSourceHolderRegularizer
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget
open KWStaticKWAlgebra KWActualRemainderJets KWTargetFermiConnectionJets
open KWStaticKWDerivatives (coordDeriv)
open KWA3ActualSourceHolderPolynomial KWA3HolderSpace KWA3InitialHolderData
open KWA3ActualBackgroundHolderGeometry KWA3ActualBackgroundHolderRatio Set
open scoped ContDiff

def regularizers (d : Data) (p : Point) : Fin 2→Vec :=
  ![regularizer d p,secondRegularizer d p]

def regularizerJets (d : Data) (p : Point) : Fin 4→Fin 2→Vec :=
  fun axis j k=>coordDeriv (fun q=>regularizers d q j k) p axis

/-- These literal regularizers are smooth on the full ordinary cylinder,
including height zero; positivity is proved from being away from the roots. -/
theorem regularizer_smooth_ordinary (d : Data) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (regularizer d) (ordinaryCylinder d) := by
  have hsq (i : Fin 2) : ContDiff ℝ (∞ : WithTop ℕ∞) (planarSquare d i) :=
    (((contDiff_apply ℝ ℝ 1).sub contDiff_const).pow 2).add ((contDiff_apply ℝ ℝ 2).pow 2)
  have hdist (i : Fin 2) : ContDiffOn ℝ (∞ : WithTop ℕ∞) (distance d i) (ordinaryCylinder d) :=
    ((hsq i).add ((contDiff_apply ℝ ℝ 3).pow 2)).contDiffOn.sqrt (fun p hp=>
      ne_of_gt (add_pos_of_pos_of_nonneg (planar_positive d p hp i) (sq_nonneg _)))
  have hD : ContDiffOn ℝ (∞ : WithTop ℕ∞) (distanceProduct d) (ordinaryCylinder d) :=
    (hdist 0).mul (hdist 1)
  have hM : ContDiff ℝ (∞ : WithTop ℕ∞) (M1 d) := by
    apply contDiff_pi.mpr
    intro k
    fin_cases k
    · exact contDiff_const
    · simp [M1,Pr,roots,KWScalarCoordinateBridge.polyRe,KWComplexRootPotential.polynomial,
        KWComplexRootPotential.factor]
      exact (((contDiff_apply ℝ ℝ 1).sub contDiff_const).mul
        ((contDiff_apply ℝ ℝ 1).add contDiff_const)).sub
        ((contDiff_apply ℝ ℝ 2).mul (contDiff_apply ℝ ℝ 2))
    · simp [M1,Pi,roots,KWScalarCoordinateBridge.polyIm,KWComplexRootPotential.polynomial,
        KWComplexRootPotential.factor]
      exact (((contDiff_apply ℝ ℝ 1).sub contDiff_const).mul (contDiff_apply ℝ ℝ 2)).add
        ((contDiff_apply ℝ ℝ 2).mul ((contDiff_apply ℝ ℝ 1).add contDiff_const))
  exact (hD.inv (fun p hp=>ne_of_gt (product_positive d p hp))).smul hM.contDiffOn

theorem regularizers_smooth_ordinary (d : Data) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (regularizers d) (ordinaryCylinder d) := by
  have hh := regularizer_smooth_ordinary d
  apply contDiffOn_pi.mpr
  intro j
  fin_cases j
  · exact hh
  · apply contDiffOn_pi.mpr
    intro k
    fin_cases k
    · exact contDiffOn_const
    · exact (contDiffOn_pi.mp hh 2).neg
    · exact contDiffOn_pi.mp hh 1

private theorem coordinate_fderiv {f : Point→ℝ} {p : Point}
    (hf : DifferentiableAt ℝ f p) (axis : Fin 4) :
    coordDeriv f p axis=fderiv ℝ f p (Pi.single axis 1) := by
  have hf' : HasFDerivAt f (fderiv ℝ f p) (Function.update p axis (p axis)) := by
    simpa using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt (p axis) (hasDerivAt_update p axis (p axis))).deriv

/-- Canonical derivative Holder regularity of a smooth ordinary coefficient,
proved by its actual Frechet derivative and compactness including y=0. -/
theorem smooth_scalar_jet_holder (d : Data) (f : Point→ℝ)
    (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f (ordinaryCylinder d))
    (K : Set BoundaryPoint) (hK : IsCompact K) (ho : K⊆ordinaryBoundary d)
    (eta : ℝ) (he : eta≤1) (axis : Fin 4) :
    WeightedHolderOn (heightWindow K eta) 0 (1/3) (fun p=>coordDeriv f p axis) := by
  have hat (p : Point) (hp : p∈ordinaryCylinder d) :
      ContDiffAt ℝ (∞ : WithTop ℕ∞) f p :=
    (hf p hp).contDiffAt ((ordinaryCylinder_open d).mem_nhds hp)
  have hs : ContDiffOn ℝ 1 (fun p=>fderiv ℝ f p (Pi.single axis 1)) (ordinaryCylinder d) := by
    intro p hp
    have hdf : ContDiffAt ℝ 1 (fderiv ℝ f) p :=
      (hat p hp).fderiv_right (by norm_num; exact WithTop.coe_le_coe.mpr le_top)
    exact (hdf.clm_apply contDiffAt_const).contDiffWithinAt
  have h := compact_coefficient_holder (ordinaryCylinder d) (closedHeightWindow K)
    (heightWindow K eta) _ (ordinaryCylinder_open d) (closedHeightWindow_compact K hK)
    (fun p hp=>ho hp.1) hs (heightWindow_subset_closed K eta he)
    (heightWindow_height K eta he) (1/3) (by norm_num) (by norm_num)
  apply weightedHolder_congr _ h
  intro p hp
  exact (coordinate_fderiv ((hat p (ho hp.1)).differentiableAt (by norm_num)) axis).symm

/-- Both concrete regularizer values and all canonical first jets have
order-zero Holder membership on every compact ordinary height window. -/
theorem compact_regularizer_holder (d : Data) (K : Set BoundaryPoint)
    (hK : IsCompact K) (ho : K⊆ordinaryBoundary d) (eta : ℝ) (he : eta≤1) :
    WeightedHolderOn (heightWindow K eta) 0 (1/3) (regularizers d) ∧
    WeightedHolderOn (heightWindow K eta) 0 (1/3) (regularizerJets d) := by
  have hf := regularizers_smooth_ordinary d
  constructor
  · exact compact_coefficient_holder (ordinaryCylinder d) (closedHeightWindow K)
      (heightWindow K eta) _ (ordinaryCylinder_open d) (closedHeightWindow_compact K hK)
      (fun p hp=>ho hp.1) (hf.of_le (by norm_num)) (heightWindow_subset_closed K eta he)
      (heightWindow_height K eta he) (1/3) (by norm_num) (by norm_num)
  · apply weightedHolder_pi (heightWindow_height K eta he)
    intro axis
    apply weightedHolder_pi (heightWindow_height K eta he)
    intro j
    apply weightedHolder_pi (heightWindow_height K eta he)
    intro k
    exact smooth_scalar_jet_holder d _ (contDiffOn_pi.mp (contDiffOn_pi.mp hf j) k)
      K hK ho eta he axis

end KWA3ActualSourceHolderRegularizer
