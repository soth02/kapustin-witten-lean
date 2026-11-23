import NewtonHolderEstimateAlgebra
import NewtonHolderFar
import AnnularTranslationSmooth
import ScalarHessianRepresentationLimits

/-! A genuine exponent-one-third estimate for the actual centered Newton
source integral. The signed far mean avoids a logarithmic loss. -/
set_option autoImplicit false
noncomputable section
namespace KWNewtonHolderEstimate
open KWA3ScalarRescaleDefs KWNewtonHolderPair KWNewtonNearCutoff
open KWNewtonHolderFar KWTruncatedNewton MeasureTheory Set Metric Filter
open scoped ContDiff Topology

theorem actual_singular_source_integrable (chi g : Spatial→ℝ)
    (hc : Continuous chi) (hcc : HasCompactSupport chi)
    (hs : tsupport chi⊆ball (0:Spatial) (3/16))
    (hg : Continuous g) (F : ℝ) (hF : 0≤F)
    (hgh : ∀z w,|g z-g w|≤F*(dist z w)^(1/3:ℝ))
    (x : Spatial) (i j : Fin 3) : Integrable (sourcePair 0 chi g x i j) := by
  obtain ⟨D,hDb⟩ := hc.bounded_above_of_compact_support hcc
  have hD : 0≤D := (norm_nonneg (chi 0)).trans (hDb 0)
  have h := (KWScalarHessianRepresentation.translated_increment_tendsto chi g hc
    (3/16) D F (by norm_num) hD hF hs hDb hg hgh x i j).1 0
  change Integrable (fun z=>chi (z-x)*KWA3ScalarRescaleDefs.hessian
    (KWNewtonKernel.newton 0) (z-x) i j*(g z-g x))
  simpa only [add_sub_cancel] using h.comp_sub_right x

theorem actual_regularized_source_holder (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (hs : tsupport chi⊆ball (0:Spatial) (3/16))
    (ho : ∀u∈ball (0:Spatial) (1/16),chi u=1) :
    ∃ C : ℝ,0≤C ∧ ∀epsilon : ℝ,epsilon≠0→∀g : Spatial→ℝ,Continuous g→
      ∀F : ℝ,0≤F→(∀z w,|g z-g w|≤F*(dist z w)^(1/3:ℝ))→
      ∀x y : Spatial,0<dist x y→dist x y≤1/256→∀i j : Fin 3,
        |(∫z,sourcePair epsilon chi g x i j z)-(∫z,sourcePair epsilon chi g y i j z)|≤
          C*F*(dist x y)^(1/3:ℝ) := by
  obtain ⟨D,hDb⟩ := hc.continuous.bounded_above_of_compact_support hcc
  have hD : 0≤D := (norm_nonneg (chi 0)).trans (hDb 0)
  have hcb : ∀u,|chi u|≤D := hDb
  obtain ⟨L,hLip⟩ := KWAnnularTranslation.smooth_compact_lipschitz chi hc hcc
  have hLip' : ∀a b,|chi a-chi b|≤(L:ℝ)*‖a-b‖ := by
    intro a b
    simpa only [Real.dist_eq,dist_eq_norm] using hLip.dist_le_mul a b
  obtain ⟨CS,hCS,hSigned⟩ := uniform_signed_truncated_bound chi chi hc hcc hc hcc
    (1/16) (3/16) (1/16) (by norm_num) (by norm_num) ho ho hs
  let C : ℝ := nearConstant D+farConstant D L+CS
  refine ⟨C,add_nonneg (add_nonneg (near_constant_nonneg D)
    (far_constant_nonneg D L hD L.property)) hCS,?_⟩
  intro epsilon he g hg F hF hgh x y hxy hsmall i j
  have hone : dist x y≤1 := hsmall.trans (by norm_num)
  have hl : 0<64*dist x y := by positivity
  have hscale : (64*dist x y)*(3/16)≤(1/16:ℝ) := by nlinarith
  obtain ⟨hTrunc,hTruncBound⟩ := hSigned epsilon (64*dist x y) he hl hscale i j
  have hNear := actual_near_pair_difference epsilon he chi g hc.continuous hg hs D F hD hF hcb hgh x y hxy i j
  obtain ⟨hFar,hFarBound⟩ := far_source_integral epsilon he chi g hc.continuous hg
    D L F hD L.property hF hcb hLip' hs ho hgh x y hxy hone i j
  have hfeq : farSourcePair epsilon chi g x y i j=farSource epsilon chi g x y i j := by
    funext z
    unfold farSourcePair farSource
    ring
  have hFar' : Integrable (farSourcePair epsilon chi g x y i j) := hfeq.symm ▸ hFar
  have hFarBound' : |∫z,farSourcePair epsilon chi g x y i j z|≤
      farConstant D L*F*(dist x y)^(1/3:ℝ) := hfeq.symm ▸ hFarBound
  rw [source_pair_integral_split epsilon he chi g hc.continuous hcc hg D hcb x y i j hFar' hTrunc]
  have hgBound : |g y-g x|≤F*(dist x y)^(1/3:ℝ) := by simpa only [dist_comm] using hgh y x
  have hLast : |(g y-g x)*(∫u,truncatedKernel epsilon chi chi (64*dist x y) i j u)|≤
      (F*(dist x y)^(1/3:ℝ))*CS := by
    rw [abs_mul]
    exact mul_le_mul hgBound hTruncBound (abs_nonneg _) (by positivity)
  exact ((abs_add _ _).trans (add_le_add_right (abs_add _ _) _)).trans
    ((add_le_add (add_le_add hNear hFarBound') hLast).trans_eq (by dsimp [C];ring))

theorem actual_singular_source_holder (chi : Spatial→ℝ)
    (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi) (hcc : HasCompactSupport chi)
    (hs : tsupport chi⊆ball (0:Spatial) (3/16))
    (ho : ∀u∈ball (0:Spatial) (1/16),chi u=1) :
    ∃ C : ℝ,0≤C ∧ ∀g : Spatial→ℝ,Continuous g→
      ∀F : ℝ,0≤F→(∀z w,|g z-g w|≤F*(dist z w)^(1/3:ℝ))→
      ∀x y : Spatial,0<dist x y→dist x y≤1/256→∀i j : Fin 3,
        |(∫z,sourcePair 0 chi g x i j z)-(∫z,sourcePair 0 chi g y i j z)|≤
          C*F*(dist x y)^(1/3:ℝ) := by
  obtain ⟨C,hC,hReg⟩ := actual_regularized_source_holder chi hc hcc hs ho
  obtain ⟨D,hDb⟩ := hc.continuous.bounded_above_of_compact_support hcc
  have hD : 0≤D := (norm_nonneg (chi 0)).trans (hDb 0)
  refine ⟨C,hC,?_⟩
  intro g hg F hF hgh x y hxy hsmall i j
  have hT (p : Spatial) : Tendsto (fun epsilon : ℝ=>∫z,sourcePair epsilon chi g p i j z)
      (𝓝[>] 0) (𝓝 (∫z,sourcePair 0 chi g p i j z)) := by
    simp_rw [source_pair_recenter]
    exact (KWScalarHessianRepresentation.translated_increment_tendsto chi g hc.continuous
      (3/16) D F (by norm_num) hD hF hs hDb hg hgh p i j).2.mono_left nhdsWithin_le_nhds
  have hDiff := ((hT x).sub (hT y)).abs
  apply le_of_tendsto hDiff
  filter_upwards [self_mem_nhdsWithin] with epsilon he
  exact hReg epsilon (ne_of_gt he) g hg F hF hgh x y hxy hsmall i j

end KWNewtonHolderEstimate
