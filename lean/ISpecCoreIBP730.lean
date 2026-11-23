import ISpecInjective726
import ScalarTangentialIBP
import Mathlib.Geometry.Manifold.PartitionOfUnity

set_option autoImplicit false
noncomputable section
namespace KWISpecJetClosable730
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWKerRealDomain722 KWKerRealISpec721
open Set MeasureTheory Filter
open scoped Topology InnerProductSpace RealInnerProductSpace

/-- The round-sphere formula, with div(P e_i) = -2 p_i. -/
noncomputable def IBPLaw : Prop :=
  ∀ (xi eta : Core) (i : Fin 3),
    (∫ p : Sphere, ⟪nablaS xi p i, eta.val p⟫_ℝ ∂area) =
      -(∫ p : Sphere, ⟪xi.val p, nablaS eta p i⟫_ℝ ∂area) +
        ∫ p : Sphere, 2 * p.val i * ⟪xi.val p, eta.val p⟫_ℝ ∂area

noncomputable def CoreTestsSeparate : Prop :=
  ∀ g : AngularL2, (∀ eta : Core, ⟪g, coreL2 eta⟫_ℝ = 0) → g = 0

end KWISpecJetClosable730

namespace KWISpecCoreIBP730
open KWKerRealSourceBindCore717 KWKerRealRadialBind718
open KWKerRealISpecInjective726 KWISpecJetClosable730
open Set MeasureTheory Filter
open scoped ContDiff Topology InnerProductSpace RealInnerProductSpace

/-- The scalar analytic leaf. The fixed measure is upper round area. -/
noncomputable def ScalarSphereIBP : Prop :=
  ∀ (F : Space → ℝ), ContDiff ℝ ∞ F →
    tsupport (fun p : Sphere => F p.val) ⊆ upper → ∀ i : Fin 3,
      (∫ p : Sphere, fderiv ℝ F p.val (tangentProjection p (sigma i)) ∂area) =
        ∫ p : Sphere, 2 * p.val i * F p.val ∂area

theorem pairing_support (xi eta : Core) :
    tsupport (fun p : Sphere => ⟪xi.val p, eta.val p⟫_ℝ) ⊆ upper := by
  apply Subset.trans (closure_mono ?_) xi.property.2.2
  intro p hp
  change ⟪xi.val p, eta.val p⟫_ℝ ≠ 0 at hp
  change xi.val p ≠ 0
  intro hx
  exact hp (by rw [hx, inner_zero_left])

theorem ibpLaw_of_scalarSphereIBP (hscalar : ScalarSphereIBP) : IBPLaw := by
  intro xi eta i
  let F : Space → ℝ := fun q => ⟪ambientExtension xi q, ambientExtension eta q⟫_ℝ
  have hF : ContDiff ℝ ∞ F :=
    (ambientExtension_smooth xi).inner ℝ (ambientExtension_smooth eta)
  have ht : tsupport (fun p : Sphere => F p.val) ⊆ upper := by
    simpa only [F, ambientExtension_restrict] using pairing_support xi eta
  have h := hscalar F hF ht i
  have hd : (∫ p : Sphere, fderiv ℝ F p.val (tangentProjection p (sigma i)) ∂area) =
      (∫ p : Sphere, ⟪nablaS xi p i, eta.val p⟫_ℝ ∂area) +
        ∫ p : Sphere, ⟪xi.val p, nablaS eta p i⟫_ℝ ∂area := by
    simp only [F, covariant_pairing_derivative]
    apply integral_add
    · exact ((nablaS_continuous xi i).inner (core_continuous eta)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((core_continuous xi).inner (nablaS_continuous eta i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [hd] at h
  simp only [F, ambientExtension_restrict] at h
  linarith

end KWISpecCoreIBP730

namespace KWISpecScalarAdapter730
open KWKerRealSourceBindCore717 KWISpecCoreIBP730
open KWA3StaticSlices KWA3SliceCore KWPhysPolar KWPhysDeriv
open Set MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace

noncomputable def scalarSlice (f : SpatialPoint → ℝ) : SliceCorrection :=
  (fun z _ _ => f z, fun _ _ _ => 0)

theorem scalarSlice_core {f : SpatialPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hs : tsupport f ⊆ spatialH) :
    SliceCore (scalarSlice f) := by
  have hsupport : Function.support (sliceValue (scalarSlice f)) ⊆ Function.support f := by
    intro z hz
    change f z ≠ 0
    intro hfz
    apply hz
    ext <;> simp [sliceValue, scalarSlice, hfz]
  refine ⟨?_, hc.mono hsupport, (closure_mono hsupport).trans hs⟩
  exact (contDiff_pi.mpr (fun _ => contDiff_pi.mpr (fun _ => hf))).prodMk contDiff_const

theorem scalarSlice_slot (f : SpatialPoint → ℝ) :
    KWScalarIBP.slotFun (scalarSlice f) (0, 0, 0) = f := by
  funext z
  rfl

noncomputable def physical (f : Space → ℝ) : SpatialPoint → ℝ :=
  f ∘ (EuclideanSpace.equiv (Fin 3) ℝ).symm

theorem physical_smooth {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (physical f) := hf.comp (ContinuousLinearEquiv.contDiff _)

theorem physical_compact {f : Space → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (physical f) :=
  hf.comp_homeomorph (EuclideanSpace.equiv (Fin 3) ℝ).symm.toHomeomorph

theorem physical_support {f : Space → ℝ}
    (hf : tsupport f ⊆ {q : Space | 0 < q 2}) : tsupport (physical f) ⊆ spatialH := by
  have ht : tsupport (physical f) ⊆
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ⁻¹' tsupport f := by
    apply closure_minimal ?_ ((isClosed_tsupport f).preimage (ContinuousLinearEquiv.continuous _))
    intro q hq
    exact subset_tsupport f hq
  exact fun q hq => hf (ht hq)

theorem physical_value (f : Space → ℝ) (p : Sphere) :
    physical f (polarR 1 p) = f p.val := by
  rw [show polarR 1 p = coords p.val by funext j; exact one_mul _]
  rfl

theorem projection_eq (p : Sphere) (i : Fin 3) :
    projTangent p (EuclideanSpace.single i 1) = tangentProjection p (sigma i) := by
  simp [projTangent, tangentProjection, sigma, EuclideanSpace.inner_single_right]

theorem physical_derivative {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (p : Sphere) (i : Fin 3) : angularDeriv (physical f) p 1 i =
      fderiv ℝ f p.val (tangentProjection p (sigma i)) := by
  let e := EuclideanSpace.equiv (Fin 3) ℝ
  unfold angularDeriv
  rw [show polarR 1 p = coords p.val by funext j; exact one_mul _]
  have he : coords = fun q : Space => e q := by funext q j; rfl
  rw [he]
  change fderiv ℝ (f ∘ e.symm) (e p.val)
    (e (1 • projTangent p (EuclideanSpace.single i 1))) = _
  rw [fderiv_comp _ (hf.differentiable (by simp) _) e.symm.differentiableAt]
  simp only [ContinuousLinearEquiv.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, e.symm_apply_apply, one_smul, projection_eq]

theorem scalar_ambient_ibp {f g : Space → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hfs : tsupport f ⊆ {q : Space | 0 < q 2})
    (hgs : tsupport g ⊆ {q : Space | 0 < q 2}) (i : Fin 3) :
    (∫ p : Sphere, fderiv ℝ f p.val (tangentProjection p (sigma i)) * g p.val ∂area) =
      -(∫ p : Sphere, f p.val * fderiv ℝ g p.val (tangentProjection p (sigma i)) ∂area) +
        2 * ∫ p : Sphere, p.val i * f p.val * g p.val ∂area := by
  have h := KWScalarIBP032.scalar_tangential_ibp
    (scalarSlice_core (physical_smooth hf) (physical_compact hfc) (physical_support hfs))
    (scalarSlice_core (physical_smooth hg) (physical_compact hgc) (physical_support hgs))
    (0, 0, 0) (0, 0, 0) i (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
  simpa only [scalarSlice_slot, physical_value, physical_derivative hf,
    physical_derivative hg, show KWAngularCarrier.σplus = area from rfl] using h

end KWISpecScalarAdapter730

namespace KWISpecCoreIBP730
open KWKerRealSourceBindCore717
open Set MeasureTheory Filter Metric
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace Manifold

theorem exists_scalar_cutoff (F : Space → ℝ)
    (hs : tsupport (fun p : Sphere => F p.val) ⊆ upper) :
    ∃ κ : Space → ℝ, ContDiff ℝ ∞ κ ∧ HasCompactSupport κ ∧
      tsupport κ ⊆ {q : Space | 0 < q 2} ∧
      ∀ p : Sphere, κ p.val * F p.val * κ p.val = F p.val := by
  let K : Set Space := Subtype.val '' tsupport (fun p : Sphere => F p.val)
  have hK : IsCompact K := (isClosed_tsupport _).isCompact.image continuous_subtype_val
  have hU : IsOpen {q : Space | 0 < q 2} :=
    isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous
  have hKU : K ⊆ {q : Space | 0 < q 2} := by
    rintro q ⟨p, hp, rfl⟩
    exact hs hp
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  have hKi : K ⊆ interior (cthickening δ K) :=
    (self_subset_thickening hδ K).trans (thickening_subset_interior_cthickening δ K)
  obtain ⟨κ, hκ1, hκ0, _⟩ :=
    exists_smooth_one_nhds_of_subset_interior 𝓘(ℝ, Space) hK.isClosed hKi
  have hκs : tsupport κ ⊆ cthickening δ K := by
    apply closure_minimal ?_ isClosed_cthickening
    intro q hq
    by_contra hn
    exact hq (hκ0 q hn)
  refine ⟨κ, κ.contMDiff.contDiff,
    (hK.cthickening (r := δ)).of_isClosed_subset (isClosed_tsupport κ) hκs,
    hκs.trans hδU, ?_⟩
  intro p
  by_cases hp : F p.val = 0
  · simp only [hp, mul_zero, zero_mul]
  · have hpK : p.val ∈ K := ⟨p, subset_tsupport _ hp, rfl⟩
    have hκp : κ p.val = 1 :=
      (eventually_nhdsSet_iff_forall.mp hκ1 p.val hpK).self_of_nhds
    simp only [hκp, one_mul, mul_one]

theorem scalar_tangent_derivative_independent {F G : Space → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (heq : ∀ p : Sphere, F p.val = G p.val) (p : Sphere) (v : Space) :
    fderiv ℝ F p.val (tangentProjection p v) =
      fderiv ℝ G p.val (tangentProjection p v) := by
  have h := tangent_derivative_independent (hF.smul contDiff_const)
    (hG.smul contDiff_const) (fun p => congrArg (fun a : ℝ => a • fibreWitness) (heq p)) p v
  rw [fderiv_smul_const (hF.differentiable (by simp) _) fibreWitness,
    fderiv_smul_const (hG.differentiable (by simp) _) fibreWitness] at h
  have hc := congrArg (fun w : V => w (0, 2)) h
  simpa [fibreWitness] using hc

end KWISpecCoreIBP730

namespace KWISpecCoreIBP730
open KWKerRealSourceBindCore717 KWISpecScalarAdapter730
open Set MeasureTheory Filter
open scoped Topology ContDiff InnerProductSpace RealInnerProductSpace

theorem scalarSphereIBP : ScalarSphereIBP := by
  intro F hF hs i
  obtain ⟨κ, hκ, hcκ, hsκ, heq⟩ := exists_scalar_cutoff F hs
  let A : Space → ℝ := fun q => κ q * F q
  have hA : ContDiff ℝ ∞ A := hκ.mul hF
  have hAs : tsupport A ⊆ {q : Space | 0 < q 2} :=
    tsupport_mul_subset_left.trans hsκ
  have hAc : HasCompactSupport A := hcκ.mul_right
  have h := scalar_ambient_ibp hA hκ hAc hcκ hAs hsκ i
  have hDC (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) :
      Continuous (fun p : Sphere => fderiv ℝ f p.val (tangentProjection p (sigma i))) :=
    (hf.continuous_fderiv_apply (by simp)).comp
      (continuous_subtype_val.prodMk (tangentProjection_continuous (sigma i)))
  have hd (p : Sphere) :
      fderiv ℝ F p.val (tangentProjection p (sigma i)) =
        fderiv ℝ A p.val (tangentProjection p (sigma i)) * κ p.val +
          A p.val * fderiv ℝ κ p.val (tangentProjection p (sigma i)) := by
    rw [← scalar_tangent_derivative_independent (hA.mul hκ) hF heq p (sigma i)]
    rw [fderiv_mul (hA.differentiable (by simp) _) (hκ.differentiable (by simp) _)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    ring
  have hI : (∫ p : Sphere, fderiv ℝ F p.val (tangentProjection p (sigma i)) ∂area) =
      (∫ p : Sphere, fderiv ℝ A p.val (tangentProjection p (sigma i)) * κ p.val ∂area) +
        ∫ p : Sphere, A p.val * fderiv ℝ κ p.val (tangentProjection p (sigma i)) ∂area := by
    simp only [hd]
    apply integral_add
    · exact ((hDC A hA).mul (hκ.continuous.comp continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact ((hA.continuous.comp continuous_subtype_val).mul (hDC κ hκ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hR : (∫ p : Sphere, p.val i * A p.val * κ p.val ∂area) =
      ∫ p : Sphere, p.val i * F p.val ∂area := by
    apply integral_congr_ae
    filter_upwards with p
    have hp := heq p
    change κ p.val * F p.val * κ p.val = F p.val at hp
    dsimp only [A]
    linear_combination p.val i * hp
  rw [hR] at h
  rw [show (∫ p : Sphere, 2 * p.val i * F p.val ∂area) =
      2 * ∫ p : Sphere, p.val i * F p.val ∂area by
    simp only [mul_assoc, integral_const_mul]]
  linarith

theorem ibpLaw : KWISpecJetClosable730.IBPLaw :=
  ibpLaw_of_scalarSphereIBP scalarSphereIBP

end KWISpecCoreIBP730
