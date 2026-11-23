import CommRep360
import Density644R277
import Support608R277
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace ComplexInnerProductSpace Topology
namespace Input2InteriorOutputLocality058
open KWSzaHtail258 KWSeamm280 KWHx608 KWHx612

/-- The genuine adjoint output inherits the given compact interior essential support.
The proof uses only test locality and the adjoint identity, not adjoint symmetry. -/
theorem adjoint_output_zero_off_compact (d : KWTargetApproximation.Data)
    (hs : KWMinimumTarget.ScalarSmooth d)
    (u : (LinearPMap.adjoint (KWHx644.T_d d hs)).domain)
    (K : Set KWSeamm280.X3) (hK : IsCompact K)
    (hKpos : K ⊆ {x : KWSeamm280.X3 | 0 < x 2})
    (hu : ∀ᵐ x ∂KWSeamm280.muX, x ∉ K →
      ((u : KWSzaHtail258.Carrier KWSeamm280.muX) :
        KWSeamm280.X3 → KWSzaHtail258.CValue) x = 0) :
    ∀ᵐ x ∂KWSeamm280.muX, x ∉ K →
      ((LinearPMap.adjoint (KWHx644.T_d d hs) u :
        KWSzaHtail258.Carrier KWSeamm280.muX) :
          KWSeamm280.X3 → KWSzaHtail258.CValue) x = 0 := by
  classical
  let f : Carrier muX := LinearPMap.adjoint (KWHx644.T_d d hs) u
  let S : Set X3 := {x : X3 | 0 < x 2} ∩ Kᶜ
  have hopen : IsOpen {x : X3 | 0 < x 2} :=
    isOpen_lt continuous_const (continuous_apply 2)
  have hS : IsOpen S := hopen.inter hK.isClosed.isOpen_compl
  letI : IsLocallyFiniteMeasure muX := by
    unfold muX
    exact Measure.isLocallyFiniteMeasure_of_le Measure.restrict_le_self
  have hloc : LocallyIntegrable (f : X3 → CValue) muX :=
    (Lp.memLp f).locallyIntegrable (by norm_num)
  have hae := hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hloc.locallyIntegrableOn _) (fun g hg hgc hgs => ?_)
  · filter_upwards [hae, ae_restrict_mem hopen.measurableSet] with x hx hpos
    intro hxK
    exact hx ⟨hpos, hxK⟩
  · apply integral_eq_zero_of_forall_integral_inner_eq_zero (𝕜 := ℂ)
      (fun x : X3 => g x • f x)
      (hloc.integrable_smul_left_of_hasCompactSupport hg.continuous hgc)
    intro c
    have hsupport : tsupport (fun x : X3 => g x • c) ⊆ S :=
      (tsupport_smul_subset_left g (fun _ : X3 => c)).trans hgs
    have ht : Test603 (fun x : X3 => g x • c) := by
      refine ⟨hg.smul contDiff_const, hgc.smul_right, ?_⟩
      exact hsupport.trans Set.inter_subset_left
    let v : testSpace := ⟨fun x : X3 => g x • c, ht⟩
    -- Both scalar pairings are integrable before their integrals are compared.
    have hleft : Integrable (fun x : X3 =>
        ⟪action603 d v.val x, (u : Carrier muX) x⟫_ℂ) muX := by
      apply (L2.integrable_inner (𝕜 := ℂ)
        (KWHx644.T_d d hs (KWHx644.testEquiv v)) (u : Carrier muX)).congr
      filter_upwards [KWHx644.T_d_rep d hs v] with x hv
      rw [hv]
    have hright : Integrable (fun x : X3 => ⟪v.val x, f x⟫_ℂ) muX :=
      (KWCommRep360.compact_pair_integrable v.val ht.1.continuous ht.2.1 f).1
    have hzero : (∫ x, ⟪action603 d v.val x, (u : Carrier muX) x⟫_ℂ ∂muX) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hu] with x hx
      by_cases hxK : x ∈ K
      · have hxv : x ∉ tsupport v.val := by
          intro hxv
          exact (hsupport hxv).2 hxK
        rw [action_zero_off_support d v.val x hxv]
        simp
      · rw [hx hxK]
        simp
    have hadj := (LinearPMap.adjoint_isFormalAdjoint
      (KWHx644.T_d_dense d hs)).symm (KWHx644.testEquiv v) u
    have hp : (∫ x, ⟪v.val x, f x⟫_ℂ ∂muX) = 0 := by
      rw [← KWCommRep360.test_inner_rep v f]
      change ⟪(KWHx644.testEquiv v : Carrier muX),
        LinearPMap.adjoint (KWHx644.T_d d hs) u⟫_ℂ = 0
      rw [← hadj, KWCommRep360.action_inner_rep d hs v (u : Carrier muX)]
      exact hzero
    convert hp using 1
    apply integral_congr_ae
    filter_upwards [] with x
    change ⟪c, g x • f x⟫_ℂ = ⟪g x • c, f x⟫_ℂ
    rw [inner_smul_right_eq_smul, inner_smul_left_eq_smul]

end Input2InteriorOutputLocality058
