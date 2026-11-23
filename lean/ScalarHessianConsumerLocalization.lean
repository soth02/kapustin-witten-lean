import ScalarHessianConsumerIBP
import A3OrdinaryPatchCutoff

/-! Two fixed scalar cutoffs preserve local smoothness and erase arbitrary
outside values. No derivative estimate for the scalar field is supplied. -/
noncomputable section
set_option autoImplicit false
namespace KWScalarHessianConsumer
open KWA3ScalarRescaleDefs
open KWA3ScalarForcingHolder (scalarBall)
open Set Metric Filter
open scoped ContDiff Manifold Topology

theorem scalar_compact_cutoff (K U : Set Spatial) (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K⊆U) :
    ∃ c : Spatial→ℝ, ContDiff ℝ (∞ : WithTop ℕ∞) c ∧ HasCompactSupport c ∧
      tsupport c⊆U ∧ (∀p∈K,c p=1) := by
  obtain ⟨r,hr,hrU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨t,ht,htK⟩ := hK.exists_isCompact_cthickening
  let e := min r t
  have he : 0<e := lt_min hr ht
  have hbuf : IsCompact (cthickening e K) := htK.of_isClosed_subset
    isClosed_cthickening (cthickening_mono (min_le_right _ _) K)
  obtain ⟨c,hc,_hc01,hcs,hc1⟩ := exists_msmooth_support_eq_eq_one_iff
    𝓘(ℝ,Spatial) (s:=thickening e K) isOpen_thickening hK.isClosed
      (self_subset_thickening he K)
  have hts : tsupport c⊆cthickening e K := by
    rw [tsupport,hcs]
    exact closure_minimal (thickening_subset_cthickening e K) isClosed_cthickening
  exact ⟨c,hc.contDiff,hbuf.of_isClosed_subset isClosed_closure hts,
    hts.trans ((cthickening_mono (min_le_left _ _) K).trans hrU),
    fun p hp=>(hc1 p).mp hp⟩

theorem exists_scalar_cutoffs : ∃ chi psi : Spatial→ℝ,
    ContDiff ℝ (∞ : WithTop ℕ∞) chi ∧ HasCompactSupport chi ∧
    tsupport chi⊆ball 0 (3/16) ∧ (∀z∈ball 0 (1/16),chi z=1) ∧
    ContDiff ℝ (∞ : WithTop ℕ∞) psi ∧ HasCompactSupport psi ∧
    tsupport psi⊆scalarBall ∧ (∀z∈ball 0 (3/16),psi z=1) := by
  obtain ⟨chi,hc,hcc,hcs,hc1⟩ := scalar_compact_cutoff
    (closedBall (0:Spatial) (1/16)) (ball 0 (3/16)) (isCompact_closedBall _ _)
    isOpen_ball (closedBall_subset_ball (by norm_num))
  obtain ⟨psi,hp,hpc,hps,hp1⟩ := scalar_compact_cutoff
    (closedBall (0:Spatial) (3/16)) scalarBall (isCompact_closedBall _ _)
    isOpen_ball (closedBall_subset_ball (by norm_num))
  exact ⟨chi,psi,hc,hcc,hcs,fun z hz=>hc1 z (ball_subset_closedBall hz),
    hp,hpc,hps,fun z hz=>hp1 z (ball_subset_closedBall hz)⟩

theorem scalar_localized_smooth (Ω : Set Spatial) (hΩ : IsOpen Ω)
    (chi f : Spatial→ℝ) (hc : ContDiff ℝ (∞ : WithTop ℕ∞) chi)
    (hs : tsupport chi⊆Ω) (hf : ContDiffOn ℝ (∞ : WithTop ℕ∞) f Ω) :
    ContDiff ℝ (∞ : WithTop ℕ∞) (fun z=>chi z*f z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z∈tsupport chi
  · exact hc.contDiffAt.mul ((hf z (hs hz)).contDiffAt (hΩ.mem_nhds (hs hz)))
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp hz] with w hw
    change chi w=0 at hw
    simp [hw]

theorem scalar_localized_compact (chi f : Spatial→ℝ) (hc : HasCompactSupport chi) :
    HasCompactSupport (fun z=>chi z*f z) :=
  hc.mono (by intro z hz he; exact hz (by simp [he]))

theorem derivative_congr_near (f g : Spatial→ℝ) (z : Spatial)
    (he : f =ᶠ[𝓝 z] g) (i : Fin 3) : spatialDeriv f z i=spatialDeriv g z i := by
  unfold spatialDeriv
  apply Filter.EventuallyEq.deriv_eq
  exact he.comp_tendsto (by
    simpa using (((continuous_const : Continuous (fun _ : ℝ => z)).update i
      continuous_id).continuousAt (x := z i)).tendsto)

theorem hessian_congr_near (f g : Spatial→ℝ) (z : Spatial)
    (he : f =ᶠ[𝓝 z] g) (i j : Fin 3) : hessian f z i j=hessian g z i j := by
  apply derivative_congr_near
  filter_upwards [eventually_eventually_nhds.mpr he] with w hw
  exact derivative_congr_near f g w hw i

theorem localized_hessian_recovery (chi f : Spatial→ℝ)
    (ho : ∀z∈ball (0:Spatial) (1/16),chi z=1) (i j : Fin 3) :
    hessian (fun z=>chi z*f z) 0 i j=hessian f 0 i j := by
  apply hessian_congr_near
  filter_upwards [isOpen_ball.mem_nhds (by simp : (0:Spatial)∈ball 0 (1/16:ℝ))] with z hz
  rw [ho z hz,one_mul]

end KWScalarHessianConsumer
