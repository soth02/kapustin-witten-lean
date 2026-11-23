import WeakScalarData
import A3OrdinaryPatchCutoff

/-! Compact weak data can be tested against any globally smooth function.
A cutoff equal to one on a neighborhood of the common support makes the
test admissible; the weak scalar itself is never assumed smooth. -/
noncomputable section
set_option autoImplicit false
namespace KWWeakScalar
open KWTargetPerturbation KWA3CoreIBP MeasureTheory Set Filter Metric
open scoped ContDiff Topology

theorem compact_multiplier_integrable (u f : Point→ℝ) (S : Set Point)
    (hu : Integrable u) (hS : IsCompact S) (hs : Function.support u⊆S)
    (hf : Continuous f) : Integrable (fun p=>f p*u p) := by
  have hs' : Function.support (fun p=>f p*u p)⊆S := by
    intro p hp
    apply hs
    intro he
    exact hp (by simp [he])
  exact (integrableOn_iff_integrable_of_support_subset hs').mp
    (IntegrableOn.continuousOn_mul hf.continuousOn hu.integrableOn hS)

theorem compact_neighborhood_cutoff (S : Set Point) (hS : IsCompact S) :
    ∃ chi : Point→ℝ,ContDiff ℝ (∞ : WithTop ℕ∞) chi ∧
      HasCompactSupport chi ∧ ∀p∈S,chi =ᶠ[𝓝 p] fun _=>1 := by
  obtain ⟨r,hr,hrS⟩ := hS.exists_isCompact_cthickening
  obtain ⟨chi,hc,hcc,_hcs,hc1⟩ := KWA3OrdinaryPatchCutoff.compact_smooth_cutoff
    (cthickening r S) univ hrS isOpen_univ (subset_univ _)
  refine ⟨chi,hc,hcc,?_⟩
  intro p hp
  have hpr : p∈thickening r S := self_subset_thickening hr S hp
  filter_upwards [isOpen_thickening.mem_nhds hpr] with q hq
  exact hc1 q (thickening_subset_cthickening r S hq)

theorem derivative_congr_near (f g : Point→ℝ) (p : Point)
    (he : f =ᶠ[𝓝 p] g) (i : Fin 4) : D f i p=D g i p := by
  unfold D KWStaticKWDerivatives.coordDeriv
  apply Filter.EventuallyEq.deriv_eq
  exact he.comp_tendsto (by
    simpa using (((continuous_const : Continuous (fun _ : ℝ=>p)).update i
      continuous_id).continuousAt (x:=p i)).tendsto)

theorem smooth_test_pairing (u : Point→ℝ) (du : Fin 4→Point→ℝ) (S : Set Point)
    (hw : CompactWeakScalar u du S) (f : Point→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (i : Fin 4) :
    (∫p,du i p*f p)=-(∫p,u p*D f i p) := by
  obtain ⟨chi,hc,hcc,hnear⟩ := compact_neighborhood_cutoff S hw.compact
  have htestc : HasCompactSupport (fun p=>chi p*f p) :=
    hcc.mono (by intro p hp he; exact hp (by simp [he]))
  have he := hw.test_identity (fun p=>chi p*f p) (hc.mul hf) htestc i
  have hleft : (fun p=>u p*D (fun q=>chi q*f q) i p)=ᵐ[volume]
      (fun p=>u p*D f i p) := by
    filter_upwards [] with p
    by_cases hp : p∈S
    · have hd : D (fun q=>chi q*f q) i p=D f i p := by
        apply derivative_congr_near
        filter_upwards [hnear p hp] with q hq
        rw [hq,one_mul]
      rw [hd]
    · have hu : u p=0 := by
        by_contra hn
        exact hp (hw.value_support hn)
      simp [hu]
  have hright : (fun p=>du i p*(chi p*f p))=ᵐ[volume] (fun p=>du i p*f p) := by
    filter_upwards [] with p
    by_cases hp : p∈S
    · have hcp : chi p=1 := (hnear p hp).eq_of_nhds
      rw [hcp,one_mul]
    · have hu : du i p=0 := by
        by_contra hn
        exact hp (hw.derivative_support i hn)
      simp [hu]
  rw [integral_congr_ae hleft,integral_congr_ae hright] at he
  linarith

theorem smooth_test_integrability (u : Point→ℝ) (du : Fin 4→Point→ℝ) (S : Set Point)
    (hw : CompactWeakScalar u du S) (f : Point→ℝ)
    (hf : ContDiff ℝ (∞ : WithTop ℕ∞) f) (i : Fin 4) :
    Integrable (fun p=>du i p*f p) ∧ Integrable (fun p=>u p*D f i p) := by
  constructor
  · simpa only [mul_comm] using compact_multiplier_integrable (du i) f S
      (hw.derivative_integrable i) hw.compact (hw.derivative_support i) hf.continuous
  · simpa only [mul_comm] using compact_multiplier_integrable u (D f i) S
      hw.value_integrable hw.compact hw.value_support (D_smooth f hf i).continuous

end KWWeakScalar
