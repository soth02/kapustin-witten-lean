import Input1ConeCompactLimit
import Input1ConeHReg
import Input1CartesianGraphLimit
set_option autoImplicit false
noncomputable section
open KWKerRealSourceBindCore717 KWKerRealRadialBind718 KWISpecSourceCompletion735
open Filter Set MeasureTheory Input1ConeHReg
open scoped Topology ContDiff
namespace Input1ConeWeakLift

private theorem finite_memLp (K : Set Space) (hK : IsCompact K) (F : Space → V)
    (hf : ContinuousOn F K) : MemLp F 2 (volume.restrict K) := by
  haveI : IsFiniteMeasure ((volume : Measure Space).restrict K) :=
    ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hf
  apply MemLp.of_bound (hf.aestronglyMeasurable hK.measurableSet) C
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Space)) hK.measurableSet] with x hx
  exact hC x hx

private theorem test_restrict {K : Set Space} (hK : K ⊆ nativeOpen) (g : Space → V)
    (hz : ∀ x ∉ K, g x = 0) (hi : IntegrableOn g K volume) :
    Integrable g nativeMeasure ∧ (∫ x, g x ∂nativeMeasure) = ∫ x in K, g x := by
  have hr : nativeMeasure.restrict K = volume.restrict K :=
    Measure.restrict_restrict_of_subset hK
  have hi' : IntegrableOn g K nativeMeasure := by simpa only [IntegrableOn,hr] using hi
  have hsup : Function.support g ⊆ K := by
    intro x hx; exact Classical.byContradiction fun hn => hx (hz x hn)
  refine ⟨(integrableOn_iff_integrable_of_support_subset hsup).mp hi',?_⟩
  simpa only [hr] using (setIntegral_eq_integral_of_forall_compl_eq_zero (μ := nativeMeasure) hz).symm

/-- Passing the actual smooth Cartesian residual identity to a compact-local L² graph limit. -/
theorem weak_limit (F : Space → V) (G : ℕ → Space → V) (hF : NativeLocal F)
    (hG : ∀ n x, x ∈ nativeOpen → ContDiffAt ℝ ∞ (G n) x)
    (hlim : ∀ K : Set Space, IsCompact K → K ⊆ nativeOpen →
      Tendsto (fun n => eLpNorm (fun x => G n x - F x) 2 (volume.restrict K)) atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (Xi2 (G n)) 2 (volume.restrict K)) atTop (𝓝 0))
    (hrow : ∀ (φ : Space → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ nativeOpen → ∀ n,
      (∑ j : Fin 3, ∫ x in tsupport φ, fderiv ℝ φ x (sigma j) • coeff j (G n x)) =
      (∫ x in tsupport φ, φ x • zeroth x (G n x)) -
      (∫ x in tsupport φ, φ x • Xi2 (G n) x)) : NativeWeak F := by
  intro φ hφ hc hu
  let K := tsupport φ
  obtain ⟨hval,hres⟩ := hlim K hc hu
  have hs (n x) (hx : x ∈ K) := hG n x (hu hx)
  have hcont (n) : ContinuousOn (G n) K := fun x hx => (hs n x hx).continuousAt.continuousWithinAt
  have hder (n) (j : Fin 3) : ContinuousOn (fun x => fderiv ℝ (G n) x (sigma j)) K :=
    fun x hx => (((hs n x hx).fderiv_right (m := 0) (by simp)).clm_apply
      contDiffAt_const).continuousAt.continuousWithinAt
  have hZ : ContinuousOn zeroth K := zeroth_smooth.continuousOn.mono hu
  have hxi (n) : ContinuousOn (Xi2 (G n)) K := by
    change ContinuousOn (fun x => Xi2 (G n) x) K
    simp only [original]
    exact (continuousOn_finset_sum _ (fun j _ => (coeff j).continuous.comp_continuousOn (hder n j))).add
      (hZ.clm_apply (hcont n))
  have hfn := fun n => finite_memLp K hc (G n) (hcont n)
  have hf := hF K hc hu
  have htest (j : Fin 3) : ContinuousOn (fun x => fderiv ℝ φ x (sigma j) • coeff j) K :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).smul continuous_const).continuousOn
  have vals (j : Fin 3) := compact_pair_limit K hc _ (htest j) F G hf hfn hval
  have pots := compact_pair_limit K hc (fun x => φ x • zeroth x)
    (hφ.continuous.continuousOn.smul hZ) F G hf hfn hval
  have res := compact_pair_limit K hc (fun x => φ x • ContinuousLinearMap.id ℝ V)
    ((hφ.continuous.smul continuous_const).continuousOn) 0 (fun n => Xi2 (G n)) (by simp)
    (fun n => finite_memLp K hc _ (hxi n)) (by simpa using hres)
  have hL := tendsto_finset_sum Finset.univ (fun j _ => (vals j).2)
  have hR := pots.2.sub res.2
  have hab : (∑ j : Fin 3, ∫ x in K, fderiv ℝ φ x (sigma j) • coeff j (F x)) =
      ∫ x in K, φ x • zeroth x (F x) := by
    have hR' : Tendsto (fun n => ∑ j : Fin 3, ∫ x in K, fderiv ℝ φ x (sigma j) • coeff j (G n x))
        atTop (𝓝 (∫ x in K, φ x • zeroth x (F x))) := by
      simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,Pi.zero_apply,smul_zero,
        integral_zero,sub_zero] at hR
      exact hR.congr (fun n => (hrow φ hφ hc hu n).symm)
    exact tendsto_nhds_unique hL hR'
  have vtr (j : Fin 3) := test_restrict hu (fun x => fderiv ℝ φ x (sigma j) • coeff j (F x))
    (fun x hx => by simp [fderiv_of_not_mem_tsupport ℝ hx]) (vals j).1
  have ptr := test_restrict hu (fun x => φ x • zeroth x (F x))
    (fun x hx => by
      have hh : φ x = 0 := (not_mem_tsupport_iff_eventuallyEq.mp hx).self_of_nhds
      simp [hh]) pots.1
  refine ⟨fun j => (vtr j).1, ptr.1,?_⟩
  simp_rw [(fun j => (vtr j).2),ptr.2]
  exact hab

end Input1ConeWeakLift
#print axioms Input1ConeWeakLift.weak_limit
