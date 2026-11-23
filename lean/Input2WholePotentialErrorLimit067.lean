import Input2InteriorZeroExtensionL2060
import Input2CompactPotentialL2Difference066
import Input2CompactPotentialL2DifferenceApp066
import Input2ShrinkingKernelL2Approximation064
import Input2InteriorConvolutionTests061
set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology ContDiff Pointwise ComplexInnerProductSpace ENNReal
namespace Input2WholePotentialErrorLimit067
open KWSeamm280 KWSzaHtail258

theorem whole_potential_error_tendsto
    (d : KWTargetApproximation.Data) (hs : KWMinimumTarget.ScalarSmooth d)
    (g : Carrier muX)
    (K : Set X3) (hK : IsCompact K)
    (hKpos : K ⊆ {x : X3 | 0 < x 2})
    (hgK : ∀ᵐ x ∂muX, x ∉ K → (g : X3 → CValue) x = 0)
    (r : ℝ) (hr : 0 < r)
    (hLpos : K + Metric.closedBall (0 : X3) r ⊆ {x : X3 | 0 < x 2})
    (eps : ℕ → ℝ) (heps : ∀ n, 0 < eps n)
    (hepsr : ∀ n, eps n ≤ r)
    (heps0 : Tendsto eps atTop (𝓝 (0 : ℝ)))
    (rho : ℕ → X3 → ℝ)
    (hrho : ∀ n, ContDiff ℝ ∞ (rho n))
    (hrhoc : ∀ n, HasCompactSupport (rho n))
    (hrhoi : ∀ n, Integrable (rho n) (volume : Measure X3))
    (hrhon : ∀ n, ∀ y : X3, 0 ≤ rho n y)
    (hrhom : ∀ n, (∫ y, rho n y ∂(volume : Measure X3)) = 1)
    (hrhos : ∀ n, tsupport (rho n) ⊆ Metric.closedBall (0 : X3) (eps n)) :
    let Omega : Set X3 := {x : X3 | 0 < x 2}
    let g0 : X3 → CValue := Omega.indicator (g : X3 → CValue)
    let w0 : X3 → CValue := Omega.indicator
      (fun x => KWPairConsumer330.potential d x ((g : X3 → CValue) x))
    let v : ℕ → X3 → CValue :=
      fun n x => ∫ y, rho n y • g0 (x - y) ∂(volume : Measure X3)
    let e : ℕ → X3 → CValue := fun n x =>
      KWPairConsumer330.potential d x (v n x) -
        ∫ y, rho n y • w0 (x - y) ∂(volume : Measure X3)
    (∀ n, MemLp (e n) 2 (volume : Measure X3)) ∧
      Tendsto (fun n => eLpNorm (e n) 2 (volume : Measure X3))
        atTop (𝓝 (0 : ℝ≥0∞)) := by
  intro Omega g0 w0 v e
  have hOm : MeasurableSet Omega :=
    (isOpen_lt continuous_const (continuous_apply 2)).measurableSet
  -- one fixed compact interior set, chosen before all `n`
  set L : Set X3 := K + Metric.closedBall (0 : X3) r with hLdef
  have hLc : IsCompact L := hK.add (isCompact_closedBall (0 : X3) r)
  have hKL : K ⊆ L := fun x hx =>
    ⟨x, hx, 0, Metric.mem_closedBall_self hr.le, add_zero x⟩
  -- full-volume memberships of the zero extensions
  have hg0 : MemLp g0 2 (volume : Measure X3) :=
    Input2InteriorZeroExtensionL2060.zero_extend_memLp g
  have hw0 : MemLp w0 2 (volume : Measure X3) :=
    Input2InteriorZeroExtensionL2060.zero_extended_potential_memLp d hs g K hK hKpos hgK
  have hgK' : ∀ᵐ x ∂(volume : Measure X3), x ∈ Omega → x ∉ K →
      (g : X3 → CValue) x = 0 :=
    (ae_restrict_iff' hOm).1 hgK
  have hg0K : ∀ᵐ x ∂(volume : Measure X3), x ∉ K → g0 x = 0 := by
    filter_upwards [hgK'] with x hx hxK
    by_cases hxO : x ∈ Omega
    · simp only [g0, Set.indicator_of_mem hxO, hx hxO hxK]
    · simp only [g0, Set.indicator_of_not_mem hxO]
  have hw0L : ∀ᵐ x ∂(volume : Measure X3), x ∉ L → w0 x = 0 := by
    filter_upwards [hgK'] with x hx hxL
    by_cases hxO : x ∈ Omega
    · have hxK : x ∉ K := fun h => hxL (hKL h)
      simp only [w0, Set.indicator_of_mem hxO, hx hxO hxK,
        Input2InteriorZeroExtensionL2060.potential_zero]
    · simp only [w0, Set.indicator_of_not_mem hxO]
  -- each actual mollification is supported in the same `L`
  have hsub : ∀ n, K + tsupport (rho n) ⊆ L := fun n =>
    Set.add_subset_add (subset_refl K)
      ((hrhos n).trans (Metric.closedBall_subset_closedBall (hepsr n)))
  have hvsupp : ∀ n, ∀ x, x ∉ L → v n x = 0 := by
    intro n x hxL
    have hT := (Input2InteriorConvolutionTests061.convolution_test603_of_essential_support
      g0 hg0 K hK hg0K (rho n) (hrho n) (hrhoc n) ((hsub n).trans hLpos)).2
    by_contra hne
    exact hxL ((hsub n) (hT (subset_tsupport _ hne)))
  -- shrinking-kernel approximation, applied separately to `g0` and `w0`
  have hA := Input2ShrinkingKernelL2Approximation064.shrinking_kernel_l2_approximation
    g0 hg0 eps heps heps0 rho hrho hrhoc hrhoi hrhon hrhom hrhos
  have hQ := Input2ShrinkingKernelL2Approximation064.shrinking_kernel_l2_approximation
    w0 hw0 eps heps heps0 rho hrho hrhoc hrhoi hrhon hrhom hrhos
  dsimp only at hA hQ
  obtain ⟨hvm, hvt⟩ := hA
  obtain ⟨hqm, hqt⟩ := hQ
  -- the fixed-`L` constant, chosen once
  obtain ⟨B, -, hB⟩ :=
    Input2CompactPotentialL2DifferenceApp066.consumer_error_bound d hs L hLc hLpos
  have hF := fun n => hB (v n) g0
    (fun x => w0 x - ∫ y, rho n y • w0 (x - y) ∂(volume : Measure X3))
    (hvm n) hg0 (hw0.sub (hqm n))
  -- `e n` is a.e. the truncated difference plus the signed remainder `w0 - Q_n w0`
  have he : ∀ n, e n =ᵐ[(volume : Measure X3)] (fun x => L.indicator
      (fun y => KWPairConsumer330.potential d y (v n y) -
        KWPairConsumer330.potential d y (g0 y)) x +
      (w0 x - ∫ y, rho n y • w0 (x - y) ∂(volume : Measure X3))) := by
    intro n
    filter_upwards [hw0L] with x hx
    show KWPairConsumer330.potential d x (v n x) -
        ∫ y, rho n y • w0 (x - y) ∂(volume : Measure X3) = _
    by_cases hxL : x ∈ L
    · have hxO : x ∈ Omega := hLpos hxL
      have hwx : w0 x = KWPairConsumer330.potential d x (g0 x) := by
        simp only [w0, g0, Set.indicator_of_mem hxO]
      rw [Set.indicator_of_mem hxL, hwx]
      abel
    · rw [Set.indicator_of_not_mem hxL, hvsupp n x hxL, hx hxL,
        Input2InteriorZeroExtensionL2060.potential_zero]
      simp
  refine ⟨fun n => (hF n).1.ae_eq (he n).symm, ?_⟩
  have hcomm : ∀ n,
      eLpNorm (fun x => (∫ y, rho n y • w0 (x - y) ∂(volume : Measure X3)) - w0 x) 2
          (volume : Measure X3) =
        eLpNorm (fun x => w0 x - ∫ y, rho n y • w0 (x - y) ∂(volume : Measure X3)) 2
          (volume : Measure X3) := fun n =>
    eLpNorm_sub_comm (fun x => ∫ y, rho n y • w0 (x - y) ∂(volume : Measure X3)) w0 2
      (volume : Measure X3)
  have h1 := ENNReal.Tendsto.const_mul hvt (Or.inr (ENNReal.ofReal_ne_top (r := B)))
  rw [mul_zero] at h1
  have h2 := hqt.congr hcomm
  have hup := h1.add h2
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun n => zero_le _) (fun n => ?_)
  rw [eLpNorm_congr_ae (he n)]
  exact (hF n).2

end Input2WholePotentialErrorLimit067
