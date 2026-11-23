import A3OrdinaryTracePreservation

noncomputable section
namespace KWA3OrdinaryTraceRate
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWA3OrdinaryTracePreservation Set Filter
open scoped Topology

/-- A concrete quantitative input matching the positive ordinary order in
ORDINARY_TRACE_018 (1),(13), after bounded chart pullback. This definition
does NOT establish the imported ordinary parametrix, all-order entry or its
application to the actual correction. It is strictly stronger data than a
bare trace and is kept as an explicit premise of the finite consumers. -/
def OrdinaryHalfPowerControl (d : Data) (s : Amplitude) (v : Correction) : Prop :=
  ∀ K : Set BoundaryPoint, IsCompact K → K ⊆ ordinaryBoundary d →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ eta : ℝ, 0 < eta ∧
      ∀ y : ℝ, 0 < y → y < eta → ∀ q ∈ K,
        ‖tangentialRead d s v.1 q y‖ ≤ C*Real.sqrt y

theorem correction_trace_of_half_power (d : Data) (s : Amplitude) (v : Correction)
    (h : OrdinaryHalfPowerControl d s v) :
    ∀ K : Set BoundaryPoint, IsCompact K → K ⊆ ordinaryBoundary d →
      TendstoUniformlyOn (fun y q => tangentialRead d s v.1 q y)
        (fun _ => 0) (𝓝[>] 0) K := by
  intro K hK ho
  obtain ⟨C,hC,eta,heta,hb⟩ := h K hK ho
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro eps heps
  have ht : Tendsto (fun y : ℝ => C*Real.sqrt y) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_const.mul Real.continuous_sqrt).tendsto (0 : ℝ)).mono_left
      nhdsWithin_le_nhds
  have hsmall : ∀ᶠ y : ℝ in 𝓝[>] 0, C*Real.sqrt y < eps :=
    ht.eventually (eventually_lt_nhds heps)
  have hy : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
  have he : ∀ᶠ y : ℝ in 𝓝[>] 0, y < eta :=
    (eventually_lt_nhds heta).filter_mono nhdsWithin_le_nhds
  filter_upwards [hsmall,hy,he] with y hsmall hy he q hq
  simpa only [dist_zero_left,norm_neg] using (hb y hy he q hq).trans_lt hsmall

theorem O2_of_half_power (d : Data) (s : Amplitude) (B v : Correction)
    (hB : O2 d s B) (h : OrdinaryHalfPowerControl d s v) :
    O2 d s (addCorrection B v) :=
  O2_add_of_correction_trace d s B v hB (correction_trace_of_half_power d s v h)

end KWA3OrdinaryTraceRate
