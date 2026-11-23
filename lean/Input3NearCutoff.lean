import Join443
import Input3WeightedPhysicalSlab
import Input3PeriodLift
open scoped ContDiff
open Set KWTargetPerturbation KWA3HolderSpace KWMW268 KWMW272 KWA3OrdinaryParametrix
open Input3OneSidedAction Input3OneSidedRaw Input3Shell
set_option autoImplicit false
noncomputable section
namespace Input3NearSource

theorem distance_scale {p q : Point} (hp : p∈Slab) (h : dist p q≤p 3/2) :
    dist p q ≤ 4 * (dist p q / p 3)^(1/3:ℝ) := by
  have h0 := div_nonneg (dist_nonneg : 0≤dist p q) hp.1.le
  have h1 : dist p q / p 3 ≤ 1 := (div_le_one hp.1).2 (by linarith [hp.1])
  have he : dist p q / p 3 ≤ (dist p q / p 3)^(1/3:ℝ) := by
    exact Real.self_le_rpow_of_le_one h0 h1 (by norm_num)
  calc dist p q = p 3*(dist p q / p 3) := by field_simp [hp.1.ne']
       _ ≤ 4*(dist p q / p 3)^(1/3:ℝ) := mul_le_mul hp.2.le he h0 (by norm_num)

/-- The smooth cutoff suppresses a jump of the unrestricted source at the edge of the patch. -/
theorem cutoff_global {Ω inner : Set Point} {μ : ℝ}
    (c : KWA3OrdinaryStep.OrdinaryCutoff Ω inner (1/3))
    (hΩ : HeightPatch Ω) (hc : ContDiff ℝ (∞ : WithTop ℕ∞) c.chi) (hs : HasCompactSupport c.chi)
    {f : Source} (hf : WeightedHolderOn Ω (μ-1) (1/3) f) :
    ∃ C : ℝ, 0≤C ∧ ScaledHolderBound Slab (1/3) C
      (fun p => c.chi p • normalizedField (μ-1) f p) := by
  obtain ⟨A,hA,hv⟩ := weightedHolder_normalized_bound hf
  obtain ⟨B,hB,hJ⟩ := KWA3HolderRows.weightedHolder_cutoff hΩ c.holder hf
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc (by simp)
  let C := B + 4*(L:ℝ)*A
  have hBC : B≤C := by dsimp [C];exact le_add_of_nonneg_right (by positivity)
  have hv0 (p : Point) (hp : p∈Slab) (h : p∉Ω) : c.chi p = 0 := c.supported p hp.1 h
  have he (p : Point) : normalizedField (μ-1) (fun x => c.chi x • f x) p =
      c.chi p • normalizedField (μ-1) f p := smul_comm _ _ _
  refine ⟨C,hB.trans hBC,?_,?_⟩
  · intro p hp
    dsimp only
    by_cases h : p∈Ω
    · rw [←he];exact (hJ.1 p h).trans hBC
    · rw [hv0 p hp h,zero_smul,norm_zero];exact hB.trans hBC
  · intro p hp q hq hd
    dsimp only
    have hpow := Real.rpow_nonneg (div_nonneg (dist_nonneg : 0≤dist p q) hp.1.le) (1/3:ℝ)
    have hdist := distance_scale hp hd
    have hcross (x z : Point) (hx : x∈Ω) (hz : z∈Slab) (hn : z∉Ω) (heq : dist x z = dist p q) :
        ‖c.chi x • normalizedField (μ-1) f x‖ ≤ C*(dist p q / p 3)^(1/3:ℝ) := by
      have hLip := hL.dist_le_mul x z
      rw [hv0 z hz hn,dist_zero_right,heq] at hLip
      rw [norm_smul]
      calc ‖c.chi x‖*‖normalizedField (μ-1) f x‖
            ≤ ((L:ℝ)*dist p q)*A := mul_le_mul hLip (hv x hx) (norm_nonneg _) (by positivity)
           _ ≤ ((L:ℝ)*(4*(dist p q / p 3)^(1/3:ℝ)))*A :=
             mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist L.coe_nonneg) hA
           _ ≤ C*(dist p q / p 3)^(1/3:ℝ) := by dsimp [C];nlinarith [mul_nonneg hB hpow]
    by_cases h : p∈Ω
    · by_cases j : q∈Ω
      · rw [←he,←he];exact (hJ.2 p h q j hd).trans (mul_le_mul_of_nonneg_right hBC hpow)
      · rw [hv0 q hq j,zero_smul,sub_zero];exact hcross p q h hq j rfl
    · rw [hv0 p hp h,zero_smul,zero_sub,norm_neg]
      by_cases j : q∈Ω
      · exact hcross q p j hp h (dist_comm ..)
      · rw [hv0 q hq j,zero_smul,norm_zero];exact mul_nonneg (hB.trans hBC) hpow

end Input3NearSource
