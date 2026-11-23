import Input3ModeProfileRegularity

open Set Filter
open MWLitSpModeContract784 (ModeState ModeProfileRhoBound)
open Input3OriginalProjectors (band)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3ModeSurjectivity

theorem profile_face {w : ℝ → ModeState} {C : ℝ} (h : ModeProfileRhoBound C w) :
    ∃ v : ModeState, Tendsto w (𝓝[<] 4) (𝓝 v) := by
  apply cauchy_map_iff_exists_tendsto.1
  rw [IsUniformAddGroup.cauchy_map_iff_tendsto]
  refine ⟨inferInstance,?_⟩
  let L := 𝓝[<] (4:ℝ)
  have ht : Tendsto id L (𝓝 (4:ℝ)) := nhdsWithin_le_nhds
  have hx : Tendsto (fun p : ℝ × ℝ => p.1) (L ×ˢ L) (𝓝 (4:ℝ)) := ht.comp tendsto_fst
  have hy : Tendsto (fun p : ℝ × ℝ => p.2) (L ×ˢ L) (𝓝 (4:ℝ)) := ht.comp tendsto_snd
  have hr := ((hx.sub hy).abs.div hx (by norm_num : (4:ℝ)≠0)).rpow_const (p := (1/3:ℝ)) (Or.inr (by norm_num))
  have he : Tendsto (fun p : ℝ × ℝ => C * (|p.1-p.2|/p.1)^(1/3:ℝ)) (L ×ˢ L) (𝓝 0) := by
    simpa using hr.const_mul C
  apply squeeze_zero_norm' _ he
  have hb : ∀ᶠ y in L, y ∈ band := Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<4)
  have near := (hx.sub hy).abs.eventually_lt (hx.div_const 2) (by norm_num : |(4:ℝ)-4| < 4/2)
  filter_upwards [tendsto_fst.eventually hb,tendsto_snd.eventually hb,near] with p hp hq hd
  exact h.2 p.1 hp p.2 hq hd.le

theorem extend_weight {g : ℝ → ModeState} {C : ℝ} (h : ModeProfileRhoBound C (fun s => s • g s)) :
    ∃ G : ℝ → ModeState, ContinuousOn G (Ioc (0:ℝ) 4) ∧ EqOn G g band := by
  let V := fun s : ℝ => s • g s
  obtain ⟨v,hv⟩ := profile_face h
  let W := fun s : ℝ => if s = 4 then v else V s
  have hw : ContinuousOn W (Ioc (0:ℝ) 4) := by
    intro s hs
    by_cases e : s=4
    · subst s
      apply (continuousWithinAt_iff_continuousAt_restrict W hs).2
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨d,hd,he⟩ := Metric.tendsto_nhdsWithin_nhds.1 hv ε hε
      refine ⟨d,hd,fun z hz => ?_⟩
      by_cases h4 : z.val=4
      · simpa [W,Set.restrict,h4] using hε
      · change dist (W z.val) (W 4) < ε
        simp only [W,if_neg h4,if_pos rfl]
        exact he (lt_of_le_of_ne z.property.2 h4) hz
    · have hb : s ∈ band := ⟨hs.1,lt_of_le_of_ne hs.2 e⟩
      have he : W =ᶠ[𝓝 s] V := by
        filter_upwards [isOpen_Ioo.mem_nhds hb] with y hy
        exact if_neg hy.2.ne
      exact (((profile_cont h).continuousAt (isOpen_Ioo.mem_nhds hb)).congr_of_eventuallyEq he).continuousWithinAt
  refine ⟨fun s => s⁻¹ • W s,(continuousOn_id.inv₀ (fun s (hs : s ∈ Ioc (0:ℝ) 4) => hs.1.ne')).smul hw,?_⟩
  intro s hs
  simp [W,V,hs.2.ne,inv_smul_smul₀ hs.1.ne']

end Input3ModeSurjectivity
