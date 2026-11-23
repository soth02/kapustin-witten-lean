import Input3ImagePhysicalData

open Set Filter KWTargetPerturbation KWXprimeU1 MWLitLprimePhysicalLinearMap772
open MWLitCpackElaboration1201 MWLitFibreSpectralProjectors149 Input3PhysicalMass
open scoped Topology Matrix
set_option autoImplicit false
noncomputable section
namespace Input3ImageData

noncomputable def axis : ℝ →L[ℝ] Point := ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) 3
theorem axis_height (s : ℝ) : axis s 3 = s := by
  change (Pi.single 3 s : Point) 3 = s
  exact Pi.single_eq_same ..
theorem axis_Q {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 4) : axis s ∈ KWMW268.Q0box 0 := by
  refine ⟨fun j => ?_,(axis_height s) ▸ hs⟩
  change -KWMW268.a 0 < (Pi.single 3 s : Point) j.castSucc ∧ (Pi.single 3 s : Point) j.castSucc < KWMW268.a 0
  rw [Pi.single_eq_of_ne (show j.castSucc ≠ (3:Fin 4) from Fin.castSucc_ne_last j)]
  norm_num [KWMW268.a]

theorem axis_eq (s : ℝ) : axis s = atHeight 0 s := by
  funext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · exact (axis_height s).trans (atHeight_y 0 s).symm
  · rw [atHeight_tangential]
    change (Pi.single 3 s : Point) j.castSucc = 0
    rw [Pi.single_eq_of_ne (show j.castSucc ≠ (3:Fin 4) from Fin.castSucc_ne_last j)]

abbrev chart (u : Xprime) := KWHmu396.Tq 0 0 u.val

def HeightOnly (u : Xprime) : Prop :=
  ∀ p ∈ KWMW268.Q0box 0, chart u p = chart u (axis (p 3))

theorem mode_zero (PiX : (Fin 3 → ℤ) → Xprime →ₗ[ℝ] Xprime)
    (hI2 : ∀ n u, EqOn (chart (PiX n u)) (MWLitSpModeContract784.modeProjFun n (chart u))
      (KWMW268.Q0box 0)) (v : Xprime) : HeightOnly (PiX 0 v) := by
  intro p hp
  rw [hI2 0 v hp,hI2 0 v (axis_Q hp.2)]
  simp only [MWLitSpModeContract784.modeProjFun,MWLitSpModeContract784.modeKernel,
    if_true,axis_height]

def profile (u : Xprime) (s : ℝ) := chart u (axis s)

theorem diff_chart (u : Xprime) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    DifferentiableAt ℝ (chart u) p := by
  obtain ⟨U,hU,_,he,_,_⟩ := u.property
  have hc := (hU.differentiableOn (by norm_num) p (Q_sub_slab hp)).differentiableAt
    (KWMW272.Slab_open.mem_nhds (Q_sub_slab hp))
  exact hc.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
    ((KWMW268Open286.Q0box_open 0).mem_nhds hp) (fun _ h => (he h).symm))

theorem profile_deriv (u : Xprime) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 4) :
    HasDerivAt (profile u) (fderiv ℝ (chart u) (axis s) (Pi.single 3 1)) s :=
  (diff_chart u (axis_Q hs)).hasFDerivAt.comp_hasDerivAt s axis.hasFDerivAt.hasDerivAt

theorem slot (u : Xprime) (honly : HeightOnly u) {p : Point} (hp : p ∈ KWMW268.Q0box 0) (j : Fin 4) :
    RhoD (chart u) j p = if j=3 then p 3 • deriv (profile u) (p 3) else 0 := by
  have he : (chart u) =ᶠ[𝓝 p] (fun q : Point => profile u (q 3)) :=
    Filter.eventuallyEq_of_mem ((KWMW268Open286.Q0box_open 0).mem_nhds hp) (fun _ h => honly _ h)
  have hd := (profile_deriv u hp.2).differentiableAt.hasFDerivAt.comp p
    (hasFDerivAt_apply (𝕜:=ℝ) 3 p)
  simp only [Function.comp_def] at hd
  rw [RhoD,he.fderiv_eq,hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply]
  by_cases h : j=3
  · subst j; rw [Pi.single_eq_same,if_pos rfl]; rfl
  · rw [Pi.single_eq_of_ne (Ne.symm h),map_zero,smul_zero,if_neg h]

theorem piPlus_eq (v : KWFmu370.St) : KWXprimeU0.PiPlus v = E149 1 v + E149 2 v := by
  apply KWXprimeU0.flat.injective
  rw [E149_pos]
  change KWXprimeU0.flat (KWXprimeU0.flat.symm _) = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

theorem trace (u : Xprime) (a : ℕ) (ha : a=1 ∨ a=2) (k : Fin 24) :
    Tendsto (fun s => Input3ZeroProfile.row (GmOffDiagSym159.Ec a) k (cf (profile u s)))
      (𝓝[<] 4) (𝓝 0) := by
  obtain ⟨U,_,_,he,_,ht⟩ := u.property
  have tr := ht 0
  rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0:ℝ)<4)] at tr
  have hc := (((cf.comp (E149 a)).continuous.tendsto 0).comp tr)
  have hk := (continuous_apply k).continuousAt.tendsto.comp hc
  simp only [Function.comp_def,map_zero,Pi.zero_apply] at hk
  apply hk.congr'
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<4)] with s hs
  rw [profile,chart,← he (axis_Q hs),axis_eq,Input3ZeroProfile.row_apply,cf_apply,← projector_coordinates]
  change cf (E149 a (KWXprimeU0.PiPlus _)) k = cf (E149 a _) k
  rw [piPlus_eq,map_add,E149_comp,E149_comp]
  rcases ha with rfl|rfl <;> norm_num

end Input3ImageData
