import Input3AllPeriodHeightFields

open Set KWTargetPerturbation KWMW268 KWFmu370
open Input3PhysicalKernel (pt pt_height)
open Input3OriginalProjectors (band pair paired_bound ProfileBound)
open MWLitSpModeContract784 (ModeState ModeAdmissible ModeProfileRhoBound embedModeProfile)
open Input3ModeSurjectivity (mode_solvable xprime_of_mode_profile)
open MWLitLprimePhysicalLinearMap772 (lphysSlab Jop_apply)
open Input3Period (X F Xchart Fchart)
set_option autoImplicit false
noncomputable section
namespace Input3AllPeriodRealization

/-- The datum is independent of the torus point on the actual chart. -/
def ZeroModeSource (k : ℕ) (f : F k) : Prop :=
  ∀ p ∈ Q0box k, Fchart k f p = Fchart k f (pt 0 (p 3))

private theorem embed_zero (w : ℝ → ModeState) (p : Point) :
    embedModeProfile 0 w p = KWXprimeU0.flat.symm (w (p 3) 0) := by
  simp [embedModeProfile,MWLitSpModeLiftRhoBoundLean790.phase_zero]

theorem zero_mode_solvable (k : ℕ) (f : F k) (hf : ZeroModeSource k f) :
    ∃! u : X k, EqOn (lphysSlab (Xchart k u)) (Fchart k f) (Q0box k) := by
  obtain ⟨R,_,_,er,C,hC,bR⟩ := f.property
  let b (s : ℝ) := Fchart k f (pt 0 s)
  let g : ℝ → ModeState := pair b (fun _ => 0)
  have hga : ModeAdmissible 0 g := by intro _ _; simp [g,pair]
  have hbr : ProfileBound C (fun s => s • b s) := by
    have e : EqOn (fun p : Point => p 3 • R p) (fun p => p 3 • Fchart k f p) (Q0box k) :=
      fun p hp => congrArg (fun v : St => p 3 • v) (er hp)
    simpa only [pt_height,b] using rho_profile (Input3Period.RhoBound_congr e bR)
  have hg : ModeProfileRhoBound C (fun s => s • g s) := by
    have e : (fun s => s • g s) = pair (fun s => s • b s) (fun _ => 0) := by
      funext s i
      fin_cases i <;> simp [pair,g]
    rw [e]
    exact paired_bound hC hbr ⟨fun _ _ => by simpa using hC,fun y hy z _ _ => by
      simp only [sub_self,norm_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (div_nonneg (abs_nonneg _) hy.1.le) _)⟩
  obtain ⟨w,hwa,hode,h4,htr,hB⟩ := mode_solvable 0 g hga ⟨C,hC,hg⟩
  have hd := fun s (hs : s ∈ band) => (hode s hs).differentiableAt
  obtain ⟨u,hu⟩ := xprime_of_mode_profile 0 w hwa hd h4 htr hB
  let U := embedModeProfile 0 w
  have H : HeightOnly U := by
    intro p q e
    simp only [U,embed_zero,e]
  let u₀ : X 0 := ⟨u.val,u.property⟩
  obtain ⟨v,hv⟩ := transport_height_state k 0 u₀ U H hu
  have hphys := (MWLitSpModeOdeIffLphysSlabLean805.mode_ode_iff_lphys_slab 0 w g hwa hga hd).mp
    (fun s hs => (hode s hs).deriv)
  have ev : EqOn (lphysSlab (Xchart k v)) (Fchart k f) (Q0box k) := by
    intro p hp
    have hc := Input3AllPeriodSeparation.cartesian_congr hv hp
    rw [hc,physics_height H p (pt 0 (p 3)) (pt_height ..).symm]
    rw [show lphysSlab U (pt 0 (p 3)) = _ from hphys _ (center_in 0 hp.2),Jop_apply,embed_zero,pt_height]
    simpa [g,pair,b] using (hf p hp).symm
  exact ⟨v,ev,fun q hq => Input3AllPeriodSeparation.prescribed_source_unique k f hq ev⟩

end Input3AllPeriodRealization
