import Input3AllPeriodForcingProfile
import Input3WeightedPhysicalSlab

open Set Filter KWTargetPerturbation KWFmu370 KWMW268 KWOneSided419
open Input3OneSidedAction (weight)
open Input3OriginalProjectors (band)
open Input3SourceModes (coord)
open Input3PhysicalKernel (pt pt_height)
open Input3AllPeriodSeparation (Label profile coefficient chartCoefficient)
open KWXprimeU1 (TraceBC atHeight atHeight_y)
open GmOffDiagSym159 (cR)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3WeightedUniqueness

def Growth (k : ℕ) (μ : ℝ) (U : Point→St) : Prop :=
  ∃ B : ℝ, ∀ p∈Q0box k, ‖(weight μ p)⁻¹ • U p‖ ≤ B

theorem weight_coefficient (k : ℕ) (μ : ℝ) (U : Point→St) (s : ℝ) (n : Label) (l : Fin 24) :
    profile k (fun p => (weight μ p)⁻¹ • U p) s n l =
      ((((rS1 s)^μ)⁻¹:ℝ):ℂ)*profile k U s n l := by
  change coefficient (a k) (fun x => coord l ((weight μ (pt x s))⁻¹ • U (pt x s))) (-n) = _
  simp only [weight,pt_height,map_smul,Complex.real_smul]
  exact Input3AllPeriodSeparation.coefficient_mul _ _ _

/-- The cut radial weight agrees with a pure power on the lower collar and with one
on the upper collar. Each height endpoint uses only the trace prescribed there. -/
theorem weighted_traces (k : ℕ) {μ : ℝ} (hm : -1<μ) (U : Point→St)
    (hc : ContinuousOn U KWMW272.Slab) (hg : Growth k μ U) (ht : TraceBC U) (n : Label) :
    Tendsto (fun s : ℝ => (s:ℂ) • profile k U s n) (𝓝[>] 0) (𝓝 0) ∧
    (∀ l, ∃ B : ℝ, ∀ᶠ s : ℝ in 𝓝[<] 4, ‖profile k U s n l‖ ≤ B) ∧
    Tendsto (fun s => (cR KWXprimeU0.PiCoord).mulVec (profile k U s n)) (𝓝[<] 4) (𝓝 0) := by
  let V := fun p : Point => (weight μ p)⁻¹ • U p
  obtain ⟨B,hB⟩ := hg
  have bv (l : Fin 24) := Input3AllPeriodSeparation.profile_bounded k V hB l
  have cv : ContinuousOn V KWMW272.Slab :=
    ((Input3OneSidedRaw.continuous_weight μ).inv₀ (fun _ hp => (Input3OneSidedAction.weight_pos μ hp).ne')).smul hc
  have top : ∀ᶠ s : ℝ in 𝓝[<] 4, s∈Ioo 2 4 := Ioo_mem_nhdsLT (by norm_num)
  have lo : ∀ᶠ s : ℝ in 𝓝[>] 0, s∈Ioo 0 1 := Ioo_mem_nhdsGT (by norm_num)
  have e (s : ℝ) (hs : s∈Ioo 2 4) : profile k V s n=profile k U s n := by
    funext l
    simpa only [V,rS1_hi hs.1.le,Real.one_rpow,inv_one,Complex.ofReal_one,one_mul] using
      weight_coefficient k μ U s n l
  have vt : TraceBC V := by
    intro x
    rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0:ℝ)<4)]
    have H := ht x
    rw [nhdsWithin_Ioo_eq_nhdsLT (by norm_num : (0:ℝ)<4)] at H
    apply H.congr'
    filter_upwards [top] with s hs
    simp only [V,weight,atHeight_y,rS1_hi hs.1.le,Real.one_rpow,inv_one,one_smul]
  refine ⟨?_,?_,(Input3AllPeriodSeparation.profile_top k V cv hB vt n).congr'
    (top.mono fun s hs => congrArg _ (e s hs))⟩
  · apply tendsto_pi_nhds.mpr
    intro l
    obtain ⟨D,hd⟩ := bv l
    have hpow : 0<μ+1 := by linarith
    have HP : Continuous (fun s : ℝ => s^(μ+1)) := continuous_id.rpow_const (fun _ => Or.inr hpow.le)
    have hp : Tendsto (fun s : ℝ => (s^(μ+1):ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hpow.ne'] using (HP.continuousAt (x:=0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))
    have hz := Complex.continuous_ofReal.continuousAt.tendsto.comp hp
    have hz' : Tendsto (fun s : ℝ => ((s^(μ+1):ℝ):ℂ)) (𝓝[>] 0) (𝓝 0) := by simpa using hz
    apply (hz'.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le
      (lo.mono fun s hs => hd s ⟨hs.1,by linarith [hs.2]⟩ n))).congr'
    filter_upwards [lo] with s hs
    change ((s^(μ+1):ℝ):ℂ)*profile k V s n l = (s:ℂ)*profile k U s n l
    rw [show profile k V s n l = _ from weight_coefficient k μ U s n l,rS1_lo hs.2.le,
      Real.rpow_add hs.1,Real.rpow_one]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hs.1 μ).ne']
    ring
  · intro l
    obtain ⟨D,hd⟩ := bv l
    exact ⟨D,top.mono fun s hs => by rw [← e s hs]; exact hd s ⟨by linarith [hs.1],hs.2⟩ n⟩

end Input3WeightedUniqueness
