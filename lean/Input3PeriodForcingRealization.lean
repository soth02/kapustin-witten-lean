import Input3PeriodEnergy
import Input3AllPeriodStateRealization
open Set KWTargetPerturbation KWMW268 KWMW272 KWFmu370 KWFmu387 KWGraph545
set_option autoImplicit false
noncomputable section
namespace Input3Period

/-- Descend an actual continuous periodic forcing from its corrected chart estimates. -/
theorem forcing_of_field {k : ℕ} (f : Point → St) (hf : ContinuousOn f Slab)
    (hp : PeriodicInterior k f) {C : ℝ} (hC : 0≤C)
    (hF : RhoBound k C (fun p => p 3 • f p)) :
    ∃! q : F k, EqOn (Fchart k q) f (Q0box k) := by
  let g := Input3AllPeriodRealization.raw k f
  have he : EqOn (TV k St g) f (Q0box k) := Input3AllPeriodRealization.T_raw k f
  obtain ⟨L,hL,hlip⟩ := KWX4Membership365.ratio_lipschitz
  have hb := Input3AllPeriodRealization.ratio_multiplier hC hL hlip hF
  have hg : g∈FmuSub k St (1/3) 0 := by
    refine ⟨C*(1+4*L),mul_nonneg hC (by linarith),C0Bound_congr ?_ hb⟩
    intro p hh
    change KWX4Membership365.ratio (p 3) • (p 3 • f p) = (rS (p 3))^(-(0-1):ℝ) • TV k St g p
    rw [he hh,smul_smul]
    norm_num [KWX4Membership365.ratio,hh.2.1.ne']
  let q := mkQ' k St (1/3) 0 ⟨g,hg⟩
  have hq : EqOn (TVq k St (1/3) 0 q) f (Q0box k) := by
    intro p hh;dsimp only [q];rw [TVq_mk];exact he hh
  let a : Fper540 k 0 := ⟨q, f,hf,hp,hq.symm⟩
  let b : F k := ⟨a, f,hf,hp,hq.symm,C,hC,hF⟩
  refine ⟨b,hq,?_⟩
  intro z ez
  apply Subtype.ext
  apply Subtype.ext
  exact Input3AllPeriodSeparation.fmu_eq_of_chart (ez.trans hq.symm)

theorem RhoBound_constant (k : ℕ) (w : St) : RhoBound k ‖w‖ (fun _ => w) := by
  refine ⟨fun _ _ => le_rfl,?_⟩
  intro p hp q _ _
  rw [sub_self,norm_zero]
  exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (div_nonneg dist_nonneg hp.2.1.le) _)

/-- At every period the genuinely singular height profile w/y is admitted. -/
theorem lower_pole (k : ℕ) (w : St) : ∃! q : F k, EqOn (Fchart k q) (fun p => (p 3)⁻¹ • w) (Q0box k) := by
  apply forcing_of_field _ (KWFprime257.fw_cont w)
  · intro p hp i
    have e : (p 3+(Pi.single i.castSucc (2*a k):Point) 3)=p 3 := by
      have hn : (3:Fin 4)≠i.castSucc := (Fin.castSucc_lt_last i).ne'
      rw [Pi.single_eq_of_ne hn _,add_zero]
    change (p 3+_)⁻¹ • w=(p 3)⁻¹ • w;rw [e]
  · exact norm_nonneg w
  · apply RhoBound_congr _ (RhoBound_constant k w)
    intro p hp
    change w=p 3 • (p 3)⁻¹ • w
    rw [smul_smul,mul_inv_cancel₀ hp.2.1.ne',one_smul]

end Input3Period
