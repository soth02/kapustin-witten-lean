import Input3ZeroChartGeometry

open MeasureTheory Set Filter KWTargetPerturbation KWXprimeU1 MWLitLprimePhysicalLinearMap772
open MWLitCpackElaboration1201 Input3ZeroProfile GmOffDiagSym159
open scoped Topology Interval Matrix
set_option autoImplicit false
noncomputable section
namespace Input3ImageData

def forcing (F : Point → KWFmu370.St) : ℝ → V :=
  (Ioo (0:ℝ) 4).indicator (fun s => cf (weighted F (axis s)))

theorem force_at {F : Point → KWFmu370.St} {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 4) :
    forcing F s = cf (weighted F (axis s)) := indicator_of_mem hs _

theorem force_meas {F : Point → KWFmu370.St} (hc : ContinuousOn F KWMW272.Slab) :
    Measurable (forcing F) := by
  have h := hc.comp axis.continuous.continuousOn (fun _ hs => Q_sub_slab (axis_Q hs))
  have h' : ContinuousOn (fun s => cf (weighted F (axis s))) (Ioo (0:ℝ) 4) := by
    simp only [weighted,axis_height]
    exact cf.continuous.comp_continuousOn (Cpack1201.continuous.comp_continuousOn (continuousOn_id.smul h))
  classical
  have hm := h'.measurable_piecewise (continuousOn_const (c := (0:V))) measurableSet_Ioo
  convert hm using 1
  funext s
  by_cases hs : s ∈ Ioo (0:ℝ) 4 <;> simp [forcing,hs,Set.piecewise]

variable {u : Xprime} {F : Point → KWFmu370.St}

abbrev ImageEq (F : Point → KWFmu370.St) (u : Xprime) := EqOn F
  (KWFmu387.TVq 0 KWFmu370.St (1/3) 0 (MWLitLprimeCLM775.LprimeLin u).val.val) (KWMW268.Q0box 0)

theorem forcing_bounded (he : ImageEq F u) : ∃ M : ℝ, ∀ s ∈ Ioo (0:ℝ) 4, ‖forcing F s‖ ≤ M := by
  obtain ⟨C,_,hr⟩ := lphysWeighted_rho u
  refine ⟨‖cf.comp Cpack1201‖*C,fun s hs => ?_⟩
  have hp := axis_Q hs
  have h : F (axis s) = lphysField u (axis s) := (he hp).trans (lphys_chart u _ hp)
  rw [force_at hs,weighted,h,smul_lphysField_eq_weighted u hp]
  exact ((cf.comp Cpack1201).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hr.1 _ hp) (norm_nonneg _))

theorem profile_bounded (u : Xprime) :
    ∃ N : ℝ, ∀ s ∈ Ioo (0:ℝ) 4, ‖cf (profile u s)‖ ≤ N := by
  obtain ⟨C,_,h,_⟩ := KWXprimeCore292.rho_val u
  exact ⟨‖cf‖*C,fun s hs => (cf.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (h.1 _ (axis_Q hs)) (norm_nonneg _))⟩

theorem force_profile (honly : HeightOnly u) (he : ImageEq F u) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    cf (weighted F p) = p 3 • cf (deriv (profile u) (p 3)) - Ac *ᵥ cf (profile u (p 3)) := by
  have eq := image u he hp
  change cf (weighted F p) = cf (RhoD (chart u) 3 p) - Ac *ᵥ cf (chart u p) +
    ∑ j : Fin 3, Jc j *ᵥ cf (RhoD (chart u) j.castSucc p) at eq
  rw [eq,honly p hp]
  have hj (j : Fin 3) : j.castSucc ≠ (3:Fin 4) := Fin.castSucc_ne_last j
  simp [slot u honly hp,hj,profile]

theorem force_pure (honly : HeightOnly u) (he : ImageEq F u) {p : Point} (hp : p ∈ KWMW268.Q0box 0) :
    cf (weighted F p) = forcing F (p 3) := by
  rw [force_at hp.2,force_profile honly he hp,force_profile honly he (axis_Q hp.2),axis_height]

theorem actual_ode (honly : HeightOnly u) (he : ImageEq F u) {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 4) :
    HasDerivAt (fun t => cf (profile u t)) ((s:ℂ)⁻¹ • (forcing F s + Ac *ᵥ cf (profile u s))) s := by
  have hd := cf.hasFDerivAt.comp_hasDerivAt s (profile_deriv u hs).differentiableAt.hasDerivAt
  have eq := force_profile honly he (axis_Q hs)
  rw [axis_height] at eq
  rw [force_at hs,eq,sub_add_cancel]
  convert hd using 1
  funext k
  simp only [Pi.smul_apply,Complex.real_smul,smul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hs.1.ne'),one_mul]

/-- The corrected finite source action selects all five original Nx slots of an
actual height-only Xprime field at every evaluation point in the original cell. -/
theorem modal_image (honly : HeightOnly u) (hF : ContinuousOn F KWMW272.Slab) (he : ImageEq F u)
    {p : Point} (hp : p ∈ KWMW268.Q0box 0) (i : Fin 5) (k : Fin 24) :
    IntervalIntegrable (fun s => symbolAction i (p 3) (forcing F) s k) volume 0 4 ∧
    (if i=4 then cf (weighted F p) k else 0) +
      (∫ s in (0:ℝ)..4, symbolAction i (p 3) (forcing F) s k) =
      cf (Fin.cases (chart u p) (fun j => RhoD (chart u) j p) i) k := by
  have h := all_rows (fun s => cf (profile u s)) (forcing F) (force_meas hF) (forcing_bounded he)
    (profile_bounded u) (fun _ hs => actual_ode honly he hs) (trace u) hp.2.1 hp.2.2 i k
  refine ⟨h.1,?_⟩
  rw [force_pure honly he hp,h.2]
  have hd := cf.hasFDerivAt.comp_hasDerivAt (p 3) (profile_deriv u hp.2).differentiableAt.hasDerivAt
  change HasDerivAt (fun s => cf (profile u s)) (cf (deriv (profile u) (p 3))) (p 3) at hd
  rw [hd.deriv]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [honly p hp,profile]
  · rw [Fin.cases_succ,slot u honly hp j]
    have e : j.succ = (4:Fin 5) ↔ j = (3:Fin 4) := by change j.succ = (3:Fin 4).succ ↔ _; exact Fin.succ_inj
    by_cases h : j=3 <;> simp [e,h]

end Input3ImageData
