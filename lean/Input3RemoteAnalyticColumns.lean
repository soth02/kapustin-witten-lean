import Mathlib.Analysis.Analytic.IsolatedZeros
import Input3LowDecaying
open Set Filter GmOffDiagSym159 Input3CollarBlocks Input3LowTaylor
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

/-- A finite right trace of a quotient of an analytic function by a power of
the coordinate gives the appropriate smooth filling at the origin. -/
theorem analytic_fill {f h : ℝ → ℝ} {c : ℝ} (n : ℕ) (han : AnalyticAt ℝ h 0)
    (he : ∀ x : ℝ, x≠0 → h x=x^n*f x)
    (hl : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds c)) : AnalyticAt ℝ (Function.update f 0 c) 0 := by
  let R := nhdsWithin 0 (Ioi (0:ℝ))
  have sub : R≤nhds 0 := nhdsWithin_le_nhds
  have pos : ∀ᶠ x in R, 0<x := self_mem_nhdsWithin
  have close (g : ℝ → ℝ) (hg : AnalyticAt ℝ g 0) (eg : ∀ᶠ x in nhds 0, x≠0 → g x=f x) :
      AnalyticAt ℝ (Function.update f 0 c) 0 := by
    have eq : g 0=c := tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left sub) (hl.congr' (by
      filter_upwards [eg.filter_mono sub,pos] with x hx hpos using (hx hpos.ne').symm))
    apply hg.congr
    filter_upwards [eg] with x hx
    by_cases h : x=0
    · subst x;simpa using eq
    · rw [Function.update_of_ne h];exact hx h
  by_cases hz : ∀ᶠ x in nhds 0, h x=0
  · apply close (fun _ => 0) analyticAt_const
    filter_upwards [hz] with x hh hx
    rw [he x hx] at hh
    exact ((mul_eq_zero.mp hh).resolve_left (pow_ne_zero _ hx)).symm
  obtain ⟨m,g,hg,hpos,hrep⟩ := han.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hz
  simp only [sub_zero,smul_eq_mul] at hrep
  have hle : n≤m := by
    by_contra! hlt
    have e : ∀ᶠ x in R, g x=x^(n-m)*f x := by
      filter_upwards [hrep.filter_mono sub,pos] with x hx hxp
      rw [he x hxp.ne',show n=m+(n-m) by omega,pow_add,mul_assoc] at hx
      exact (mul_left_cancel₀ (pow_ne_zero _ hxp.ne') hx).symm
    have H := (tendsto_id.mono_left sub).pow (n-m) |>.mul hl
    have eq := tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left sub) (H.congr' (e.mono fun x hx => hx.symm))
    exact hpos (by simpa [zero_pow (show n-m≠0 by omega)] using eq)
  apply close (fun x => x^(m-n)*g x) ((analyticAt_id.pow _).mul hg)
  filter_upwards [hrep] with x hx hne
  rw [he x hne,show m=n+(m-n) by omega,pow_add,mul_assoc] at hx
  exact (mul_left_cancel₀ (pow_ne_zero _ hne) hx).symm

theorem right_limit {f : ℝ → ℝ} {c B : ℝ}
    (h : ∀ x : ℝ, 0<x → x≤1 → |f x-c|≤B*x) : Tendsto f (nhdsWithin 0 (Ioi 0)) (nhds c) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have e := (tendsto_const_nhds (x:=B)).mul (tendsto_id.mono_left (nhdsWithin_le_nhds (s:=Ioi 0) (a:=(0:ℝ))))
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ (by simpa using e)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with x hx hx'
  exact h x hx hx'.le

noncomputable def rzero (b : Bool) (a : ℕ) : ℝ := if b then (m a)⁻¹ else 0
noncomputable def vzero (b : Bool) (a : ℕ) : ℝ := if b then 0 else -m a
noncomputable def rn (b : Bool) (a : ℕ) : ℝ→ℝ := Function.update (fun v => R b a v/v^a) 0 (rzero b a)
noncomputable def vn (b : Bool) (a : ℕ) : ℝ→ℝ := Function.update (fun v => V b a v*v^a) 0 (vzero b a)

theorem rtrace (b : Bool) (a : ℕ) (ha : a=1 ∨ a=2) :
    Tendsto (fun v => R b a v/v^a) (nhdsWithin 0 (Ioi 0)) (nhds (rzero b a)) := by
  apply right_limit (B:=Real.exp 1)
  intro x h0 h1
  obtain ⟨hp,hm⟩ := regular_normalized a ha x h0 h1
  cases b
  · change |Rm a x/x^a-0|≤_
    rw [sub_zero,abs_div,abs_of_pos (pow_pos h0 _),div_le_iff₀ (pow_pos h0 _)]
    simpa only [pow_succ,mul_assoc,mul_comm,mul_left_comm] using hm
  · exact hp

theorem vtrace (b : Bool) (a : ℕ) (ha : a=1 ∨ a=2) :
    Tendsto (fun v => V b a v*v^a) (nhdsWithin 0 (Ioi 0)) (nhds (vzero b a)) := by
  apply right_limit (B:=7)
  intro x h0 h1
  obtain ⟨hp,hm⟩ := Input3LowDecaying.scaled a ha x h0 h1
  cases b
  · simpa only [V,vzero,Bool.false_eq_true,if_false,sub_neg_eq_add] using hm
  · change |Vp a x*x^a-0|≤_
    rw [sub_zero]
    linarith

theorem hsinh (x : ℝ) : AnalyticAt ℝ Real.sinh x := by
  change AnalyticAt ℝ (fun t => Real.sinh t) x
  simp_rw [Real.sinh_eq]
  fun_prop (disch := norm_num)

theorem hcosh (x : ℝ) : AnalyticAt ℝ Real.cosh x := by
  change AnalyticAt ℝ (fun t => Real.cosh t) x
  simp_rw [Real.cosh_eq]
  fun_prop (disch := norm_num)

noncomputable def rnum (b : Bool) (a : ℕ) (t : ℝ) : ℝ :=
  if a=1 then
    (if b then t^3*Real.sinh t else t^3*Real.cosh t-t^2*Real.sinh t)
  else (if b then t^2*Real.cosh t-t*Real.sinh t else t^2*Real.sinh t-3*t*Real.cosh t+3*Real.sinh t)

noncomputable def vnum (b : Bool) (a : ℕ) (t : ℝ) : ℝ :=
  (if a=1 then (if b then t else -(t+1))
   else (if b then t^2+t else -(t^2+3*t+3)))*Real.exp (-t)

theorem smooth_norm (b : Bool) (a : ℕ) (ha : a=1 ∨ a=2) :
    ContDiff ℝ ∞ (rn b a) ∧ ContDiff ℝ ∞ (vn b a) := by
  have hR (x : ℝ) (hx : x≠0) : rnum b a x=x^4*(R b a x/x^a) := by
    rcases ha with rfl|rfl <;> cases b <;> simp [rnum,R,Rp,Rm,Bool.false_eq_true] 
    all_goals (try field_simp [hx]); ring
  have hV (x : ℝ) (hx : x≠0) : vnum b a x=V b a x*x^a := by
    rcases ha with rfl|rfl <;> cases b <;> simp [vnum,V,Vp,Vm,Bool.false_eq_true] 
    all_goals (try field_simp [hx]) <;> ring
  have hRs (x : ℝ) : AnalyticAt ℝ (rnum b a) x := by
    have hS := hsinh x
    have hC := hcosh x
    change AnalyticAt ℝ (fun t => rnum b a t) x
    rcases ha with rfl|rfl <;> cases b <;> simp [rnum] <;> fun_prop
  have hVs (x : ℝ) : AnalyticAt ℝ (vnum b a) x := by
    change AnalyticAt ℝ (fun t => vnum b a t) x
    rcases ha with rfl|rfl <;> cases b <;> simp [vnum] <;> fun_prop
  have strip {f : ℝ → ℝ} {c : ℝ} (h₀ : AnalyticAt ℝ (Function.update f 0 c) 0)
      (h : ∀ x : ℝ, x≠0 → AnalyticAt ℝ f x) : ContDiff ℝ ∞ (Function.update f 0 c) := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x=0
    · subst x;exact h₀.contDiffAt
    · apply ((h x hx).contDiffAt).congr_of_eventuallyEq
      filter_upwards [isOpen_ne.mem_nhds hx] with z hz
      exact Function.update_of_ne hz _ _
  constructor
  · apply strip (analytic_fill 4 (hRs 0) hR (rtrace b a ha))
    intro x hx
    apply ((hRs x).div (analyticAt_id.pow 4) (pow_ne_zero _ hx)).congr
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    change rnum b a y/y^4=R b a y/y^a
    rw [hR y hy];field_simp;ring
  · apply strip (analytic_fill 0 (hVs 0) (fun x hx => by simpa using hV x hx) (vtrace b a ha))
    intro x hx
    apply (hVs x).congr
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy using hV y hy

end Input3RemoteFloor
