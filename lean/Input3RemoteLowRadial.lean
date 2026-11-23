import Input3RemoteRadialJets
open Set Filter GmOffDiagSym159 Input3EulerColumns Input3CollarBlocks
open scoped Topology ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

theorem JetBound.congr {f g : ℝ→ℝ} {r A : ℝ} (h : JetBound f r A) (e : g=ᶠ[nhds r] f) :
    JetBound g r A := ⟨h.1.congr_of_eventuallyEq e,fun m hm => (e.iteratedDeriv_eq m).symm ▸ h.2 m hm⟩

theorem quotient_jet (a : ℕ) (ha : a=1 ∨ a=2) :
    ∃ C : ℝ, 0<C ∧ ∀ {r : ℝ}, 1≤r → JetBound (qa a) r C := by
  obtain ⟨A,hA,H⟩ := GmOffDiagUpperCoefficientSixJet169.upper_coefficient_sixjet169
  refine ⟨720*A,by positivity,?_⟩
  intro r hr
  have h0 : 0<r := by linarith
  refine ⟨(H a ha).1 r hr,fun m hm => ?_⟩
  have h := (H a ha).2 m hm r hr
  have hpow : r^m≤720*Real.exp r := by
    apply (pow_le_pow_right₀ hr hm).trans
    have hT := Real.pow_div_factorial_le_exp r h0.le 6
    norm_num [Nat.factorial] at hT
    linarith
  have ex : Real.exp r*Real.exp (-8*r)≤1 := by rw [←Real.exp_add];apply Real.exp_le_one_iff.mpr;linarith
  apply (mul_le_mul hpow h (abs_nonneg _) (by positivity)).trans
  linarith only [mul_le_mul_of_nonneg_left ex (by positivity : 0≤720*A)]

noncomputable def central (p q : Bool) (a : ℕ) (x z : ℝ) : ℝ :=
  (z/x)^a*(vzero p a*rzero q a)

theorem low (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) :
    ∃ C : ℝ, 0<C ∧ ∀ {x z r : ℝ}, 0<z → z≤x → 1≤r → x*r≤1 →
      JetBound (fun t => F p q a x z t-central p q a x z) r (C*(z*r)) := by
  obtain ⟨A,hA,aJ⟩ := compact_jet (vn p a) (smooth_norm p a ha).2
  obtain ⟨B,hB,bJ⟩ := compact_jet (rn q a) (smooth_norm q a ha).1
  obtain ⟨D,hD,dJ⟩ := compact_jet (rn p a) (smooth_norm p a ha).1
  obtain ⟨P,hP,pJ⟩ := compact_jet (fun u : ℝ => u^(2*a)) (contDiff_id.pow _)
  obtain ⟨Q,hQ,qJ⟩ := quotient_jet a ha
  let E := 64*A*B+|vzero p a| * B+64^3*P*D*Q*B
  have hE : 0<E := by dsimp [E];positivity
  refine ⟨E,hE,?_⟩
  intro x z r hz hzx hr hxr
  have hx := hz.trans_le hzx
  have hr0 : 0<r := by linarith
  have hzr := (mul_le_mul_of_nonneg_right hzx hr0.le).trans hxr
  have ha1 : 0<2*a := by rcases ha with rfl|rfl <;> decide
  let A' := fun t => vn p a (x*t)
  let B' := fun t => rn q a (z*t)
  let D' := fun t => rn p a (x*t)
  let P' := fun t => (x*t)^(2*a)
  have hAA : JetBound (fun t => A' t-vzero p a) r (A*(x*r)) := by
    simpa only [A',vn,Function.update_self] using (aJ hx.le hr0 hxr).2
  have hBB : JetBound B' r B := (bJ hz.le hr0 hzr).1
  have hBC : JetBound (fun t => B' t-rzero q a) r (B*(x*r)) := by
    have H := (bJ hz.le hr0 hzr).2
    simp only [rn,Function.update_self] at H
    exact H.mono (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hzx hr0.le) hB.le)
  have hDD : JetBound D' r D := (dJ hx.le hr0 hxr).1
  have hPP : JetBound P' r (P*(x*r)) := by simpa only [zero_pow ha1.ne',sub_zero] using (pJ hx.le hr0 hxr).2
  have hQQ := qJ hr
  let t0 := z/x
  have ht : 0<t0 := div_pos hz hx
  have ht' : t0≤1 := (div_le_one hx).2 hzx
  have hpow : t0^a≤t0 := by rcases ha with rfl|rfl; simp; rw [pow_two];exact mul_le_of_le_one_left ht.le ht'
  have h1 := hAA.mul hBB hr0.le (by positivity) hB.le
  have h2 := hBC.const_mul (vzero p a)
  have h3 := (((hPP.mul hDD hr0.le (by positivity) hD.le).mul hQQ hr0.le (by positivity) hQ.le).mul hBB hr0.le (by positivity) hB.le)
  have base := ((h1.add h2 hr0.le).sub h3 hr0.le).const_mul (t0^a)
  apply (base.mono (B:=E*(z*r)) ?_).congr
  · filter_upwards [Ioi_mem_nhds hr0] with t ht'
    change 0<t at ht'
    have hx' : x*t≠0 := (mul_pos hx ht').ne'
    have hz' : z*t≠0 := (mul_pos hz ht').ne'
    dsimp only [F,central,A',B',D',P',t0,vn,rn]
    rw [Function.update_of_ne hx',Function.update_of_ne hz',Function.update_of_ne hx',mul_comm t x,mul_comm t z]
    rcases ha with rfl|rfl <;> norm_num <;> field_simp [hx.ne',hz.ne',ht'.ne'] <;> ring
  · rw [abs_of_nonneg (pow_nonneg ht.le _)]
    have eq : t0*x=z := div_mul_cancel₀ z hx.ne'
    calc _ = t0^a*(E*(x*r)) := by dsimp only [E];ring
         _ ≤ t0*(E*(x*r)) := mul_le_mul_of_nonneg_right hpow (mul_nonneg hE.le (mul_pos hx hr0).le)
         _ = E*(z*r) := by rw [←eq];ring

end Input3RemoteFloor
