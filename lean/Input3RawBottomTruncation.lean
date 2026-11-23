import Input3HeightCutoffMultipliers
open MWLitCpackElaboration1201 KWTargetPerturbation KWOneSided419 KWFprime255 Set Filter
open Input3Shell Input3OneSidedAction
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedRaw

noncomputable def gate (n : ℕ) (y : ℝ) := Real.smoothTransition (((n+1:ℕ):ℝ)*y-1)
noncomputable def cutoff (n : ℕ) (f : Point → KWFmu370.St) (p : Point) := gate n (p 3) • f p

theorem gate_smooth (n : ℕ) : ContDiff ℝ 2 (gate n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

theorem gate_laws : ∃ L : ℝ, 0≤L ∧ ∀ (n : ℕ) {s t : ℝ}, 0<s → 0<t →
    |s-t|≤s/2 → |gate n s-gate n t|≤L*(|s-t|/s) := by
  let g := (Real.smoothTransition : ℝ → ℝ)
  have hc : ContDiff ℝ 2 g := Real.smoothTransition.contDiff
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(-1:ℝ)) (b:=5)).exists_bound_of_continuousOn
    ((hc.continuous_deriv (by norm_num)).continuousOn)
  let K := max B 0
  have hK : 0≤K := le_max_right .. 
  refine ⟨4*K,by positivity,?_⟩
  intro n s t hs ht hst
  let N : ℝ := (n+1:ℕ)
  have hN : 0<N := by dsimp [N];positivity
  obtain ⟨hl,hu⟩ := abs_le.mp hst
  by_cases hz : 4≤N*s
  · have h1 : 1≤N*t-1 := by nlinarith only [hz,mul_le_mul_of_nonneg_left (by linarith : s/2≤t) hN.le]
    change |g (N*s-1)-g (N*t-1)|≤_
    rw [show g (N*s-1)=1 from Real.smoothTransition.one_of_one_le (by linarith),
      show g (N*t-1)=1 from Real.smoothTransition.one_of_one_le h1,sub_self,abs_zero]
    positivity
  have hsmall := (lt_of_not_ge hz).le
  have ht' := mul_le_mul_of_nonneg_left (by linarith : t≤3*s/2) hN.le
  have hsI : N*s-1∈Icc (-1:ℝ) 5 := ⟨by linarith [mul_pos hN hs],by linarith⟩
  have htI : N*t-1∈Icc (-1:ℝ) 5 := ⟨by linarith [mul_pos hN ht],by nlinarith only [hsmall,ht']⟩
  have H : |g (N*s-1)-g (N*t-1)|≤K*|(N*s-1)-(N*t-1)| :=
    (convex_Icc (-1:ℝ) 5).norm_image_sub_le_of_norm_deriv_le
      (fun u _ => hc.differentiable (by norm_num) u) (fun u hu => (hB u hu).trans (le_max_left ..)) htI hsI
  rw [show N*s-1-(N*t-1)=N*(s-t) by ring,abs_mul,abs_of_pos hN] at H
  apply H.trans
  have hbr : N*|s-t| ≤ 4*(|s-t|/s) := by
    rw [←mul_div_assoc]
    apply (le_div_iff₀ hs).mpr
    exact (by ring : N * |s-t| * s = N * s * |s-t|).le.trans (mul_le_mul_of_nonneg_right hsmall (abs_nonneg _))
  exact (mul_le_mul_of_nonneg_left hbr hK).trans_eq (by ring)

theorem gate_evt (s : ℝ) (hs : 0<s) : ∀ᶠ n : ℕ in atTop, gate n s=1 := by
  obtain ⟨m,hm⟩ := exists_nat_ge (2/s)
  filter_upwards [eventually_ge_atTop m] with n hn
  apply Real.smoothTransition.one_of_one_le
  have hle : (m:ℝ)≤((n+1:ℕ):ℝ) := by exact_mod_cast hn.trans (Nat.le_succ n)
  linarith [(div_le_iff₀ hs).mp (hm.trans hle)]

theorem cut_weight_smooth (μ : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (fun y : ℝ => gate n y*(rS1 y)^μ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0<x
  · exact (gate_smooth n).contDiffAt.mul
      ((Real.contDiffAt_rpow_const_of_ne (p:=μ) (rS1_pos hx).ne').comp x rS1_contDiff.contDiffAt)
  · have hn : 0<((n+1:ℕ):ℝ) := by positivity
    have hx' : ((n+1:ℕ):ℝ)*x<1 := by linarith [mul_nonpos_of_nonneg_of_nonpos hn.le (le_of_not_gt hx)]
    have hnear : ∀ᶠ y in nhds x, ((n+1:ℕ):ℝ)*y<1 :=
      (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const hx'
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hnear] with y hy
    rw [gate,Real.smoothTransition.zero_of_nonpos (by linarith),zero_mul]

theorem normalized_cut (μ : ℝ) (n : ℕ) (f : Point → KWFmu370.St) (p : Point) :
    normalized μ (cutoff n f) p=gate n (p 3) • normalized μ f p := by
  unfold normalized cutoff
  rw [smul_comm (p 3) (gate n (p 3)),smul_comm (weight μ p)⁻¹ (gate n (p 3))]

theorem cut_norms {μ : ℝ} {f : Point → KWFmu370.St} (hb : ChartBdd (normalized μ f)) :
    ∃ M : ℝ, ∀ n : ℕ, ChartBdd (normalized μ (cutoff n f)) ∧ NN (normalized μ (cutoff n f))≤M ∧
      ChartBdd (fun p => p 3 • cutoff n f p) := by
  obtain ⟨L,hL,H⟩ := gate_laws
  refine ⟨(2*1+L)*NN (normalized μ f),?_⟩
  intro n
  have ha (s : ℝ) (_ : s∈Ioo (0:ℝ) 4) : |gate n s|≤1 := by
    unfold gate;rw [abs_of_nonneg (Real.smoothTransition.nonneg _)];exact Real.smoothTransition.le_one _
  have h := multiplier (by norm_num : (0:ℝ)≤1) hL ha (fun _ hs _ ht => H n hs.1 ht.1) hb
  have ee : normalized μ (cutoff n f)=(fun p => gate n (p 3) • normalized μ f p) := funext (normalized_cut μ n f)
  refine ⟨ee ▸ h.1,ee ▸ h.2,?_⟩
  let G := fun p : Point => (gate n (p 3)*(rS1 (p 3))^μ) • normalized μ f p
  have hd : ChartBdd G := compact_multiplier (cut_weight_smooth μ n) hb
  have he : EqOn (fun p => p 3 • cutoff n f p) G (KWMW268.Q0box 0) := by
    intro p hp
    change p 3 • (gate n (p 3) • f p)=(gate n (p 3)*weight μ p) • ((weight μ p)⁻¹ • (p 3 • f p))
    rw [←smul_smul,smul_inv_smul₀ (weight_pos μ hp.2).ne',smul_comm]
  exact MWLitLprimeCLM775.bdd_of_rho (bounds hd).1 (KWXprimeU1.RhoBound_congr he.symm (bounds hd).2)

end Input3OneSidedRaw