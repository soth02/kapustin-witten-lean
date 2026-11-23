import Join443
import HordSameMapAlgebra869
open Set KWTargetPerturbation KWA3OrdinaryParametrix KWMW268 KWMW272 KWHremLocal363
open scoped ContDiff
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFlag

/-- A fixed admissible scalar choice in the existential 443 join. -/
noncomputable def flatten (t : ℝ) : ℝ := Real.smoothTransition (2*t)
theorem flatten_zero : flatten 0=0 := by simp [flatten]
theorem flatten_one {t : ℝ} (h : 1/2≤t) : flatten t=1 := Real.smoothTransition.one_of_one_le (by linarith)
theorem flatten_smooth : ContDiff ℝ ∞ flatten := Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

/-- The periodic raw source vanishes on a uniform open slab neighborhood of
the given patch. The radius may depend on the source and the patch. -/
def Vanishes (k : ℕ) (Ω : Set Point) (s : MSource k) : Prop :=
  ∃ δ : ℝ, 0<δ ∧ ∀ p∈Ω, ∀ q∈Slab, dist q p<δ → lift k s q=0

noncomputable def away (k : ℕ) (Ω : Set Point) : Submodule ℝ (MSource k) where
  carrier := {s | Vanishes k Ω s}
  zero_mem' := ⟨1,by norm_num,fun _ _ q hq _ => by rw [lift,dif_pos (show q 3∈Icc (0:ℝ) 4 from ⟨hq.1.le,hq.2.le⟩)];rfl⟩
  add_mem' := by
    rintro s t ⟨r,hr,h⟩ ⟨v,hv,i⟩
    refine ⟨min r v,lt_min hr hv,fun p hp q hq hd => ?_⟩
    have hs := h p hp q hq (hd.trans_le (min_le_left ..))
    have ht := i p hp q hq (hd.trans_le (min_le_right ..))
    simp only [lift,dif_pos (show q 3∈Icc (0:ℝ) 4 from ⟨hq.1.le,hq.2.le⟩),Pi.add_apply] at hs ht ⊢
    rw [hs,ht,add_zero]
  smul_mem' := by
    rintro c s ⟨r,hr,h⟩
    refine ⟨r,hr,fun p hp q hq hd => ?_⟩
    have hs := h p hp q hq hd
    simp only [lift,dif_pos (show q 3∈Icc (0:ℝ) 4 from ⟨hq.1.le,hq.2.le⟩),Pi.smul_apply] at hs ⊢
    rw [hs,smul_zero]

theorem away_mono {Ω U : Set Point} (k : ℕ) (h : U⊆Ω) : away k Ω ≤ away k U := by
  rintro s ⟨r,hr,H⟩
  exact ⟨r,hr,fun p hp => H p (h hp)⟩

theorem flags (k : ℕ) (Ω : ℕ → Set Point) (h : ∀ n, Ω (n+1) ⊆ Ω n) :
    Monotone (fun n => away k (Ω (n+1))) := monotone_nat_of_le_succ fun n => away_mono k (h (n+1))

/-- Every actual source on the remote side belongs to its vanishing subspace.
The cutoff equals one on an entire uniform neighborhood for this fixed smooth
choice of scalar multiplier, including near the floor and near horizontal cuts. -/
theorem remote_away {k : ℕ} {Ω : ℕ → Set Point} {Qstar : Set KWTargetApproximation.BoundaryPoint}
    (c : (n : ℕ) → KWA3OrdinaryStep.OrdinaryCutoff (Ω n) (Ω (n+1)) (1/3))
    (n : ℕ) (hc : CutoffP3 Qstar (c n).chi) (hb : Ω n⊆Q0box k)
    (χ : Point → ℝ) (f : Source) :
    extS268 k (KWReal196.cutR halfSpace χ (fun p => KWSplit310.remCut (fun j x => flatten ((c j).chi x)) n p • f p))
      ∈ away k (Ω (n+1)) := by
  classical
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc.2.1 hc.1 (by simp)
  let δ := (1/2)/((L:ℝ)+1)
  have hd : 0<(L:ℝ)+1 := by positivity
  refine ⟨δ,div_pos (by norm_num) hd,?_⟩
  intro p hp q hq hdq
  have h1 : (L:ℝ)*dist q p<1/2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (show (L:ℝ)≤(L:ℝ)+1 by linarith) dist_nonneg)
    rw [mul_comm];exact (lt_div_iff₀ hd).mp hdq
  have hval := hL.dist_le_mul q p
  rw [(c n).equals_one p hp,Real.dist_eq] at hval
  have hcq : 1/2≤(c n).chi q := by linarith [(abs_le.mp hval).1]
  have hmem : q∈Ω n := by
    by_contra ho
    have he := (c n).supported q hq.1 ho
    linarith
  have hbox := hb hmem
  have hy := Q0box_y hbox
  rw [lift,dif_pos hy]
  change (if chart k (proj k q hy) ∈halfSpace then (1:ℝ) •
    KWReal196.cutR halfSpace χ (fun p => KWSplit310.remCut (fun j x => flatten ((c j).chi x)) n p • f p) (chart k (proj k q hy)) else 0)=0
  rw [KWMW268N.chart_proj k hbox,if_pos (show q∈halfSpace from hq.1),one_smul,KWReal196.cutR_apply halfSpace χ _ q (show q∈halfSpace from hq.1)]
  change χ q • ((1 - flatten ((c n).chi q)) • f q)=0
  rw [flatten_one hcq,sub_self,zero_smul,smul_zero]

end Input3RemoteFlag
