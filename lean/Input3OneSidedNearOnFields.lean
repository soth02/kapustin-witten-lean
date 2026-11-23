import Input3OneSidedNearIdentity
import Input3NearEstimatesComplete
import Input3N2Cancellation
open MWLitSmoothCutoffAdmissibility1197 KWTargetPerturbation KWFprime255 KWOneSided419
open Input3PhysicalKernel Input3Shell MeasureTheory Set
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedAction

theorem near_centered_norm {μ : ℝ} (hm : -1≤μ) (hm' : μ≤1) {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (H : Point → KWFmu370.St), ContinuousOn H KWMW272.Slab →
    KWGraph545.PeriodicInterior 0 H → ChartBdd H →
    ChartBdd (centeredPart (near ζ i) μ H) ∧ NN (centeredPart (near ζ i) μ H)≤C*NN H := by
  obtain ⟨A,hA⟩ := Input3NearSlope.complete hζ
  have hC := Input3N2.cancellation hζ (Input3N2.size_of_near hA)
  let C := Input3N2.constant A
  obtain ⟨D,hD,HD⟩ := freeze_norm μ
  obtain ⟨L,hL,HL⟩ := Input3OneSidedFar.relative_change
  let V := 384*A*D
  let W := (2048*A+4*C)*D+2*L*V
  have hA0 := hA.1
  have hC0 : 0≤C := hC.1
  have hV : 0≤V := by dsimp [V];positivity
  have hW : 0≤W := by dsimp [W];positivity
  refine ⟨1+33*V+2*W,by positivity,?_⟩
  intro i H hc hPer hb
  have hN := (bounds hb).1
  have frozen_value (p : Point) (hp : p∈KWMW268.Q0box 0) (P : Point) (hP : P∈KWMW268.Q0box 0) :
      ‖part (near ζ i) (freeze μ (p 3) H) P‖≤V*NN H := by
    have hf := HD _ hp.2.1 hp.2.2.le _ hb
    exact ((near_value hζ hA i (freeze_cont hp.2.1 hc) (freeze_periodic hPer) hf.1 hP).trans
      (mul_le_mul_of_nonneg_left hf.2 (by positivity))).trans_eq (by dsimp [V];ring)
  have base (p : Point) (hp : p∈KWMW268.Q0box 0) :
      centeredPart (near ζ i) μ H p=part (near ζ i) (freeze μ (p 3) H) p := by
    rw [near_part_frozen hζ i H hp.2 hp.2 (by rw [sub_self,abs_zero];linarith [hp.2.1]),factor_self μ hp.2,one_smul]
  have val (p : Point) (hp : p∈KWMW268.Q0box 0) : ‖centeredPart (near ζ i) μ H p‖≤V*NN H := by
    rw [base p hp];exact frozen_value p hp p hp
  have h := chart_transfer (centeredPart (near ζ i) μ H) (v:=V*NN H) (w:=W*NN H)
    (mul_nonneg hV hN) (mul_nonneg hW hN) val (by
    intro p hp P hP _ hδ hs
    let d := rT p P/p 3
    let g := d^(1/3:ℝ)
    have hd : 0<d := div_pos hδ hp.2.1
    have hg : 0≤g := Real.rpow_nonneg hd.le _
    have hd1 : d≤1 := (div_le_one hp.2.1).mpr (by linarith [hp.2.1])
    have hdist := (radius_coords p P).2
    have hh := abs_le.mp hdist
    have hfreeze := HD _ hp.2.1 hp.2.2.le _ hb
    let Z := part (near ζ i) (freeze μ (p 3) H)
    have hz : ‖Z p-Z P‖≤((2048*A+4*C)*D)*NN H*g := by
      have h' := near_close hζ hA hC i (freeze_cont hp.2.1 hc) (freeze_periodic hPer) hfreeze.1 hp hP hδ hs
      exact (h'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfreeze.2 (by positivity)) hg)).trans_eq (by ring)
    have hf : |Input3OneSidedFar.factor μ P p-1|≤2*L*g := by
      have H' := HL μ (P 3) (p 3) hm hm' hP.2.1 hP.2.2.le hp.2.1 hp.2.2.le (by linarith [hh.1,hp.2.1])
      have hy : p 3≤2*P 3 := by linarith [hh.2,hp.2.1]
      have he : |p 3-P 3| / P 3≤2*d := by
        apply (div_le_div_of_nonneg_right hdist hP.2.1.le).trans
        rw [show 2*d=2*rT p P/p 3 by ring]
        exact (div_le_div_iff₀ hP.2.1 hp.2.1).mpr ((mul_le_mul_of_nonneg_left hy hδ.le).trans_eq (by ring))
      exact (H'.trans (mul_le_mul_of_nonneg_left he hL.le)).trans
        ((by ring : L*(2*d)=2*L*d).le.trans (mul_le_mul_of_nonneg_left (Input3OneSidedFar.linear_to_holder hd.le hd1) (by positivity)))
    rw [base p hp,near_part_frozen hζ i H hp.2 hP.2 (by rw [abs_sub_comm];linarith [hp.2.1])]
    let w := Input3OneSidedFar.factor μ P p
    change ‖Z p-w • Z P‖≤_
    have he : Z p-w • Z P=Z p-Z P - (w-1) • Z P := by rw [sub_smul,one_smul];abel
    rw [he]
    apply (norm_sub_le ..).trans
    apply (add_le_add hz ((norm_smul_le (w-1) (Z P)).trans (mul_le_mul hf (frozen_value p hp P hP) (norm_nonneg _) (by positivity)))).trans_eq
    change (2048*A+4*C)*D*(NN H)*g + 2*L*g*(V*NN H)=W*(NN H)*g
    dsimp [W];ring)
  refine ⟨h.1,h.2.trans ?_⟩
  nlinarith only [hN]

end Input3OneSidedAction