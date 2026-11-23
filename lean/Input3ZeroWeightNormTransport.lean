import Input3OriginalSlotBounds
import FoldLimit261

open KWTargetPerturbation KWMW268 KWFmu370 KWFprime255 KWFprime257 KWFprimeLimit261
open KWXprimeU1 KWHmu396 MWLitXprimeUniformSlotLimit755
set_option autoImplicit false
noncomputable section
namespace Input3NormTransport

theorem c0_le {M : ℝ} {F : Point → St} (hM : 0≤M) (h : C0Bound 0 (1/3) M F) :
    c0Norm 0 (1/3) F ≤ 2*M := by
  unfold c0Norm
  linarith only [supQ_le hM h,holQ_le hM h]

theorem value_bound {M : ℝ} {F : Point → St} (h : RhoBound M F) : C0Bound 0 (1/3) M F := by
  refine ⟨h.1,?_⟩
  intro p hp q hq hd
  have hy := hp.2.1
  have hr := rS_pos hp.2.1 hp.2.2
  have hle := rS_le_self hy.le
  have hbase := h.2 p hp q hq (hd.trans (by linarith))
  have hM := (norm_nonneg _).trans (h.1 p hp)
  exact hbase.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg dist_nonneg hy.le)
    (div_le_div_of_nonneg_left dist_nonneg hr hle) (by norm_num)) hM)

theorem chart_derivative (U : Point → St) (i : Fin 4) {p : Point} (hp : p ∈ Q0box 0) :
    rS (p 3) • fderiv ℝ U p (Pi.single i 1) = psi (p 3) • RhoD U i p := by
  rw [← rS_div_eq_psi hp.2.1,RhoD,smul_smul]
  field_simp [hp.2.1.ne']

/-- At weight zero the original five-field Nx controls the original hq norm,
including the lid transition and the two distinct ordered pair tests. -/
theorem hq_of_Nx : ∃ C : ℝ, 0<C ∧ ∀ x : Xprime, hq 0 0 x.val ≤ C*‖x‖ := by
  obtain ⟨L,hL,hLip⟩ := psi_lip
  let C := 2 + 8*(1+4*L)
  refine ⟨C,by dsimp [C]; linarith,?_⟩
  intro x
  let M := ‖x‖
  let U := Tq 0 0 x.val
  have hM : 0≤M := norm_nonneg _
  have hU : RhoBound M U := Input3FiniteForcing.slot_bound x M le_rfl 0
  let D := M*(1+4*L)
  have hD : 0≤D := by dsimp [D]; positivity
  have row (i : Fin 4) : c0Norm 0 (1/3) (fun p => rS (p 3) • fderiv ℝ U p (Pi.single i 1)) ≤ 2*D := by
    have hR : RhoBound M (RhoD U i) := Input3FiniteForcing.slot_bound x M le_rfl i.succ
    obtain ⟨hv,hh⟩ := Fold hM hL hLip hR
    apply c0_le hD
    constructor
    · intro p hp; dsimp only; rw [chart_derivative U i hp]; exact hv p hp
    · intro p hp q hq hd; dsimp only; rw [chart_derivative U i hp,chart_derivative U i hq]; exact hh p hp q hq hd
  have hs := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 4))) (fun i _ => row i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hs
  unfold hq
  simp only [neg_zero,Real.rpow_zero,one_smul]
  change c0Norm 0 (1/3) U+(∑ i : Fin 4, c0Norm 0 (1/3) (fun p => rS (p 3) • fderiv ℝ U p (Pi.single i 1))) ≤ C*M
  dsimp only [C,D] at *
  nlinarith only [c0_le hM (value_bound hU),hs]

end Input3NormTransport
