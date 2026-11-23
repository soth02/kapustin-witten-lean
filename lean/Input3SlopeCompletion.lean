import Input3SlopeMixed
import Input3VerticalFreqBounds
import Input3CutoffNearSlope
import Input3AllAngleNearSize

open KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3N2
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3NearSlope

theorem actual_size : ∃ S : ℝ, 0<S ∧ RawSize S := by
  obtain ⟨S,hS,h⟩ := Input3NearKernelSize.raw_size
  refine ⟨S,hS,?_⟩
  intro i p q hg hs
  have hr : 0<rT p q := lt_of_le_of_ne (Real.sqrt_nonneg _) hg.2.2.symm
  have hS' := h i p q hg.1 hg.2.1 hr (by linarith [hg.1.1])
  rwa [mul_assoc,(scales i hg.1.1 hr).1] at hS'

/-- The true height derivative of the normal row, in the original operator norm. -/
theorem physical_normal_normal {p q : Point} (hp : p∈KWMW272.Slab) (hq : q∈KWMW272.Slab)
    (hne : p 3≠q 3) :
    let D := fun j : Fin 3 => freqOp 0 j p q + freqOp 4 j p q
    HasDerivAt (fun t : ℝ => physical 4 (p+Pi.single 3 t) q)
      (opA.comp ((p 3)⁻¹ • physical 4 p q) -
        ((opJ 0).comp (D 0) + (opJ 1).comp (D 1)+(opJ 2).comp (D 2))) 0 := by
  have hg : Guard p q := ⟨hp,hq,(guard_iff _ _).2 (Or.inr hne)⟩
  exact normal_row_derivative p q 3 (coordinate_derivative _ _ hg 3)
    (physical_mixed 0 hp hq hne) (physical_mixed 1 hp hq hne) (physical_mixed 2 hp hq hne)

noncomputable def multiplierConstant (S B : ℝ) := S+B+2*B+‖opA‖*S+
  2*B*(‖opJ 0‖+‖opJ 1‖+‖opJ 2‖)

private theorem nonneg_constant {S B : ℝ} (hS : 0≤S) (hB : 0≤B) :
    0≤multiplierConstant S B := by dsimp [multiplierConstant];positivity

theorem coord_bound {S B : ℝ} (hS : 0≤S) (hB : 0≤B) (hs : RawSize S)
    {p q : Point} (hg : Guard p q) (hrsmall : rT p q ≤ p 3/16) (hne : p 3≠q 3)
    (horiz : ∀ i j, HasDerivAt (fun t : ℝ => physical i (p+Pi.single j.castSucc t) q) (freqOp i j p q) 0)
    (hm : ∀ i j, ‖freqOp i j p q‖ ≤ B*(p 3)*((rT p q)⁻¹)^5)
    (i : Fin 5) (j : Fin 4) :
    DifferentiableAt ℝ (fun t : ℝ => physical i (Function.update p j t) q) (p j) ∧
    ‖deriv (fun t : ℝ => physical i (Function.update p j t) q) (p j)‖ ≤
      multiplierConstant S B*slopeWeight i (p 3) (rT p q) := by
  let C := multiplierConstant S B
  let W := p 3*((rT p q)⁻¹)^5
  have hy := hg.1.1
  have hr : 0<rT p q := lt_of_le_of_ne (Real.sqrt_nonneg _) hg.2.2.symm
  have hW : 0≤W := by dsimp [W];positivity
  have h0 : 0 ≤ ‖opA‖*S := by positivity
  have h1 : 0 ≤ 2*B*(‖opJ 0‖+‖opJ 1‖+‖opJ 2‖) := by positivity
  have hSC : S ≤ C := by dsimp [C,multiplierConstant];linarith
  have hBC : B ≤ C := by dsimp [C,multiplierConstant];linarith
  have hB2 : 2*B ≤ C := by dsimp [C,multiplierConstant];linarith
  by_cases iz : i=0
  · subst i
    obtain ⟨hd,hv⟩ := value_from_rows hs hg hrsmall j
    rw [hd.deriv]
    exact ⟨hd.differentiableAt,hv.trans (mul_le_mul_of_nonneg_right hSC (slope_nonneg _ hy.le hr.le))⟩
  have weight : slopeWeight i (p 3) (rT p q) = W := by simp [slopeWeight,iz,W]
  rw [weight]
  have finish (j : Fin 4) {v : Op} (hd : HasDerivAt (fun t : ℝ => physical i (p+Pi.single j t) q) v 0)
      (hb : ‖v‖≤C*W) :
      DifferentiableAt ℝ (fun t : ℝ => physical i (Function.update p j t) q) (p j) ∧
      ‖deriv (fun t : ℝ => physical i (Function.update p j t) q) (p j)‖ ≤ C*W := by
    have h := update_derivative (F:=fun x => physical i x q) (p:=p) (j:=j) hd
    exact ⟨h.differentiableAt,by rw [h.deriv];exact hb⟩
  have hmult (a b) : ‖freqOp a b p q‖ ≤ B*W := (hm a b).trans_eq (by dsimp [W];ring)
  refine Fin.lastCases ?_ (fun a => ?_) j
  · change _ ∧ _ ≤ C*W
    let D := fun a : Fin 3 => freqOp 0 a p q + freqOp 4 a p q
    have hD (a : Fin 3) : ‖D a‖ ≤ (2*B)*W := (norm_add_le ..).trans
      ((add_le_add (hmult 0 a) (hmult 4 a)).trans_eq (by ring))
    have step (a : Fin 3) : ‖D a‖≤C*W := (hD a).trans (mul_le_mul_of_nonneg_right hB2 hW)
    have val := (value_from_rows hs hg hrsmall 3).2
    have hscale : slopeWeight 0 (p 3) (rT p q) ≤ W := by
      simp only [slopeWeight,if_true,W]
      have he : (rT p q)⁻¹^4 = rT p q*((rT p q)⁻¹^5) := by field_simp [hr.ne'];ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (by linarith : rT p q≤p 3) (by positivity)
    have hA := (opA.opNorm_comp_le ((p 3)⁻¹ • physical 4 p q)).trans
      (mul_le_mul_of_nonneg_left (val.trans (mul_le_mul_of_nonneg_left hscale hS)) (norm_nonneg _))
    have hJ (a : Fin 3) := ((opJ a).opNorm_comp_le (D a)).trans
      (mul_le_mul_of_nonneg_left (hD a) (norm_nonneg _))
    have hN : ‖opA.comp ((p 3)⁻¹ • physical 4 p q) -
        ((opJ 0).comp (D 0)+(opJ 1).comp (D 1)+(opJ 2).comp (D 2))‖ ≤ C*W := by
      apply (norm_sub_le ..).trans
      apply (add_le_add hA ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add (hJ 0) (hJ 1))) (hJ 2)))).trans
      dsimp only [C,multiplierConstant]
      nlinarith only [mul_nonneg hS hW,mul_nonneg hB hW]
    fin_cases i
    · exact False.elim (iz rfl)
    · exact finish _ (physical_mixed 0 hg.1 hg.2.1 hne) (step 0)
    · exact finish _ (physical_mixed 1 hg.1 hg.2.1 hne) (step 1)
    · exact finish _ (physical_mixed 2 hg.1 hg.2.1 hne) (step 2)
    · exact finish _ (physical_normal_normal hg.1 hg.2.1 hne) hN
  · exact finish _ (horiz i a) ((hmult i a).trans (mul_le_mul_of_nonneg_right hBC hW))

end Input3NearSlope
