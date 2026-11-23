import Input3CutHighDifference
import Input3WrappedFourierSplit

open scoped BigOperators
open Set Input3SeparatedKernel Input3HorizontalKernel Input3HorizontalScale Input3FrequencyCutoff
open Input3ComparableSymbol GmOffDiagOverlap159 Input3LatticeShells
set_option autoImplicit false
noncomputable section
namespace Input3HorizontalKernel

theorem mass_high : ∃ C : ℝ, 0<C ∧ ∀ (L : ℕ), 32 ≤ L → ∀ (j : Fin 3) (i : Fin 5)
    (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 → max y s ≤ 2*min y s → 2 ≤ max y s*L →
    ∀ p q : Fin 24, let f := fun n => ‖(diff j)^[6] (high L j i y s p q) n‖
    Summable f ∧ ∑' n, f n ≤ C*factor i (max y s) L*((L:ℝ)⁻¹)^3 := by
  obtain ⟨C,hC,H⟩ := high_diff
  refine ⟨8*C,by positivity,?_⟩
  intro L hL j i y s hy hy4 hs hs4 hcomp hscale p q f
  have hl : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  let M := max y s
  have hM : 0<M := hy.trans_le (le_max_left ..)
  have hd := H L hL j i y s hy hy4 hs hs4 hcomp hscale p q
  by_cases hz : i=0
  · have h (n : Lattice) : f n ≤ C*((L:ℝ)+(shell n:ℝ)+1)⁻¹^(2+4:ℕ) := by
      simpa only [f,factor,if_pos hz,mul_one,scale] using hd n
    obtain ⟨hS,hm⟩ := Input3ScaledLattice.high_mass hl hC.le 2 f (fun _ => norm_nonneg _) h
    refine ⟨hS,?_⟩
    simpa only [factor,if_pos hz,mul_one] using hm
  · have h (n : Lattice) : f n ≤ (C*M)*((L:ℝ)+(shell n:ℝ)+1)⁻¹^(1+4:ℕ) := by
      refine (hd n).trans_eq ?_
      let D := scale L n
      have hD : 0<D := by dsimp [D,scale]; positivity
      change C*factor i M D*D⁻¹^6 = C*M*D⁻¹^5
      rw [factor,if_neg hz,pow_succ,mul_assoc]
      field_simp [hD.ne']; ring
    obtain ⟨hS,hm⟩ := Input3ScaledLattice.high_mass hl (mul_nonneg hC.le hM.le) 1 f (fun _ => norm_nonneg _) h
    refine ⟨hS,hm.trans_eq ?_⟩
    change 8*(C*M)*(L:ℝ)⁻¹^2 = (8*C)*factor i M L*(L:ℝ)⁻¹^3
    rw [factor,if_neg hz]
    field_simp [hl.ne']; ring

theorem synth_at_scale : ∃ C : ℝ, 0<C ∧ ∀ (L : ℕ), 32 ≤ L → ∀ (j : Fin 3) (i : Fin 5)
    (y s : ℝ), 0<y → y<4 → 0<s → s<4 → y ≠ s → max y s ≤ 2*min y s → 2 ≤ max y s*L →
    ∀ r : Fin 3 → ℝ, (L:ℝ)⁻¹ ≤ ‖dj j r‖ → ∀ p q : Fin 24,
    ‖kernel i y s r p q‖ ≤ C*factor i (max y s) L*(L:ℝ)^3 := by
  obtain ⟨A,hA,H⟩ := mass_low
  obtain ⟨B,hB,G⟩ := mass_high
  refine ⟨A+B,add_pos hA hB,?_⟩
  intro L hL j i y s hy hy4 hs hs4 hne hcomp hscale r hph p q
  have hl : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  let M := max y s
  have hM : 0<M := hy.trans_le (le_max_left ..)
  let a := low L j i y s p q
  let b := high L j i y s p q
  obtain ⟨hS,ha⟩ := H L hL j i y s hy hy4.le hs hs4.le (by linarith) p q
  obtain ⟨hT,hb⟩ := G L hL j i y s hy hy4.le hs hs4.le hcomp hscale p q
  have hc := Input3SeparatedKernel.summable_coeff i hy hy4 hs hs4 hne p q
  have hhigh : Summable fun n => ‖b n‖ := by
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ hc
    intro n
    change ‖(1-cutoff L j n) • coeff i y s n p q‖ ≤ ‖coeff i y s n p q‖
    have hcut : 0 ≤ cutoff L j n ∧ cutoff L j n ≤ 1 := box_mem L j (fun k => (n k:ℝ))
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hcut.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [hcut.1])
  rw [← Input3LocalFourierL2.entry_synth i hy hy4 hs hs4 hne p q r,split L j i y s p q]
  have h := Input3WrappedFourier.split_bound j r a b hS hhigh hT (inv_pos.mpr hl) hph
  apply h.trans
  change ∑' n, ‖a n‖ ≤ A*factor i M L*(L:ℝ)^3 at ha
  have hmul := mul_le_mul_of_nonneg_left hb (show 0 ≤ (((L:ℝ)⁻¹)⁻¹)^6 by positivity)
  refine (add_le_add ha hmul).trans_eq ?_
  simp only [inv_inv]
  change A*factor i M L*(L:ℝ)^3+(L:ℝ)^6*(B*factor i M L*(L:ℝ)⁻¹^3) = (A+B)*factor i M L*(L:ℝ)^3
  field_simp [hl.ne']; ring

end Input3HorizontalKernel
