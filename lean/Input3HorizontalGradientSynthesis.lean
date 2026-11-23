import Input3GradientMass
import Input3SlopeFourierMass

open Input3SeparatedKernel GmOffDiagOverlap159 GmOffDiagSym159 Input3HorizontalKernel Input3FrequencyCutoff
open Input3ComparableSymbol GmAffineEntrySumNorm1301
set_option autoImplicit false
noncomputable section
namespace Input3GradientSynthesis

theorem gradient_at_scale : ∃ C : ℝ, 0<C ∧ ∀ (L : ℕ), 32 ≤ L → ∀ (j k : Fin 3) (i : Fin 5)
    (y s : ℝ), 0<y → y<4 → 0<s → s<4 → y≠s → max y s≤2*min y s → 2≤max y s*L →
    ∀ r : Fin 3 → ℝ, (L:ℝ)⁻¹ ≤ ‖dj j r‖ → ∀ p q : Fin 24,
      ‖F216 (fun n => v k n*coeff i y s n p q) r‖ ≤ C*factor i (max y s) L*(L:ℝ)^4 := by
  obtain ⟨A,hA,HL⟩ := low_weighted
  obtain ⟨B,hB,HG⟩ := high_weighted
  obtain ⟨U,hU,HF⟩ := mass_high
  refine ⟨A+B+12*U,by positivity,?_⟩
  intro L hL j k i y s hy hy4 hs hs4 hn hcomp hscale r hphase p q
  let M := max y s
  let a := low L j i y s p q
  let b := high L j i y s p q
  let V := v k
  let c := shiftC k j
  have hl : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  obtain ⟨hla,hA0⟩ := HL L hL j k i y s hy hy4.le hs hs4.le (by linarith) p q
  obtain ⟨hwa,hB0⟩ := HG L hL j k i y s hy hy4.le hs hs4.le hcomp hscale p q
  obtain ⟨hu,hU0⟩ := HF L hL j i y s hy hy4.le hs hs4.le hcomp hscale p q
  have hcut (n : Lattice) : 0 ≤ cutoff L j n ∧ cutoff L j n ≤ 1 :=
    box_mem L j (fun k => (n k:ℝ))
  have hnrm (n : Lattice) : ‖b n‖ ≤ ‖coeff i y s n p q‖ := by
    change ‖(1-cutoff L j n) • coeff i y s n p q‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (hcut n).2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hcut n).1])
  have hb := Summable.of_nonneg_of_le (fun n => norm_nonneg (b n)) hnrm (summable_coeff i hy hy4 hs hs4 hn p q)
  obtain ⟨_,_,H⟩ := Input3NearSlope.weighted_mass
  have hvb : Summable (fun n => ‖V n*b n‖) := by
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) _ (H i k y s hy hy4 hs hs4 hn).1
    intro n
    rw [norm_mul,show ‖V n‖=|xi n k| by simp [V,v,Complex.norm_real,Real.norm_eq_abs]]
    exact mul_le_mul_of_nonneg_left ((hnrm n).trans (Input3UniformModes.entry_le _ p q)) (abs_nonneg _)
  have hhi := linear_synth j r V b c (v_add k j) hb hvb hu hwa (inv_pos.mpr hl) hphase
  have eq : F216 (fun n => v k n*coeff i y s n p q) r =
      F216 (fun n => V n*a n) r + F216 (fun n => V n*b n) r := by
    have hh (n : Lattice) : coeff i y s n p q = a n+b n := congrFun (split L j i y s p q) n
    unfold F216
    simp_rw [hh,mul_add,smul_add]
    rw [(phase_summable r hla).tsum_add (phase_summable r hvb),smul_add]
  rw [eq]
  apply (norm_add_le _ _).trans
  have hlow := (Input3WrappedFourier.synth_bound r _ hla).trans hA0
  apply (add_le_add hlow hhi).trans
  let F := factor i M L
  have hF : 0≤F := by dsimp [F,factor,M]; split <;> positivity
  have hs0 : 0 ≤ ∑' n, ‖(diff j)^[6] b n‖ := tsum_nonneg fun _ => norm_nonneg _
  simp only [inv_inv]
  have hT := mul_le_mul_of_nonneg_left hB0 (show 0 ≤ (L:ℝ)^6 by positivity)
  have hS := mul_le_mul hU0 (cnorm k j) (norm_nonneg _) (show 0 ≤ U*F*(L:ℝ)⁻¹^3 by positivity)
  have hS' := mul_le_mul_of_nonneg_left hS (show 0 ≤ 6*(L:ℝ)^7 by positivity)
  change ∑' n, ‖(v k n+6*c)*(diff j)^[6] b n‖ ≤ B*F*(L:ℝ)⁻¹^2 at hB0
  change _ ≤ (A+B+12*U)*F*(L:ℝ)^4
  have e1 : (L:ℝ)^6*(B*F*(L:ℝ)⁻¹^2)=B*F*(L:ℝ)^4 := by field_simp [hl.ne']; ring
  have e2 : 6*(L:ℝ)^7*(U*F*(L:ℝ)⁻¹^3*2)=12*U*F*(L:ℝ)^4 := by field_simp [hl.ne']; ring
  change (L:ℝ)^6*_ ≤ (L:ℝ)^6*(B*F*(L:ℝ)⁻¹^2) at hT
  change 6*(L:ℝ)^7*((∑' n, ‖(diff j)^[6] b n‖)*‖c‖) ≤ 6*(L:ℝ)^7*(U*F*(L:ℝ)⁻¹^3*2) at hS'
  rw [e1] at hT; rw [e2] at hS'
  change A*F*(L:ℝ)^4+((L:ℝ)^6*(∑' n, ‖(V n+6*c)*(diff j)^[6] b n‖)+6*‖c‖*(L:ℝ)^7*(∑' n, ‖(diff j)^[6] b n‖)) ≤ _
  linarith only [hT,hS']

end Input3GradientSynthesis
