import Input3GradientCommutator

open Input3SeparatedKernel GmOffDiagOverlap159 GmOffDiagSym159 Input3HorizontalKernel Input3HorizontalScale
open Input3FrequencyCutoff Input3ComparableSymbol Input3LatticeShells
set_option autoImplicit false
noncomputable section
namespace Input3GradientSynthesis

noncomputable def v (k : Fin 3) (n : Lattice) : ℂ := Complex.I*(xi n k:ℂ)
noncomputable def shiftC (k j : Fin 3) : ℂ := if k=j then Complex.I*(Real.pi/3:ℝ) else 0

theorem v_add (k j : Fin 3) (n : Lattice) : v k (n+ej j) = v k n+shiftC k j := by
  by_cases h : k=j
  · simp [v,shiftC,xi,ej,Pi.single_apply,h]; ring
  · simp [v,shiftC,xi,ej,Pi.single_apply,h]

theorem vnorm (k : Fin 3) (n : Lattice) : ‖v k n‖ = Real.pi/3*|(n k:ℝ)| := by
  rw [v,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,GmLatticeGuard244.abs_xi244]

theorem cnorm (k j : Fin 3) : ‖shiftC k j‖ ≤ 2 := by
  unfold shiftC; split
  · rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith [Real.pi_lt_four]
  · norm_num

theorem vbound (k : Fin 3) (n : Lattice) :
    ‖v k n‖ ≤ 2*(shell n:ℝ) := by
  rw [vnorm,shell_real]
  exact mul_le_mul (by linarith [Real.pi_lt_four]) (Finset.single_le_sum
    (fun i _ => abs_nonneg (n i:ℝ)) (Finset.mem_univ k)) (abs_nonneg _) (by norm_num)

theorem shifted_bound {L : ℝ} (hL : 32≤L) (k j : Fin 3) (n : Lattice) :
    ‖v k n+6*shiftC k j‖ ≤ 2*scale L n := by
  apply (norm_add_le _ _).trans
  rw [norm_mul,show ‖(6:ℂ)‖ = (6:ℝ) by norm_num]
  dsimp only [scale]
  linarith [vbound k n,cnorm k j]

theorem low_weighted : ∃ C : ℝ, 0<C ∧ ∀ (L : ℕ), 32 ≤ L → ∀ (j k : Fin 3) (i : Fin 5)
    (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 → 1 ≤ max y s*L → ∀ p q : Fin 24,
    let f := fun n => ‖v k n*low L j i y s p q n‖
    Summable f ∧ ∑' n, f n ≤ C*factor i (max y s) L*(L:ℝ)^4 := by
  obtain ⟨C,hC,H⟩ := mass_low
  refine ⟨12*C,by positivity,?_⟩
  intro L hL j k i y s hy hy4 hs hs4 hscale p q f
  have hl : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  obtain ⟨hS,hm⟩ := H L hL j i y s hy hy4 hs hs4 hscale p q
  have hh (n : Lattice) : f n ≤ (12*L:ℝ)*‖low L j i y s p q n‖ := by
    dsimp only [f]; rw [norm_mul]
    by_cases hn : cutoff L j n = 0
    · simp [low,hn]
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (vbound k n).trans (by linarith [cutoff_shell hl hn])
  have hD := hS.mul_left (12*L:ℝ)
  have hf := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hh hD
  refine ⟨hf,(hf.tsum_le_tsum hh hD).trans ?_⟩
  rw [tsum_mul_left]; exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by ring)

theorem high_weighted : ∃ C : ℝ, 0<C ∧ ∀ (L : ℕ), 32 ≤ L → ∀ (j k : Fin 3) (i : Fin 5)
    (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 → max y s ≤ 2*min y s → 2 ≤ max y s*L →
    ∀ p q : Fin 24,
    let f := fun n => ‖(v k n+6*shiftC k j)*(diff j)^[6] (high L j i y s p q) n‖
    Summable f ∧ ∑' n, f n ≤ C*factor i (max y s) L*(L:ℝ)⁻¹^2 := by
  obtain ⟨C,hC,H⟩ := high_diff
  refine ⟨16*C,by positivity,?_⟩
  intro L hL j k i y s hy hy4 hs hs4 hcomp hscale p q f
  have hl : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  have hl' : (32:ℝ) ≤ L := by exact_mod_cast hL
  let M := max y s
  have hM : 0<M := hy.trans_le (le_max_left ..)
  have dom (n : Lattice) : f n ≤ 2*C*factor i M (scale L n)*(scale L n)⁻¹^5 := by
    let D := scale L n
    have hD : 0<D := by dsimp [D,scale]; positivity
    have hf : 0≤factor i M D := by unfold factor; split <;> positivity
    rw [show f n = ‖v k n+6*shiftC k j‖*‖(diff j)^[6] (high L j i y s p q) n‖ from norm_mul ..]
    have h := mul_le_mul (shifted_bound hl' k j n) (H L hL j i y s hy hy4 hs hs4 hcomp hscale p q n) (norm_nonneg _) (by dsimp [scale]; positivity)
    apply h.trans_eq
    change 2*D*(C*factor i M D*D⁻¹^6) = 2*C*factor i M D*D⁻¹^5
    field_simp [hD.ne']; ring
  by_cases hz : i=0
  · have h (n : Lattice) : f n ≤ (2*C)*((L:ℝ)+(shell n:ℝ)+1)⁻¹^(1+4:ℕ) := by
      simpa only [factor,if_pos hz,mul_one,scale] using dom n
    obtain ⟨hS,hm⟩ := Input3ScaledLattice.high_mass hl (by positivity) 1 f (fun _ => norm_nonneg _) h
    refine ⟨hS,hm.trans_eq ?_⟩
    rw [factor,if_pos hz]; ring
  · have h (n : Lattice) : f n ≤ (2*C*M)*((L:ℝ)+(shell n:ℝ)+1)⁻¹^(0+4:ℕ) := by
      let D := scale L n
      have hD : 0<D := by dsimp [D,scale]; positivity
      apply (dom n).trans_eq
      change 2*C*factor i M D*D⁻¹^5 = 2*C*M*D⁻¹^4
      rw [factor,if_neg hz]; field_simp [hD.ne']; ring
    obtain ⟨hS,hm⟩ := Input3ScaledLattice.high_mass hl (by positivity) 0 f (fun _ => norm_nonneg _) h
    refine ⟨hS,hm.trans_eq ?_⟩
    rw [factor,if_neg hz]
    change 8*(2*C*M)*(L:ℝ)⁻¹^1 = 16*C*(M*L)*(L:ℝ)⁻¹^2
    field_simp [hl.ne']; ring

end Input3GradientSynthesis
