import Input3SlopeFreqOperator

open KWTargetPerturbation Input3PhysicalKernel Input3Shell GmOffDiagSym159
open Input3SeparatedKernel GmAffineEntrySumNorm1301 GmOffDiagOverlap159
set_option autoImplicit false
noncomputable section
namespace Input3NearSlope

/-- Every horizontal multiplier of every row has the derivative-row scale in the
vertical sector. Row zero's sharper scale separately follows from the original row sizes. -/
theorem vertical_freq_bound :
    ∃ B : ℝ, 0<B ∧ ∀ (i : Fin 5) (j : Fin 3) (p q : Point), Guard p q →
      rT p q ≤ 2*|p 3-q 3| → rT p q ≤ p 3 →
      ‖freqOp i j p q‖ ≤ B*(p 3)*((rT p q)⁻¹)^5 := by
  obtain ⟨C,hC,h⟩ := weighted_mass
  refine ⟨576*144*C,by positivity,?_⟩
  intro i j p q hg hsector hry
  let y := p 3
  let r := rT p q
  let d := |p 3-q 3|
  have hy : 0<y := hg.1.1
  have hr : 0<r := lt_of_le_of_ne (Real.sqrt_nonneg _) hg.2.2.symm
  change r≤2*d at hsector
  change r≤y at hry
  have hd : 0<d := by linarith
  have hne := sub_ne_zero.mp (abs_pos.mp hd)
  obtain ⟨hs,hm⟩ := h i j _ _ hg.1.1 hg.1.2 hg.2.1.1 hg.2.1.2 hne
  let T := fun n : Lattice => |xi n j| * N (Input3SeparatedKernel.coeff i (p 3) (q 3) n)
  have he (k l : Fin 24) : ‖(freqEntry i j (p 3) (q 3) (disp p q) k l).re‖ ≤ ∑' n, T n := by
    let a := fun n : Lattice => (1/216:ℂ)*(ephase (disp p q) n*(xiFactor j n*Input3SeparatedKernel.coeff i (p 3) (q 3) n k l))
    have hdom : ∀ n, ‖a n‖ ≤ T n := entry_majorant i j _ _ _ k l
    have hs' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hdom hs
    exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hs').trans (hs'.tsum_le_tsum hdom hs))
  have hfreq := (lift_bound (tsum_nonneg fun n => mul_nonneg (abs_nonneg _) (N_nonneg _)) he).trans
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ)≤576))
  change ‖freqOp i j p q‖ ≤ 576*(C*(1+4*y/d)*d⁻¹^4) at hfreq
  have invd : d⁻¹≤2*r⁻¹ := by
    rw [←one_div,←div_eq_mul_inv]
    exact (div_le_div_iff₀ hd hr).mpr (by linarith)
  have scale : 1+4*y/d ≤ 9*y*r⁻¹ := by
    have h1 : 1≤y*r⁻¹ := (le_div_iff₀ hr).mpr (by linarith)
    have h2 := mul_le_mul_of_nonneg_left invd (by positivity : 0≤4*y)
    rw [div_eq_mul_inv];linarith
  calc
    _ ≤ 576*(C*(1+4*y/d)*d⁻¹^4) := hfreq
    _ ≤ 576*(C*(9*y*r⁻¹)*(2*r⁻¹)^4) := by gcongr
    _ = _ := by dsimp [y,r];ring

end Input3NearSlope
