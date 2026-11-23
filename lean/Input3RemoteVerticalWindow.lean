import Input3RemoteUpperKernel
import Input3VerticalModeMass
open GmOffDiagSym159 GmOffDiagOverlap159 GmAffineEntrySumNorm1301 Input3SeparatedKernel
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

theorem vertical_mass {δ : ℝ} (hδ : 0<δ) : ∃ D : ℝ, 0<D ∧ ∀ (i : Fin 5) {y s : ℝ},
    0<y → y<4 → 0<s → s<4 → δ≤|y-s| →
    Summable (fun n : Lattice => N (coeff i y s n)) ∧ (∑' n, N (coeff i y s n))≤D*y := by
  obtain ⟨A,hA,H⟩ := upper_mass hδ
  obtain ⟨B,hB,V⟩ := Input3UniformNearSymbol.separated_row_mass
  let K := B*(1+4/δ)*δ⁻¹^3
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨max A (K*(2/δ)),lt_of_lt_of_le hA (le_max_left ..),?_⟩
  intro i y s hy hy4 hs hs4 hsep
  by_cases h : y≤δ/2
  · have hsy : y<s := by
      by_contra! hsy
      rw [abs_of_nonneg (sub_nonneg.mpr hsy)] at hsep
      linarith
    rw [abs_of_neg (sub_neg.mpr hsy)] at hsep
    obtain ⟨S,M⟩ := H i hy h (by linarith) hs4.le
    exact ⟨S,M.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hy.le)⟩
  · have hd := hδ.trans_le hsep
    obtain ⟨S,M⟩ := V i y s hy hy4 hs hs4 (by intro e;rw [e,sub_self,abs_zero] at hd;linarith)
    have hk : B*(1+y/|y-s|)*|y-s|⁻¹^3≤K := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div₀ (by norm_num) hy4.le hδ hsep) 1) hB.le)
        (pow_le_pow_left₀ (inv_nonneg.mpr hd.le) (inv_anti₀ hδ hsep) 3) (by positivity) (by positivity)
    have hgt : 1≤2/δ*y := by rw [div_mul_eq_mul_div,le_div_iff₀ hδ];linarith
    refine ⟨S,(M.trans hk).trans ((le_mul_of_one_le_right hK.le hgt).trans ?_)⟩
    rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right ..) hy.le

theorem vertical_window {δ : ℝ} (hδ : 0<δ) : ∃ D : ℝ, 0<D ∧ ∀ (i : Fin 5) {y s : ℝ},
    0<y → y<4 → 0<s → s<4 → δ≤|y-s| → ∀ S : Finset Lattice,
    ∀ (m : Lattice→ℂ), (∀ n, ‖m n‖≤1) → ∀ r k l,
    ‖∑ n∈S, m n*((1/216:ℂ)*(ephase r n*coeff i y s n k l))‖≤D*y := by
  obtain ⟨D,hD,H⟩ := vertical_mass hδ
  refine ⟨D,hD,?_⟩
  intro i y s hy hy4 hs hs4 hsep S m hm r k l
  obtain ⟨sm,bd⟩ := H i hy hy4 hs hs4 hsep
  apply (norm_sum_le ..).trans
  apply (Finset.sum_le_sum (g:=fun n => N (coeff i y s n)) ?_).trans
  · exact (sm.sum_le_tsum S (fun n _ => N_nonneg _)).trans bd
  · intro n hn
    rw [norm_mul,norm_mul,norm_mul,phase_norm,one_mul]
    calc
      _ ≤ 1*(1*‖coeff i y s n k l‖) := by gcongr;exact hm n;norm_num
      _ ≤ _ := by simpa only [one_mul] using Input3UniformModes.entry_le (coeff i y s n) k l

end Input3RemoteFloor
