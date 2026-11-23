import Input3UniformCollarPhysical
open GmOffDiagSym159 GmOffDiagOverlap159 GmAffineEntrySumNorm1301 Input3SeparatedKernel
open KWTargetPerturbation KWMW272
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

/-- Every original row has a summable, linear-in-output-height envelope when
the source stays above a fixed interior height. Arbitrary frequency cutoffs
whose norm is at most one have the same bound. -/
theorem upper_mass {a : ℝ} (ha : 0<a) :
    ∃ D : ℝ, 0<D ∧ ∀ (i : Fin 5) {y s : ℝ}, 0<y → y≤a/2 → a≤s → s≤4 →
      Summable (fun n : Lattice => N (coeff i y s n)) ∧
      (∑' n : Lattice, N (coeff i y s n))≤D*y := by
  obtain ⟨C,hC,H⟩ := Input3UniformCollarSums.row_mass
  refine ⟨C*(a⁻¹)^4,by positivity,?_⟩
  intro i y s hy hya has hs
  have hys : y≤s := by linarith
  have hs0 := ha.trans_le has
  obtain ⟨sm,bd⟩ := H i y s hy (hys.trans hs) hs0 hs (Or.inr (by linarith))
  rw [min_eq_left hys,max_eq_right hys,div_eq_mul_inv] at bd
  have hi := pow_le_pow_left₀ (inv_pos.mpr hs0).le (inv_anti₀ ha has) 4
  exact ⟨sm,bd.trans (by nlinarith only [mul_le_mul_of_nonneg_left hi (mul_pos hC hy).le])⟩

theorem upper_window {a : ℝ} (ha : 0<a) :
    ∃ D : ℝ, 0<D ∧ ∀ (i : Fin 5) {y s : ℝ}, 0<y → y≤a/2 → a≤s → s≤4 →
      ∀ (m : Lattice → ℂ), (∀ n, ‖m n‖≤1) → ∀ r k l,
        let b := fun n => m n*((1/216:ℂ)*(ephase r n*coeff i y s n k l))
        Summable b ∧ ‖∑' n, b n‖≤D*y := by
  obtain ⟨D,hD,H⟩ := upper_mass ha
  refine ⟨D,hD,?_⟩
  intro i y s hy hya has hs m hm r k l b
  obtain ⟨hSeries,hb⟩ := H i hy hya has hs
  have major (n : Lattice) : ‖b n‖≤N (coeff i y s n) := by
    dsimp only [b]
    rw [norm_mul,norm_mul,norm_mul,phase_norm,one_mul]
    calc
      _ ≤ 1*(1*‖coeff i y s n k l‖) := by gcongr;exact hm n;norm_num
      _ ≤ _ := by simpa only [one_mul] using Input3UniformModes.entry_le (coeff i y s n) k l
  have normsum := Summable.of_nonneg_of_le (fun n => norm_nonneg (b n)) major hSeries
  exact ⟨normsum.of_norm,(norm_tsum_le_tsum_norm normsum).trans ((normsum.tsum_le_tsum major hSeries).trans hb)⟩

/-- This is the actual operator acting on the original real fibre. -/
theorem upper_physical {a : ℝ} (ha : 0<a) :
    ∃ D : ℝ, 0<D ∧ ∀ (i : Fin 5) {p q : Point}, p∈Slab → q∈Slab → p 3≤a/2 → a≤q 3 →
      ‖Input3PhysicalKernel.physical i p q‖≤D*p 3 := by
  obtain ⟨C,hC,H⟩ := Input3UniformCollarPhysical.bound
  refine ⟨C*(a⁻¹)^4,by positivity,?_⟩
  intro i p q hp hq hp' hq'
  have hpq : p 3≤q 3 := by linarith
  have h := H i p q hp hq (Or.inr (by linarith))
  rw [min_eq_left hpq,max_eq_right hpq,div_eq_mul_inv] at h
  have hi := pow_le_pow_left₀ (inv_pos.mpr hq.1).le (inv_anti₀ ha hq') 4
  apply h.trans
  nlinarith only [mul_le_mul_of_nonneg_left hi (mul_pos hC hp.1).le]

end Input3RemoteFloor
