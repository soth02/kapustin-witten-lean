import Input3CosinePeak

open Set Filter MeasureTheory Metric
open Input3OriginalProjectors (cell cell_mass)
open Input3FiniteChart (Space)
open CubeOrthogonality1160 (integrableOn_Q_of_continuous)
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3PositiveApprox

def mass (n : ℕ) : ℝ := ∫ r in cell, (peak r)^n
def kernel (n : ℕ) (r : Space) := (mass n)⁻¹*(peak r)^n

theorem zero_in_cell : (0:Space)∈cell := by intro j; constructor <;> norm_num

theorem cell_open : IsOpen cell := by
  unfold Input3OriginalProjectors.cell
  rw [CubeOrthogonality1160.Q_eq]
  exact isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioo)

theorem cell_finite : volume cell ≠ ⊤ := by
  intro h
  have hm := cell_mass
  simp [Measure.real,h] at hm

theorem mass_floor {b : ℝ} (hb : 0≤b) (hb1 : b<1) :
    ∃ v : ℝ, 0<v ∧ ∀ n : ℕ, v*b^n ≤ mass n := by
  let S := cell ∩ {r : Space | b<peak r}
  have hS : IsOpen S := cell_open.inter (isOpen_lt continuous_const peak_cont)
  have h0 : (0:Space)∈S := ⟨zero_in_cell,show b<peak 0 by rw [peak_zero]; exact hb1⟩
  have hs : volume S ≠ ⊤ := measure_ne_top_of_subset inter_subset_left cell_finite
  have hv : 0 < volume.real S := ENNReal.toReal_pos (hS.measure_pos volume ⟨0,h0⟩).ne' hs
  refine ⟨volume.real S,hv,fun n => ?_⟩
  have hi : IntegrableOn (fun r => peak r^n) cell := integrableOn_Q_of_continuous 3 (peak_cont.pow n)
  have hci : IntegrableOn (fun _ : Space => b^n) S volume := integrableOn_const.2 (Or.inr hs.lt_top)
  have hpS : IntegrableOn (fun r => peak r ^ n) S volume := hi.mono_set (show S⊆cell from inter_subset_left)
  have hpnt (r : Space) (hr : r∈S) : b^n≤peak r^n :=
    pow_le_pow_left₀ hb (show b<peak r from hr.2).le n
  have hm := setIntegral_mono_on hci hpS hS.measurableSet hpnt
  have hsub := setIntegral_mono_set (s:=S) (t:=cell) hi (Eventually.of_forall (fun r => pow_nonneg (peak_nonneg r) n))
    (Eventually.of_forall (show S ⊆ cell from inter_subset_left))
  simpa only [setIntegral_const,smul_eq_mul] using hm.trans hsub

theorem mass_pos (n : ℕ) : 0<mass n := by
  obtain ⟨v,hv,H⟩ := mass_floor (b:=1/2) (by norm_num) (by norm_num)
  exact lt_of_lt_of_le (mul_pos hv (pow_pos (by norm_num) _)) (H n)

theorem kernel_laws (n : ℕ) : Continuous (kernel n) ∧ (∀ r, 0≤kernel n r) ∧
    (∫ r in cell, kernel n r)=1 ∧ kernel n∈polys := by
  refine ⟨continuous_const.mul (peak_cont.pow n),fun r => mul_nonneg (inv_nonneg.mpr (mass_pos n).le)
    (pow_nonneg (peak_nonneg _) _),?_,polys.smul_mem _ (polys_pow peak_poly n)⟩
  simp only [kernel,integral_const_mul]
  exact inv_mul_cancel₀ (mass_pos n).ne'

theorem kernel_tail {ε : ℝ} (hε : 0<ε) : Tendsto
    (fun n : ℕ => ∫ r in cell \ ball (0:Space) ε, kernel n r) atTop (𝓝 0) := by
  obtain ⟨a,ha,ha1,haout⟩ := outside hε
  let b := (a+1)/2
  have hb : 0<b := by dsimp [b]; linarith
  have ha' : a<b := by dsimp [b]; linarith
  have hb' : b<1 := by dsimp [b]; linarith
  obtain ⟨v,hv,hl⟩ := mass_floor hb.le hb'
  let S := cell \ ball (0:Space) ε
  have hs : volume S ≠ ⊤ := measure_ne_top_of_subset diff_subset cell_finite
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hb.le) ((div_lt_one hb).mpr ha')).const_mul
    (volume.real S/v)
  apply squeeze_zero (fun n => integral_nonneg ((kernel_laws n).2.1)) _ (by simpa using hlim)
  intro n
  have hic : IntegrableOn (kernel n) cell volume := integrableOn_Q_of_continuous 3 (kernel_laws n).1
  have hi : IntegrableOn (kernel n) S volume := hic.mono_set (show S⊆cell from diff_subset)
  have hh (r : Space) (hr : r∈S) : kernel n r ≤ a^n/(v*b^n) := by
    have hnr : ε≤‖r‖ := by simpa only [mem_ball,dist_zero_right,not_lt] using hr.2
    have hpow := pow_le_pow_left₀ (peak_nonneg r) (haout r hr.1 hnr) n
    rw [kernel,inv_mul_eq_div]
    exact div_le_div₀ (pow_nonneg ha n) hpow (mul_pos hv (pow_pos hb _)) (hl n)
  have hh' := setIntegral_mono_on (μ:=volume) (s:=S) hi (integrableOn_const.2 (Or.inr hs.lt_top))
    (cell_open.measurableSet.diff isOpen_ball.measurableSet) hh
  rw [setIntegral_const,smul_eq_mul] at hh'
  apply hh'.trans_eq
  change volume.real S*(a^n/(v*b^n)) = volume.real S/v*(a/b)^n
  rw [div_pow a b n]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ac_rfl

end Input3PositiveApprox
