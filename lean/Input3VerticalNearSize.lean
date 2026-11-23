import Input3VerticalModeMass
import Input3NearActionSuppliers

open scoped BigOperators
open KWTargetPerturbation GmOffDiagSym159 GmOffDiagOverlap159 GmAffineEntrySumNorm1301
open Input3PhysicalKernel Input3SeparatedKernel Input3Shell MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3UniformNearSymbol

theorem physical_le_mass {i : Fin 5} {p q : Point} (hp : p ∈ KWMW272.Slab)
    (hq : q ∈ KWMW272.Slab) (hn : p 3 ≠ q 3)
    (hsum : Summable fun n : Lattice => N (coeff i (p 3) (q 3) n)) {B : ℝ}
    (hmain : ∑' n : Lattice, N (coeff i (p 3) (q 3) n) ≤ B) :
    ‖physical i p q‖ ≤ 576*B := by
  have hg : Guard p q := ⟨hp,hq,(guard_iff _ _).2 (Or.inr hn)⟩
  let r := disp p q
  have hB : 0 ≤ B := (tsum_nonneg fun _ => N_nonneg _).trans hmain
  have he (k l : Fin 24) : ‖realRow i r (p 3) (q 3) k l‖ ≤ B := by
    have hs := entry_series i hp.1 hp.2 hq.1 hq.2 hn k l r
    let f := fun n => (1/216:ℂ)*(ephase r n*coeff i (p 3) (q 3) n k l)
    have hdom n : ‖f n‖ ≤ N (coeff i (p 3) (q 3) n) := by
      dsimp [f]; rw [norm_mul,norm_mul,phase_norm,one_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (Input3UniformModes.entry_le _ k l)
    have sf := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n)) hdom hsum
    change |(Input3SeparatedKernel.kernel i (p 3) (q 3) r k l).re| ≤ _
    rw [←hs.tsum_eq]
    exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm sf).trans
      ((sf.tsum_le_tsum hdom hsum).trans hmain))
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  rw [← KWXprimeU0.norm_flat (physical i p q u),flat_action _ _ _ hg]
  refine (Input3SourceBand.flat_bound _ _ (fun _ _ => B) he (le_of_eq (KWXprimeU0.norm_flat u))).trans_eq ?_
  simp
  ring

/-- All five uncut physical rows, uniformly up to both slab faces, in the vertical sector. -/
theorem vertical_raw_size :
    ∃ A : ℝ, 0 < A ∧ ∀ (i : Fin 5) (p q : Point),
    p ∈ KWMW272.Slab → q ∈ KWMW272.Slab → rT p q ≠ 0 → rT p q ≤ 2*|p 3-q 3| →
    rT p q ≤ p 3 → ‖physical i p q‖ ≤ A*(p 3)^(-3:ℝ)*(rT p q/p 3)^(-nu i) := by
  obtain ⟨B,hB,hv⟩ := separated_value_mass
  obtain ⟨D,hD,hw⟩ := separated_row_mass
  let A := 18432*(B+D)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A,hA,?_⟩
  intro i p q hp hq hn hsector hry
  let y := p 3
  let r := rT p q
  let d := |p 3-q 3|
  have hy : 0 < y := hp.1
  have hr : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) hn.symm
  have hd : 0 < d := by change r ≤ 2*d at hsector; linarith
  have hne := sub_ne_zero.mp (abs_pos.mp hd)
  change r ≤ y at hry
  change r ≤ 2*d at hsector
  have hi : d⁻¹ ≤ 2*r⁻¹ := by
    rw [← one_div,← div_eq_mul_inv]
    exact (div_le_div_iff₀ hd hr).mpr (by linarith)
  have hi3 := pow_le_pow_left₀ (inv_nonneg.mpr hd.le) hi 3
  by_cases hz : i=0
  · subst i
    obtain ⟨hs,hm⟩ := hv (p 3) (q 3) hp.1 hp.2 hq.1 hq.2 hne
    have hph := (physical_le_mass hp hq hne hs le_rfl).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
    have he : y^(-3:ℝ)*(r/y)^(-nu 0) = (r⁻¹)^3 := by
      rw [show nu 0 = 3 by norm_num [nu]]
      simp only [Real.rpow_neg hy.le,Real.rpow_neg (div_nonneg hr.le hy.le)]
      rw [show y^(3:ℝ) = y^3 from Real.rpow_natCast y 3,show (r/y)^(3:ℝ) = (r/y)^3 from Real.rpow_natCast (r/y) 3]
      field_simp [hy.ne',hr.ne',div_pow]
    change ‖physical 0 p q‖ ≤ A*y^(-3:ℝ)*(r/y)^(-nu 0)
    rw [mul_assoc,he]
    change ‖physical 0 p q‖ ≤ 576*(B*d⁻¹^3) at hph
    calc
      _ ≤ 576*(B*d⁻¹^3) := hph
      _ ≤ 576*(B*(2*r⁻¹)^3) := by gcongr
      _ ≤ _ := by dsimp [A]; nlinarith only [mul_nonneg hB.le (pow_nonneg (inv_nonneg.mpr hr.le) 3),mul_nonneg hD.le (pow_nonneg (inv_nonneg.mpr hr.le) 3)]
  · obtain ⟨hs,hm⟩ := hw i (p 3) (q 3) hp.1 hp.2 hq.1 hq.2 hne
    have hph := (physical_le_mass hp hq hne hs le_rfl).trans (mul_le_mul_of_nonneg_left hm (by norm_num))
    have he : y^(-3:ℝ)*(r/y)^(-nu i) = y*(r⁻¹)^4 := by
      simp only [nu,if_neg hz,Real.rpow_neg hy.le,Real.rpow_neg (div_nonneg hr.le hy.le)]
      rw [show y^(3:ℝ) = y^3 from Real.rpow_natCast y 3,show (r/y)^(4:ℝ) = (r/y)^4 from Real.rpow_natCast (r/y) 4]
      field_simp [hy.ne',hr.ne',div_pow]
      ring
    change ‖physical i p q‖ ≤ A*y^(-3:ℝ)*(r/y)^(-nu i)
    rw [mul_assoc,he]
    have hyi : 1+y/d ≤ 4*y*r⁻¹ := by
      have h1 : 1 ≤ y*r⁻¹ := (le_div_iff₀ hr).mpr (by linarith) 
      have h2 := mul_le_mul_of_nonneg_left hi hy.le
      rw [div_eq_mul_inv]; linarith
    change ‖physical i p q‖ ≤ 576*(D*(1+y/d)*d⁻¹^3) at hph
    calc
      _ ≤ 576*(D*(1+y/d)*d⁻¹^3) := hph
      _ ≤ 576*(D*(4*y*r⁻¹)*(2*r⁻¹)^3) := by gcongr
      _ ≤ _ := by dsimp [A]; nlinarith only [mul_nonneg (mul_nonneg hB.le hy.le) (pow_nonneg (inv_nonneg.mpr hr.le) 4)]

theorem vertical_size :
    ∃ A : ℝ, 0 < A ∧ ∀ {ζ : ℝ → ℝ}, ZetaAdmSmooth1197 ζ → ∀ (i : Fin 5) (p q : Point),
    p ∈ KWMW272.Slab → q ∈ KWMW272.Slab → rT p q ≠ 0 → rT p q ≤ 2*|p 3-q 3| →
    ‖near ζ i p q‖ ≤ A*(p 3)^(-3:ℝ)*(rT p q/p 3)^(-nu i) := by
  obtain ⟨A,hA,hh⟩ := vertical_raw_size
  refine ⟨A,hA,?_⟩
  intro ζ hζ i p q hp hq hn hsector
  have hy : 0 < p 3 := hp.1
  have hr : 0 ≤ rT p q := Real.sqrt_nonneg _
  by_cases hk : near ζ i p q = 0
  · rw [hk,norm_zero]
    exact mul_nonneg (mul_nonneg hA.le (Real.rpow_nonneg hy.le _)) (Real.rpow_nonneg (div_nonneg hr hy.le) _)
  have hsmall := (div_lt_iff₀ hy).mp (near_support hζ i p q hk).2
  have hbase : ‖near ζ i p q‖ ≤ ‖physical i p q‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro u
    change ‖(ζ (rT p q/p 3)) • (physical i p q u)‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hζ.2.1 _).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hζ.2.1 _).2).trans ((physical i p q).le_opNorm u)
  exact hbase.trans (hh i p q hp hq hn hsector (by linarith))

end Input3UniformNearSymbol
