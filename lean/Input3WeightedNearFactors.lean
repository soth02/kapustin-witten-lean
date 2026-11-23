import Input3WeightedNearCommutator
open MWLitSmoothCutoffAdmissibility1197 KWMW268 KWTargetPerturbation Input3PhysicalKernel Input3Shell
set_option autoImplicit false
noncomputable section
namespace Input3WeightedNear

noncomputable def factor (μ : ℝ) (p q : Point) := (rS (q 3)/rS (p 3))^μ

theorem factor_bound {μ : ℝ} {p q : Point} (hm : -1≤μ) (hm' : μ≤1)
    (hp : p∈KWMW272.Slab) (hq : q∈KWMW272.Slab) (h3 : p 3≤3) (h3' : q 3≤3)
    (hl : p 3 ≤ 2*q 3) (hu : q 3 ≤ 2*p 3) : |factor μ p q| ≤ 6 := by
  have h := rS_pos hp.1 hp.2
  have h' := rS_pos hq.1 hq.2
  let t := rS (q 3)/rS (p 3)
  have ht : 0<t := div_pos h' h
  have ht6 : t≤6 := (div_le_iff₀ h).mpr (by linarith [KWFprimeLimit261.rS_le_self hq.1.le,Input3NormTransport.lid_compare hp.1 h3])
  have ht6' : 1/6≤t := (le_div_iff₀ h).mpr (by linarith [KWFprimeLimit261.rS_le_self hp.1.le,Input3NormTransport.lid_compare hq.1 h3'])
  change |t^μ| ≤ 6
  rw [abs_of_nonneg (Real.rpow_nonneg ht.le _)]
  by_cases hz : 1≤t
  · exact (Real.rpow_le_rpow_of_exponent_le hz hm').trans (by simpa only [Real.rpow_one] using ht6)
  · apply (Real.rpow_le_rpow_of_exponent_ge ht (lt_of_not_ge hz).le hm).trans
    rw [Real.rpow_neg_one,←one_div]; apply (div_le_iff₀ ht).mpr; linarith

theorem factor_mul (μ : ℝ) {p p' q : Point} (hp : p∈KWMW272.Slab)
    (hp' : p'∈KWMW272.Slab) (hq : q∈KWMW272.Slab) :
    factor μ p q = factor μ p p' * factor μ p' q := by
  have h := rS_pos hp.1 hp.2
  have h' := rS_pos hp'.1 hp'.2
  have hs := rS_pos hq.1 hq.2
  unfold factor
  rw [←Real.mul_rpow (div_pos h' h).le (div_pos hs h').le]
  congr 1
  field_simp
  ring

theorem common_heights {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5)
    {p p' q : Point} (hp : p∈KWMW272.Slab) (hδ : rT p p' ≤ (1/1024)*p 3)
    (hm : near ζ i p q≠0 ∨ near ζ i p' q≠0) :
    p 3/2≤p' 3 ∧ p' 3 ≤ 2*q 3 ∧ q 3≤2*p' 3 ∧ rT p q≤p 3 := by
  have hd := (radius_coords p p').2
  obtain ⟨hd1,hd2⟩ := abs_le.mp (hd.trans hδ)
  have hy := hp.1
  have hy' : 0<p' 3 := by linarith
  rcases hm with h|h
  · have hnear := (div_lt_iff₀ hy).mp (near_support hζ i p q h).2
    obtain ⟨h1,h2⟩ := abs_le.mp (radius_coords p q).2
    refine ⟨by linarith,by linarith,by linarith,by linarith⟩
  · have hnear := (div_lt_iff₀ hy').mp (near_support hζ i p' q h).2
    obtain ⟨h1,h2⟩ := abs_le.mp (radius_coords p' q).2
    have ht := radius_triangle p p' q
    refine ⟨by linarith,by linarith,by linarith,by linarith⟩

end Input3WeightedNear
