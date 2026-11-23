import Input3SourceModeTerm
import Input3WeightedModes
import Input3PhysicalDataCoefficients

open KWTargetPerturbation GmOffDiagSym159 Input3SeparatedKernel Input3ModeJump
open Input3PhysicalKernel Input3SourceCutoffs Input3SourceModes
open MeasureTheory Set CubeOrthogonality1160
open scoped Matrix
set_option autoImplicit false
noncomputable section
namespace Input3FiniteSourceAction

theorem entry_product (i : Fin 5) (n : Lattice) {y : ℝ} (hy : 0 < y) (hy4 : y < 4)
    {g : ℝ → ℂ} (hm : AEStronglyMeasurable g (volume.restrict (Ioo (0:ℝ) 4))) {D : ℝ}
    (hd : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 4), ‖g s‖ ≤ D) (k l : Fin 24) :
    IntegrableOn (fun s => (((s⁻¹:ℝ):ℂ)*coeff i y s n k l) * g s) (Ioo 0 4) := by
  obtain ⟨B,_,hB⟩ := mode_bound i n hy hy4
  have hc : IntegrableOn (fun _ : ℝ => B*D) (Ioo (0:ℝ) 4) := by
    apply integrableOn_const.mpr
    right
    exact (measure_mono (Ioo_subset_Icc_self (a := (0:ℝ)) (b := 4))).trans_lt isCompact_Icc.measure_lt_top
  apply hc.mono' ((mode_measurable i n hy k l).mul hm)
  filter_upwards [hd,ae_restrict_mem measurableSet_Ioo] with s h hs
  change ‖(((s⁻¹:ℝ):ℂ)*coeff i y s n k l)*g s‖ ≤ B*D
  rw [norm_mul]
  exact mul_le_mul (hB s hs k l) h (norm_nonneg _) (le_trans (norm_nonneg _) (hB s hs k l))

theorem term_integrable (S : Finset Lattice) (c : Lattice → ℝ → Fin 24 → ℂ) (h : Point → KWFmu370.St)
    (hc : ContinuousOn h KWMW272.Slab) {C : ℝ} (hR : KWFprime255.RhoBound C h) (i : Fin 5)
    {y : ℝ} (hy : 0 < y) (hy4 : y < 4) {n : Lattice} (hn : n ∈ S) (k : Fin 24)
    (hfin : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 4), ∀ᵐ z ∂volume.restrict Dcell,
       ∀ l, coord l (h (pt z s)) = ∑ n ∈ S, c n s l * phase 3 n z) :
    IntegrableOn (modeTerm i n y (c n) k) (Ioo 0 4) := by
  have he : modeTerm i n y (c n) k = fun s => ∑ l : Fin 24, (((s⁻¹:ℝ):ℂ)*coeff i y s n k l) * c n s l := by
    funext s; simp only [modeTerm,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
  rw [he]
  apply integrable_finset_sum
  intro l _
  obtain ⟨D,_,hb⟩ := coefficient_bounded h hR n l
  have e := recover S c h hn l hfin
  apply entry_product i n hy hy4 ((coefficient_measurable h hc n l).congr e) (D := D)
  filter_upwards [e,ae_restrict_mem measurableSet_Ioo] with s hs hm using hs ▸ hb s hm

/-- The finite spectral formula, with each separate mode absolutely integrable,
on the literal 920 physical source. The contact is local, with coefficient +1. -/
theorem spectral_action (S : Finset Lattice) (c : Lattice → ℝ → Fin 24 → ℂ) (h : Point → KWFmu370.St)
    (hc : ContinuousOn h KWMW272.Slab) (hP : KWGraph545.PeriodicInterior 0 h) {C : ℝ}
    (hC : 0 ≤ C) (hR : KWFprime255.RhoBound C h) (i : Fin 5) (x : Tangent) (y : ℝ)
    (hp : pt x y ∈ KWMW268.Q0box 0) (k : Fin 24)
    (hfin : ∀ᵐ s ∂volume.restrict (Ioo (0:ℝ) 4), ∀ᵐ z ∂volume.restrict Dcell,
       ∀ l, coord l (h (pt z s)) = ∑ n ∈ S, c n s l * phase 3 n z) :
    (∀ n ∈ S, IntegrableOn (modeTerm i n y (c n) k) (Ioo 0 4)) ∧
    coord k (action i h (pt x y)) = (if i=4 then coord k (h (pt x y)) else 0) +
      ∑ n ∈ S, phase 3 n x * ∫ s in Ioo (0:ℝ) 4, modeTerm i n y (c n) k s := by
  have hs := (pt_slab x y).1 (show pt x y ∈ KWMW272.Slab from hp.2)
  have hI (n : Lattice) (hn : n ∈ S) := term_integrable S c h hc hR i hs.1 hs.2 hn k hfin
  refine ⟨hI,?_⟩
  rw [(finite_action S c h hc hP hC hR i x y hp k hfin).2]
  congr 1
  have he (s : ℝ) : raw S c i y x k s = ∑ n ∈ S, phase 3 n x * modeTerm i n y (c n) k s := by
    rw [raw,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun n _ => by unfold modeTerm; ring)
  simp_rw [he]
  rw [integral_finset_sum S (fun n hn => (hI n hn).const_mul _)]
  simp only [integral_const_mul]

end Input3FiniteSourceAction
