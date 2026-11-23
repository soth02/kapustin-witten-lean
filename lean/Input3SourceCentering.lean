import Input3CenteredSubtraction
import Input3CubeIntegration
import Mathlib.MeasureTheory.Group.Integral

set_option autoImplicit false
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3HolderRadial
open scoped BigOperators
namespace Input3SourceBand

private theorem reflect_cube (g : Space → ℝ) :
    ∫ r in CubeOrthogonality1160.Q 3, g (-r) = ∫ r in CubeOrthogonality1160.Q 3, g r := by
  let Q := CubeOrthogonality1160.Q 3
  have href (r : Space) : -r ∈ Q ↔ r ∈ Q := by
    constructor <;> intro h i <;> have hi := h i <;>
      simp only [Pi.neg_apply] at * <;> constructor <;> linarith [hi.1,hi.2]
  have he (r : Space) : Q.indicator g (-r) = Q.indicator (fun z => g (-z)) r := by
    by_cases h : r ∈ Q
    · rw [indicator_of_mem ((href r).mpr h),indicator_of_mem h]
    · rw [indicator_of_not_mem (mt (href r).mp h),indicator_of_not_mem h]
  have h := integral_neg_eq_self (Q.indicator g) volume
  have hQ : MeasurableSet Q := CubeOrthogonality1160.measurableSet_Q 3
  simpa only [he,integral_indicator hQ] using h

theorem pt_add (x : Space) (s : ℝ) (j : Fin 3) :
    pt (x+Pi.single j 6) s = pt x s + Pi.single j.castSucc 6 := by
  ext i
  refine Fin.lastCases ?_ (fun k => ?_) i
  · change pt _ s 3 = pt x s 3 + (Pi.single j.castSucc 6 : Point) (Fin.last 3)
    rw [pt_height,pt_height,Pi.single_eq_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last j)),add_zero]
  · simp [pt,Pi.single_apply]

theorem centered_norm_integral (i : Fin 5) {h : Point → KWFmu370.St}
    (hcont : ContinuousOn h KWMW272.Slab) (hper : KWGraph545.PeriodicInterior 0 h)
    {p : Point} (hp : p ∈ KWMW272.Slab) {s : ℝ} (hs : 0 < s) (hs4 : s < 4) (hne : p 3 ≠ s) :
    (∫ r in CubeOrthogonality1160.Q 3, ‖psi i h p (pt r s)‖) =
      ∫ r in CubeOrthogonality1160.Q 3, ‖psi i h p (centered p s r)‖ := by
  let g (r : Space) := ‖psi i h p (pt r s)‖
  have hpt : Continuous (fun r : Space => pt r s) := continuous_pt.comp (continuous_const.prodMk continuous_id)
  have hG (r : Space) : Guard p (pt r s) :=
    ⟨hp,(pt_slab _ _).mpr ⟨hs,hs4⟩,(guard_iff _ _).mpr (Or.inr (by simpa only [pt_height] using hne))⟩
  have hcg : Continuous g := continuous_iff_continuousOn_univ.mpr (((psi_continuousOn i h hcont p).comp
    hpt.continuousOn (fun r _ => hG r)).norm)
  have hpg (r : Space) (j : Fin 3) : g (r+Pi.single j 6) = g r := by
    have hper' : h (pt r s+Pi.single j.castSucc 6) = h (pt r s) := by
      simpa only [KWMW268.a,Nat.cast_zero,zero_add,show (2:ℝ)*3=6 by norm_num] using
        hper (pt r s) (hG r).2.1 j
    simp only [g,pt_add,psi,(periodic i p (pt r s) j).1,hper']
  have he := Input3CubeTorus.cube_translate (fun x => (g x : ℂ))
    (Complex.continuous_ofReal.comp hcg) (fun x j => congrArg Complex.ofReal (hpg x j)) (horizontal p)
  rw [integral_complex_ofReal,integral_complex_ofReal] at he
  have h1 := Complex.ofReal_injective he
  have h2 := reflect_cube (fun r => g (r+horizontal p))
  change (∫ r in CubeOrthogonality1160.Q 3, g r) = ∫ r in CubeOrthogonality1160.Q 3, g (horizontal p-r)
  calc
    _ = ∫ r in CubeOrthogonality1160.Q 3, g (r+horizontal p) := h1.symm
    _ = _ := by simpa only [sub_eq_add_neg,add_comm] using h2.symm

end Input3SourceBand
