import Input3ExteriorEntries
import Input3UniformFarCore
import Input3SourceFubini
import Input3SourceCentering
open scoped BigOperators
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3SourceBand Input3HolderRadial Input3SeparatedKernel CubeOrthogonality1160
open private Input3SourceBand.reflect_cube from Input3SourceCentering
set_option autoImplicit false
noncomputable section
namespace Input3ExteriorPhysical

theorem measurable (i : Fin 5) (p : Point) : Measurable (physical i p) := by
  classical
  let S := {q : Point | Guard p q}
  have hc : ContinuousOn (physical i p) S := (Input3PhysicalKernel.continuousOn i).comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ h => h)
  have h := hc.measurable_piecewise (continuousOn_const (c := (0 : KWFmu370.St →L[ℝ] KWFmu370.St))) (guardSection_measurable p)
  convert h using 1
  funext q; by_cases hq : Guard p q <;> simp [S,piecewise,hq,offGuard]

theorem whole_cube :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (p : Point), p∈KWMW272.Slab → ∀ s : ℝ,
      0<s → s<4 → (2*s≤p 3 ∨ 2*p 3≤s) →
      (∫ r in Input3SourceModes.Dcell, ‖physical i p (pt r s)‖) ≤ C*(min (p 3) s/max (p 3) s) := by
  obtain ⟨C,hC,H⟩ := Input3ExteriorEntries.entry_integral
  refine ⟨576*C,by positivity,?_⟩
  intro i p hp s hs hs4 hor
  have hn : p 3≠s := by rcases hor with h|h <;> linarith [hp.1]
  let g (r : Space) := ‖physical i p (pt r s)‖
  have hG (r : Space) : Guard p (pt r s) :=
    ⟨hp,(pt_slab _ _).mpr ⟨hs,hs4⟩,(guard_iff _ _).mpr (Or.inr (by simpa only [pt_height] using hn))⟩
  have hcg : Continuous g := continuous_iff_continuousOn_univ.mpr (((Input3PhysicalKernel.continuousOn i).comp
    (continuous_const.prodMk (continuous_pt.comp (continuous_const.prodMk continuous_id))).continuousOn
    (fun r _ => hG r)).norm)
  have hpg (r : Space) (j : Fin 3) : g (r+Pi.single j 6)=g r := by
    simp only [g,pt_add,(periodic i p (pt r s) j).1]
  have he := Input3CubeTorus.cube_translate (fun r => (g r:ℂ)) (Complex.continuous_ofReal.comp hcg)
    (fun r j => congrArg Complex.ofReal (hpg r j)) (horizontal p)
  rw [integral_complex_ofReal,integral_complex_ofReal] at he
  have h2 := Input3SourceBand.reflect_cube (fun r => g (r+horizontal p))
  rw [←Input3SourceModes.cube_eq_Dcell]
  change (∫ r in Q 3, g r)≤_
  rw [←Complex.ofReal_injective he,←h2]
  let a (k l : Fin 24) (r : Space) := ‖kernel i (p 3) s r k l‖
  have bound (r : Space) : g (-r+horizontal p) ≤ ∑ k, ∑ l, a k l r := by
    let q := pt (-r+horizontal p) s
    have hq : q 3=s := pt_height _ _
    have hd : disp p q=r := by ext j; simp [q,pt,disp,horizontal,Fin.snoc_castSucc]
    apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun l _ => norm_nonneg _)))
    intro u
    change ‖physical i p q u‖≤_
    rw [←KWXprimeU0.norm_flat (physical i p q u),flat_action i p q (hG _),hd,hq]
    refine (flat_bound _ _ (fun k l => a k l r) (fun _ _ => Complex.abs_re_le_norm _) (le_of_eq (KWXprimeU0.norm_flat u))).trans_eq ?_
    simp only [Finset.sum_mul,a]
  have hai (k l : Fin 24) := integrableOn_Q_of_continuous 3 (Input3LocalFourierL2.kernel_cont i hp.1 hp.2 hs hs4 hn k l).norm
  have hag : IntegrableOn (fun r : Space => g (-r+horizontal p)) (Q 3) :=
    integrableOn_Q_of_continuous 3 (hcg.comp (continuous_neg.add continuous_const))
  apply (integral_mono hag (integrable_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hai k l))) bound).trans
  rw [integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hai k l))]
  simp_rw [integral_finset_sum _ (fun l _ => hai _ l)]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => Finset.sum_le_sum (s:=Finset.univ) (fun l _ => H i (p 3) s hp.1 hp.2 hs hs4 hor k l))
  simpa using hh.trans_eq (by simp; ring)

end Input3ExteriorPhysical
