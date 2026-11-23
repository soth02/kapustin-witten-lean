import Input3ComparableEntries
import Input3FarCutoff
import Input3SourceCentering
open scoped BigOperators
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3SourceBand Input3HolderRadial Input3SeparatedKernel CubeOrthogonality1160
open MWLitSmoothCutoffAdmissibility1197
open private Input3SourceBand.reflect_cube from Input3SourceCentering
set_option autoImplicit false
noncomputable section
namespace Input3ComparablePhysical

theorem whole_cube {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) :
    ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (p : Point), p∈KWMW272.Slab → ∀ s : ℝ,
      0<s → s<4 → max (p 3) s≤2*min (p 3) s → p 3≠s →
      (∫ r in Input3SourceModes.Dcell, ‖Input3Shell.far ζ i p (pt r s)‖) ≤ C*(p 3)^(-(1/3):ℝ)*(max (p 3) s)*|p 3-s|^(-(2/3):ℝ) := by
  obtain ⟨C,hC,H⟩ := Input3ComparableEntries.entry_integral
  refine ⟨576*(128:ℝ)^(1/3:ℝ)*C,by positivity,?_⟩
  intro i p hp s hs hs4 hor hn
  let g (r : Space) := ‖Input3Shell.far ζ i p (pt r s)‖
  have hG (r : Space) : Guard p (pt r s) :=
    ⟨hp,(pt_slab _ _).mpr ⟨hs,hs4⟩,(guard_iff _ _).mpr (Or.inr (by simpa only [pt_height] using hn))⟩
  have hphys : Continuous (fun r : Space => physical i p (pt r s)) := continuous_iff_continuousOn_univ.mpr (((Input3PhysicalKernel.continuousOn i).comp
    (continuous_const.prodMk (continuous_pt.comp (continuous_const.prodMk continuous_id))).continuousOn
    (fun r _ => hG r)))
  have hpt : Continuous (fun r : Space => pt r s) := continuous_pt.comp (continuous_const.prodMk continuous_id)
  have hcg : Continuous g := ((continuous_const.sub (hζ.1.continuous.comp (((Input3FarCutoff.continuous_radius p).comp hpt).div_const _))).smul hphys).norm
  have hpg (r : Space) (j : Fin 3) : g (r+Pi.single j 6)=g r := by
    simp only [g,Input3Shell.far,pt_add,(periodic i p (pt r s) j).1,(GmLiftGeom268.rT_shift268 (by norm_num) rT (fun _ _ => rfl) p (pt r s) j).1]
  have he := Input3CubeTorus.cube_translate (fun r => (g r:ℂ)) (Complex.continuous_ofReal.comp hcg)
    (fun r j => congrArg Complex.ofReal (hpg r j)) (horizontal p)
  rw [integral_complex_ofReal,integral_complex_ofReal] at he
  have h2 := Input3SourceBand.reflect_cube (fun r => g (r+horizontal p))
  rw [←Input3SourceModes.cube_eq_Dcell]
  change (∫ r in Q 3, g r)≤_
  rw [←Complex.ofReal_injective he,←h2]
  let a (k l : Fin 24) (r : Space) := ‖kernel i (p 3) s r k l‖
  let d := |p 3-s|
  let h (r : Space) := (‖r‖+d)^(1/3:ℝ)
  let K := (128:ℝ)^(1/3:ℝ)*(p 3)^(-(1/3):ℝ)
  have hK : 0≤K := by dsimp only [K]; have := hp.1; positivity
  have bound (r : Space) : ‖physical i p (pt (-r+horizontal p) s)‖ ≤ ∑ k, ∑ l, a k l r := by
    let q := pt (-r+horizontal p) s
    have hq : q 3=s := pt_height _ _
    have hd : disp p q=r := by ext j; simp [q,pt,disp,horizontal,Fin.snoc_castSucc]
    apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun l _ => norm_nonneg _)))
    intro u
    change ‖physical i p q u‖≤_
    rw [←KWXprimeU0.norm_flat (physical i p q u),flat_action i p q (hG _),hd,hq]
    refine (flat_bound _ _ (fun k l => a k l r) (fun _ _ => Complex.abs_re_le_norm _) (le_of_eq (KWXprimeU0.norm_flat u))).trans_eq ?_
    simp only [Finset.sum_mul,a]
  have hf (r : Space) : g (-r+horizontal p)≤K*∑ k, ∑ l, h r*a k l r := by
    let q := pt (-r+horizontal p) s
    change ‖(1-ζ (rT p q/p 3)) • physical i p q‖≤_
    apply (norm_smul_le (1-ζ (rT p q/p 3)) (physical i p q)).trans
    rw [Real.norm_eq_abs]
    have hc := Input3FarCutoff.mask hζ hp.1 (show 0≤‖r‖+|p 3-s| by positivity) (Input3FarCutoff.centered p s r)
    apply (mul_le_mul hc (bound r) (norm_nonneg _) (by change 0≤K*h r; dsimp [h]; have := abs_nonneg (p 3-s); positivity)).trans_eq
    simp only [Finset.mul_sum,K,h,d,mul_assoc]
  have hai (k l : Fin 24) : IntegrableOn (fun r => h r*a k l r) (Q 3) :=
    integrableOn_Q_of_continuous 3 (((continuous_norm.add continuous_const).rpow_const (fun _ => Or.inr (by norm_num))).mul (Input3LocalFourierL2.kernel_cont i hp.1 hp.2 hs hs4 hn k l).norm)
  have hsumi := integrable_finset_sum Finset.univ (fun k _ => integrable_finset_sum Finset.univ (fun l _ => hai k l))
  have hag : IntegrableOn (fun r : Space => g (-r+horizontal p)) (Q 3) :=
    integrableOn_Q_of_continuous 3 (hcg.comp (continuous_neg.add continuous_const))
  apply (integral_mono hag (hsumi.const_mul K) hf).trans
  rw [integral_const_mul,integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hai k l))]
  simp_rw [integral_finset_sum _ (fun l _ => hai _ l)]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => Finset.sum_le_sum (s:=Finset.univ) (fun l _ => H i (p 3) s hp.1 hp.2 hs hs4 hor hn k l))
  have hsum := mul_le_mul_of_nonneg_left hh hK
  apply hsum.trans_eq
  simp [K]; ring
end Input3ComparablePhysical
