import Input3MovingEntries
import Input3FarCutoff
import Input3SourceCentering
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3SourceBand Input3HolderRadial Input3SeparatedKernel CubeOrthogonality1160
open private Input3SourceBand.reflect_cube from Input3SourceCentering
open scoped Matrix
open Input3NearSlope
set_option autoImplicit false
noncomputable section
namespace Input3MovingTorus

theorem centered_integral (p : Point) {g : Space → ℝ} (hg : Continuous g)
    (hper : ∀ r (j : Fin 3), g (r+Pi.single j 6)=g r) :
    (∫ r in Input3SourceModes.Dcell, g r)=∫ r in Q 3, g (-r+horizontal p) := by
  have he := Input3CubeTorus.cube_translate (fun x => (g x : ℂ)) (Complex.continuous_ofReal.comp hg)
    (fun x j => congrArg Complex.ofReal (hper x j)) (horizontal p)
  rw [integral_complex_ofReal,integral_complex_ofReal] at he
  rw [←Input3SourceModes.cube_eq_Dcell,←Complex.ofReal_injective he]
  exact (Input3SourceBand.reflect_cube (fun r => g (r+horizontal p))).symm

theorem radial_matrix (p : Point) (s : ℝ) {e : ℝ} (he : 0≤e)
    {G : Space → Input3Shell.Op} (hG : Continuous G) (hper : ∀ r j, G (r+Pi.single j 6)=G r)
    (F : Fin 24 → Fin 24 → Space → ℂ) (hF : ∀ k l, Continuous (F k l))
    (hmat : ∀ r, G (-r+horizontal p) = GmLiftAssy269.liftL269 (fun k l => (F k l r).re))
    {B : ℝ} (hB : ∀ k l, (∫ r in Q 3, (‖r‖+|p 3-s|)^e*‖F k l r‖)≤B) :
    (∫ r in Input3SourceModes.Dcell, (rT p (pt r s))^e*‖G r‖)≤576*(2:ℝ)^e*B := by
  let g (r : Space) := (rT p (pt r s))^e*‖G r‖
  have hpt : Continuous (fun r : Space => pt r s) := continuous_pt.comp (continuous_const.prodMk continuous_id)
  have hcg : Continuous g := ((((Input3FarCutoff.continuous_radius p).comp hpt).rpow_const (fun _ => Or.inr he)).mul hG.norm)
  have hpg (r : Space) (j : Fin 3) : g (r+Pi.single j 6)=g r := by
    simp only [g,pt_add,hper,(GmLiftGeom268.rT_shift268 (by norm_num) rT (fun _ _ => rfl) p (pt r s) j).1]
  change (∫ r in Input3SourceModes.Dcell,g r)≤_
  rw [centered_integral p hcg hpg]
  let w (r : Space) := (‖r‖+|p 3-s|)^e
  let a (k l : Fin 24) (r : Space) := w r*‖F k l r‖
  have hw (r : Space) : 0≤w r := Real.rpow_nonneg (by positivity) _
  have hn (r : Space) : ‖G (-r+horizontal p)‖≤∑ k,∑ l,‖F k l r‖ := by
    rw [hmat]
    apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => norm_nonneg _)
    intro u
    rw [←KWXprimeU0.norm_flat (GmLiftAssy269.liftL269 _ u)]
    change ‖KWXprimeU0.flat (KWXprimeU0.flat.symm ((fun k l => (F k l r).re : Matrix (Fin 24) (Fin 24) ℝ) *ᵥ (KWXprimeU0.flat u)))‖≤_
    rw [LinearEquiv.apply_symm_apply]
    exact (flat_bound _ _ (fun k l => ‖F k l r‖) (fun k l => Complex.abs_re_le_norm _) (le_of_eq (KWXprimeU0.norm_flat u))).trans_eq (by simp only [Finset.sum_mul])
  have hb (r : Space) : g (-r+horizontal p)≤(2:ℝ)^e*∑ k, ∑ l, a k l r := by
    have hr := Real.rpow_le_rpow (show 0≤rT p (pt (-r+horizontal p) s) from Real.sqrt_nonneg _) (Input3FarCutoff.centered p s r) he
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hr
    apply (mul_le_mul hr (hn r) (norm_nonneg _) (mul_nonneg (by positivity) (hw r))).trans_eq
    simp only [a,w,Finset.mul_sum,mul_assoc]
  have hai (k l : Fin 24) : IntegrableOn (a k l) (Q 3) :=
    integrableOn_Q_of_continuous 3 (((continuous_norm.add continuous_const).rpow_const (fun _ => Or.inr he)).mul (hF k l).norm)
  have hsum := integrable_finset_sum Finset.univ (fun k _ => integrable_finset_sum Finset.univ (fun l _ => hai k l))
  apply (integral_mono (integrableOn_Q_of_continuous 3 (hcg.comp (continuous_neg.add continuous_const))) (hsum.const_mul ((2:ℝ)^e)) hb).trans
  rw [integral_const_mul,integral_finset_sum _ (fun k _ => integrable_finset_sum _ (fun l _ => hai k l))]
  simp_rw [integral_finset_sum _ (fun l _ => hai _ l)]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => Finset.sum_le_sum (s:=Finset.univ) (fun l _ => hB k l))
  apply (mul_le_mul_of_nonneg_left h (show 0≤(2:ℝ)^e by positivity)).trans_eq
  simp; ring

end Input3MovingTorus
