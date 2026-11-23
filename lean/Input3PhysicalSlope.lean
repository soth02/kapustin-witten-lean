import Input3SlopeBox
import Input3SlopeWrap
import Input3SlopeWeights
import Input3PhysicalIdentification

open KWTargetPerturbation Input3PhysicalKernel Input3Shell Set
open MWLitSmoothCutoffAdmissibility1197
set_option autoImplicit false
noncomputable section
namespace Input3NearSlope

def RawSize (S : ℝ) : Prop := ∀ (i : Fin 5) (p q : Point), Guard p q → rT p q ≤ p 3/16 →
    ‖physical i p q‖ ≤ S*sizeWeight i (p 3) (rT p q)

def RawSlope (G : ℝ) : Prop := ∀ (i : Fin 5) (p q : Point), Guard p q → rT p q ≤ p 3/16 →
    p 3 ≠ q 3 → ∀ j : Fin 4,
    DifferentiableAt ℝ (fun t : ℝ => physical i (Function.update p j t) q) (p j) ∧
    ‖deriv (fun t : ℝ => physical i (Function.update p j t) q) (p j)‖ ≤ G*slopeWeight i (p 3) (rT p q)

/-- Integrate the four unequal-height bounds in one lifted chart of the actual physical kernel. -/
theorem uncut_increment {G : ℝ} (hG : 0≤G) (hgrad : RawSlope G)
    (i : Fin 5) {p p' q : Point} (hp : p ∈ KWMW272.Slab)
    (hp' : p' ∈ KWMW272.Slab) (hq : q ∈ KWMW272.Slab)
    (hd : 0<rT p p') (hsmall : rT p p' ≤ (1/1024)*p 3) (hsep : 4*rT p p' ≤ rT p q)
    (hactive : rT p q ≤ p 3/32 ∨ rT p' q ≤ p' 3/32) :
    ‖physical i p q-physical i p' q‖ ≤ 8192*G*slopeWeight i (p 3) (rT p q)*rT p p' := by
  obtain ⟨b,hb,hdist,hmat,_⟩ := wrapped_endpoint p p' q i
  let d := rT p p'
  let l := fun j : Fin 4 => if j=3 then max 0 (p j-(3/2)*d) else p j-(3/2)*d
  let u := fun j : Fin 4 => if j=3 then min 4 (p j+(3/2)*d) else p j+(3/2)*d
  have mem (v : Point) (hv : v ∈ KWMW272.Slab) (hv' : dist v p ≤ d) : v ∈ box l u := by
    intro j
    have dh := (dist_le_pi_dist v p j).trans hv'
    rw [Real.dist_eq] at dh
    obtain ⟨h₁,h₂⟩ := abs_le.mp dh
    change 0<d at hd
    by_cases hj : j=3
    · subst j
      exact ⟨max_lt hv.1 (by linarith),lt_min hv.2 (by linarith)⟩
    · simp only [l,u,if_neg hj]; exact ⟨by linarith, by linarith⟩
  have hbox (z : Point) (hz : z ∈ box l u) : z ∈ KWMW272.Slab ∧ dist z p ≤ (3/2)*d := by
    have hy := hz 3
    simp only [l,u,if_pos rfl,max_lt_iff,lt_min_iff] at hy
    refine ⟨⟨hy.1.1,hy.2.1⟩,(dist_pi_le_iff (by dsimp [d]; positivity)).mpr ?_⟩
    intro j
    have hj := hz j
    rw [Real.dist_eq]
    apply abs_le.mpr
    by_cases he : j=3
    · subst j; exact ⟨by linarith [hy.1.2],by linarith [hy.2.2]⟩
    · simp only [l,u,if_neg he] at hj; exact ⟨by linarith [hj.1],by linarith [hj.2]⟩
  have hg (z : Point) (hz : z ∈ box l u) := path_radii hp hd hsmall hsep hactive (hbox z hz).2
  have guard (z : Point) (hz : z ∈ box l u) : Guard z q := ⟨(hbox z hz).1,hq,(hg z hz).2.1.ne'⟩
  have hc : ContinuousOn (fun x => physical i x q) (box l u) :=
    (Input3PhysicalKernel.continuousOn i).comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x hx => guard x hx)
  let W := slopeWeight i (p 3) (rT p q)
  have hW : 0≤W := slope_nonneg i hp.1.le (Real.sqrt_nonneg _)
  have ha : p ∈ box l u := mem _ hp (by simpa [d] using hd.le)
  have hbb : b ∈ box l u := mem _ ⟨hb ▸ hp'.1,hb ▸ hp'.2⟩ hdist
  have bound := box_bound (s:=q 3) (L:=2048*G*W) (by positivity) hc (fun z hz hne j => by
    obtain ⟨hD,hB⟩ := hgrad i z q (guard z hz) (hg z hz).2.2.1 hne j
    refine ⟨hD,hB.trans ?_⟩
    have ht := compare_slope i hp.1 (by linarith : 0 < rT p q)
      (hg z hz).2.2.2.2.1 (hg z hz).1
    change _ ≤ 2048*W at ht
    nlinarith only [mul_le_mul_of_nonneg_left ht hG]) ha hbb
  rw [← hmat,← dist_eq_norm,dist_comm]
  exact bound.trans ((mul_le_mul_of_nonneg_left hdist (by positivity)).trans_eq (by dsimp [W];ring))

end Input3NearSlope
