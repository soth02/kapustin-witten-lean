import Input3HorizontalMovement
import Input3LastFarEstimate
open MeasureTheory Set Filter KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3SourceModes Input3SourceBand Input3HolderRadial
open MWLitSmoothCutoffAdmissibility1197 Input3HorizontalMovement
set_option autoImplicit false
noncomputable section
namespace Input3MovingAssembly

theorem same (p : Point) : pt (horizontal p) (p 3)=p := by
  ext u
  exact Fin.lastCases (by rfl) (fun j => by simp [pt,horizontal,Fin.snoc_castSucc]) u

theorem updated (b : Point) (y : ℝ) : pt (horizontal b) y=Function.update b 3 y := by
  ext u
  refine Fin.lastCases ?_ (fun j => ?_) u
  · change pt (horizontal b) y 3=Function.update b 3 y 3
    rw [pt_height,Function.update_self]
  · rw [Function.update_of_ne (show j.castSucc≠(3:Fin 4) from Fin.castSucc_ne_last j)];simp [pt,horizontal,Fin.snoc_castSucc]

theorem movement {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) {V : ℝ} (hV : 0≤V)
    (vert : ∀ (i : Fin 5) (x : Space) (y Y : ℝ), 0<y → y<4 → 0<Y → Y<4 →
      0 < |Y-y| → |Y-y|≤y/2048 →
      distance ζ i (pt x y) (pt x Y)≤V*(|Y-y|/y)^(1/3:ℝ)) :
    ∃ D : ℝ, 0<D ∧ Input3LastFarEstimate.Movement ζ (1/2048) D := by
  obtain ⟨A,hA,H⟩ := across hζ
  refine ⟨A+V,by positivity,?_⟩
  intro i p p' hp hp' hd hsmall
  let d := rT p p'
  let y := p 3
  have hy : 0<y := hp.1
  have hw : d≤y/2048 := by change rT p p'≤p 3/2048;linarith
  obtain ⟨b,hby,hbp,hFar⟩ := Input3MovingGeometry.lift p p'
  have hb : b∈KWMW272.Slab := by change 0<b 3 ∧ b 3<4;rw [hby];exact hp'
  let m := Function.update b 3 y
  have hmy : m 3=y := Function.update_self _ _ _
  have hm : m∈KWMW272.Slab := by change 0<m 3 ∧ m 3<4;rw [hmy];exact hp
  have H₁ := H i p b hp hd hw hbp
  change distance ζ i p m≤A*(d/y)^(1/3:ℝ) at H₁
  have ht : |b 3-y|≤d := (Real.dist_eq ..) ▸ (dist_le_pi_dist b p 3).trans hbp
  have H₂ : distance ζ i m b≤V*(d/y)^(1/3:ℝ) := by
    by_cases he : b 3=y
    · have em : m=b := by dsimp only [m];rw [←he,Function.update_eq_self]
      rw [em];simp only [distance,sub_self,norm_zero,integral_zero];exact mul_nonneg hV (Real.rpow_nonneg (div_nonneg hd.le hy.le) _)
    · have h := vert i (horizontal b) y (b 3) hp.1 hp.2 hb.1 hb.2 (abs_pos.mpr (sub_ne_zero.mpr he)) (ht.trans hw)
      rw [updated,same] at h
      exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hy.le) (div_le_div_of_nonneg_right ht hy.le) (by norm_num)) hV)
  have h := (triangle hζ i hp hm hb).trans (add_le_add H₁ H₂)
  change distance ζ i p p'≤(A+V)*(d/y)^(1/3:ℝ)
  have eq : distance ζ i p b=distance ζ i p p' := by unfold distance;simp only [hFar]
  rw [eq] at h
  exact h.trans_eq (by ring)

end Input3MovingAssembly
