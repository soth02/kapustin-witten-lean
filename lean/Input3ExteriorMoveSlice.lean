import Input3ExteriorMoveNormal
import Input3ExteriorMoveAxis
import Input3MovingAssembly
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3SourceModes Input3SourceBand Input3HolderRadial MWLitSmoothCutoffAdmissibility1197 Input3HorizontalPath
set_option autoImplicit false
noncomputable section
namespace Input3ExteriorMove

theorem normal {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ C : ℝ, 0≤C ∧ ∀ (i : Fin 5) (x : Space) {y Y w s : ℝ},
    0<y → y<4 → 0<Y → Y<4 → 0<w → w≤y/2048 → |Y-y|≤w → 0<s → s<4 → (2*s≤y ∨ 2*y≤s) →
    distance ζ i s (pt x y) (pt x Y)≤C*(w/y)*(min y s/max y s) := by
  obtain ⟨A,hA,H⟩ := normal_segment
  refine ⟨6*A,by positivity,?_⟩
  intro i x y Y w s hy hy4 hY hY4 hw hsmall hdel hs hs4 hc
  have hr := (scale hy hs hc).1
  have hfar : 2*|Y-y| < |y-s| := by linarith [le_max_left y s]
  have hhy : |Y-y|≤y/1024 := by linarith
  have hh := H i x y Y s hy hy4 hY hY4 hs hs4 hhy hfar
  have eq (r : Space) : ‖far ζ i (pt x y) (pt r s)-far ζ i (pt x Y) (pt r s)‖=‖physical i (pt x y) (pt r s)-physical i (pt x Y) (pt r s)‖ := by
    rw [(cut_eq hζ hy hs hc (z:=pt x y) (by rw [pt_height,sub_self,abs_zero];linarith) (pt_height r s) i).1,
      (cut_eq hζ hy hs hc (z:=pt x Y) (by simpa only [pt_height] using hhy) (pt_height r s) i).1]
  unfold distance
  simp_rw [eq];apply hh.trans
  have sc := normal_scale hy hs hc
  have hn : 0≤(y⁻¹+|y-s|⁻¹)*min y s*|y-s|⁻¹ := by positivity
  have ans := mul_le_mul_of_nonneg_left (mul_le_mul hdel sc hn hw.le) hA
  convert ans using 1 <;> ring

theorem horizontal {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ C : ℝ, 0<C ∧
    ∀ (i : Fin 5) (p b : Point), p∈KWMW272.Slab → ∀ {w s : ℝ}, 0<w → w≤p 3/2048 → dist b p≤w → 0<s → s<4 →
    (2*s≤p 3 ∨ 2*p 3≤s) → distance ζ i s p (Function.update b 3 (p 3))≤C*(w/p 3)*(min (p 3) s/max (p 3) s) := by
  obtain ⟨A,hA,H⟩ := axis hζ
  refine ⟨3*A,by positivity,?_⟩
  intro i p b hp w s hw hsmall hdist hs hs4 hc
  let a (j : Fin 3) := b j.castSucc-p j.castSucc
  let x₁ := step p 0 (a 0) 1
  let x₂ := step x₁ 1 (a 1) 1
  let x₃ := step x₂ 2 (a 2) 1
  have h₁ : x₁∈KWMW272.Slab := slab hp ..
  have h₂ : x₂∈KWMW272.Slab := slab h₁ ..
  have h₃ : x₃∈KWMW272.Slab := slab h₂ ..
  have e₁ : x₁ 3=p 3 := height ..
  have e₂ : x₂ 3=p 3 := (height ..).trans e₁
  have e₃ : x₃ 3=p 3 := (height ..).trans e₂
  have hn : p 3≠s := sub_ne_zero.mp (abs_pos.mp (scale hp.1 hs hc).2)
  have hab (j : Fin 3) : |a j|≤w := (Real.dist_eq ..) ▸ (dist_le_pi_dist b p j.castSucc).trans hdist
  have b₁ := H i 0 p hp hw hsmall (hab 0) hs hs4 hc
  have b₂ := H i 1 x₁ h₁ hw (e₁.symm ▸ hsmall) (hab 1) hs hs4 (e₁.symm ▸ hc)
  have b₃ := H i 2 x₂ h₂ hw (e₂.symm ▸ hsmall) (hab 2) hs hs4 (e₂.symm ▸ hc)
  have t₁ := triangle hζ i hs hs4 hp h₁ h₂ hn (e₁.symm ▸ hn) (e₂.symm ▸ hn)
  have t₂ := triangle hζ i hs hs4 hp h₂ h₃ hn (e₂.symm ▸ hn) (e₃.symm ▸ hn)
  rw [e₁] at b₂
  rw [e₂] at b₃
  rw [←Input3MovingGeometry.recover p b]
  change distance ζ i s p x₃≤_
  change distance ζ i s p x₁≤_ at b₁
  change distance ζ i s x₁ x₂≤_ at b₂
  change distance ζ i s x₂ x₃≤_ at b₃
  linarith only [t₁,t₂,b₁,b₂,b₃]

theorem complete {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (p p' : Point),
    p∈KWMW272.Slab → p'∈KWMW272.Slab → 0<rT p p' → rT p p'≤p 3/2048 → ∀ {s : ℝ}, 0<s → s<4 →
    (2*s≤p 3 ∨ 2*p 3≤s) → distance ζ i s p p'≤C*(rT p p'/p 3)*(min (p 3) s/max (p 3) s) := by
  obtain ⟨A,hA,H⟩ := horizontal hζ
  obtain ⟨B,hB,J⟩ := normal hζ
  refine ⟨A+B,by positivity,?_⟩
  intro i p p' hp hp' hd hsmall s hs hs4 hc
  let d := rT p p'
  let y := p 3
  obtain ⟨b,hby,hbp,hFar⟩ := Input3MovingGeometry.lift p p'
  have hb : b∈KWMW272.Slab := by change 0<b 3 ∧ b 3<4;rw [hby];exact hp'
  let m := Function.update b 3 y
  have hmy : m 3=y := Function.update_self _ _ _
  have hm : m∈KWMW272.Slab := by change 0<m 3 ∧ m 3<4;rw [hmy];exact hp
  have hlen : |b 3-y|≤d := (Real.dist_eq ..) ▸ (dist_le_pi_dist b p 3).trans hbp
  have hn : y≠s := sub_ne_zero.mp (abs_pos.mp (scale hp.1 hs hc).2)
  have hn' : b 3≠s := by
    intro e
    rw [e,abs_sub_comm] at hlen
    have hscale := (scale hp.1 hs hc).1
    change max y s/2≤|y-s| at hscale
    change d≤y/2048 at hsmall
    linarith [le_max_left y s,hp.1]
  have h₁ := H i p b hp hd hsmall hbp hs hs4 hc
  have h₂ := J i (Input3SourceBand.horizontal b) hp.1 hp.2 hb.1 hb.2 hd hsmall hlen hs hs4 hc
  rw [Input3MovingAssembly.updated,Input3MovingAssembly.same] at h₂
  have h := (triangle hζ i hs hs4 hp hm hb hn (hmy.symm ▸ hn) hn').trans (add_le_add h₁ h₂)
  have eq : distance ζ i s p b=distance ζ i s p p' := by unfold distance;simp only [hFar]
  rw [eq] at h
  exact h.trans_eq (by ring)

end Input3ExteriorMove
