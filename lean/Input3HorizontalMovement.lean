import Input3MovingJoin
import Input3HorizontalTail
import Input3MovingGeometry
open MeasureTheory Set Filter KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3SourceModes Input3SourceBand Input3HolderRadial
open MWLitSmoothCutoffAdmissibility1197 Input3HorizontalPath
set_option autoImplicit false
noncomputable section
namespace Input3HorizontalMovement

noncomputable def distance (ζ : ℝ → ℝ) (i : Fin 5) (p b : Point) :=
  ∫ q, ‖far ζ i p q-far ζ i b q‖ ∂sourceMeasure

theorem triangle {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5) {p b c : Point}
    (hp : p∈KWMW272.Slab) (hb : b∈KWMW272.Slab) (hc : c∈KWMW272.Slab) :
    distance ζ i p c ≤ distance ζ i p b+distance ζ i b c := by
  obtain ⟨_,_,H⟩ := Input3MovingFarIntegrability.pairs hζ
  have hi := (H i p b hp hb).1
  have hj := (H i b c hb hc).1
  unfold distance
  rw [←integral_add hi hj]
  apply integral_mono (H i p c hp hc).1 (hi.add hj)
  intro q
  simpa only [dist_eq_norm] using dist_triangle (far ζ i p q) (far ζ i b q) (far ζ i c q)

theorem axis {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ C : ℝ, 0<C ∧
    ∀ (i : Fin 5) (j : Fin 3) (p : Point), p∈KWMW272.Slab → ∀ {a w : ℝ}, 0<w → w≤p 3/2048 → |a|≤w →
    distance ζ i p (step p j a 1)≤C*(w/p 3)^(1/3:ℝ) := by
  obtain ⟨A,hA,H⟩ := Input3MovingJoin.bound hζ
  obtain ⟨D,hD,J⟩ := Input3HorizontalTail.estimate hζ
  refine ⟨A+D,by positivity,?_⟩
  intro i j p hp a w hw hsmall ha
  have hg : rT p (step p j a 1)≤2*w := by
    have h := radius_bound p j a (show (0:ℝ)∈Icc (0:ℝ) 1 by constructor <;> norm_num)
    rw [zero,radius_symm] at h
    linarith
  obtain ⟨hi,ho⟩ := J i j p hp hw hsmall ha
  exact H i hp (slab hp j a 1) hw hsmall hg hi ho

theorem across {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ C : ℝ, 0<C ∧
    ∀ (i : Fin 5) (p b : Point), p∈KWMW272.Slab → ∀ {w : ℝ}, 0<w → w≤p 3/2048 → dist b p≤w →
    distance ζ i p (Function.update b 3 (p 3))≤C*(w/p 3)^(1/3:ℝ) := by
  obtain ⟨A,hA,H⟩ := axis hζ
  refine ⟨3*A,by positivity,?_⟩
  intro i p b hp w hw hsmall hdist
  let a (j : Fin 3) := b j.castSucc-p j.castSucc
  let x₁ := step p 0 (a 0) 1
  let x₂ := step x₁ 1 (a 1) 1
  let x₃ := step x₂ 2 (a 2) 1
  have h₁ : x₁∈KWMW272.Slab := slab hp .. 
  have h₂ : x₂∈KWMW272.Slab := slab h₁ ..
  have h₃ : x₃∈KWMW272.Slab := slab h₂ ..
  have h₁y : x₁ 3=p 3 := height .. 
  have h₂y : x₂ 3=p 3 := (height ..).trans h₁y
  have hab (j : Fin 3) : |a j|≤w := (Real.dist_eq ..) ▸ (dist_le_pi_dist b p j.castSucc).trans hdist
  have b₁ := H i 0 p hp hw hsmall (hab 0)
  have b₂ := H i 1 x₁ h₁ hw (h₁y.symm ▸ hsmall) (hab 1)
  have b₃ := H i 2 x₂ h₂ hw (h₂y.symm ▸ hsmall) (hab 2)
  have t₁ := triangle hζ i hp h₁ h₂
  have t₂ := triangle hζ i hp h₂ h₃
  rw [h₁y] at b₂
  rw [h₂y] at b₃
  rw [←Input3MovingGeometry.recover p b]
  change distance ζ i p x₃≤_
  change distance ζ i p x₁≤_ at b₁
  change distance ζ i x₁ x₂≤_ at b₂
  change distance ζ i x₂ x₃≤_ at b₃
  linarith only [t₁,t₂,b₁,b₂,b₃]

end Input3HorizontalMovement
