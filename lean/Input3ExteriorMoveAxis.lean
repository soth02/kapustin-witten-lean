import Input3ExteriorMoveScales
import Input3HorizontalMovement
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3Shell Input3SourceModes Input3SourceBand Input3HolderRadial
open MWLitSmoothCutoffAdmissibility1197 Input3HorizontalPath
set_option autoImplicit false
noncomputable section
namespace Input3ExteriorMove

noncomputable def distance (ζ : ℝ → ℝ) (i : Fin 5) (s : ℝ) (p b : Point) :=
  ∫ r in Dcell, ‖far ζ i p (pt r s)-far ζ i b (pt r s)‖

theorem slice_int {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5) {s : ℝ}
    (hs : 0<s) (hs4 : s<4) {p b : Point} (hp : p∈KWMW272.Slab) (hb : b∈KWMW272.Slab) (hn : p 3≠s) (hm : b 3≠s) :
    IntegrableOn (fun r => ‖far ζ i p (pt r s)-far ζ i b (pt r s)‖) Dcell :=
  Input3MovingNormal.integrable_cell ((Input3MovingWindow.slice_cont hζ i hp hs hs4 hn).sub (Input3MovingWindow.slice_cont hζ i hb hs hs4 hm)).norm

theorem triangle {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) (i : Fin 5) {s : ℝ}
    (hs : 0<s) (hs4 : s<4) {p b c : Point} (hp : p∈KWMW272.Slab) (hb : b∈KWMW272.Slab) (hc : c∈KWMW272.Slab)
    (hn : p 3≠s) (hn' : b 3≠s) (hn'' : c 3≠s) : distance ζ i s p c≤distance ζ i s p b+distance ζ i s b c := by
  unfold distance
  rw [←integral_add (slice_int hζ i hs hs4 hp hb hn hn') (slice_int hζ i hs hs4 hb hc hn' hn'')]
  apply integral_mono (slice_int hζ i hs hs4 hp hc hn hn'') ((slice_int hζ i hs hs4 hp hb hn hn').add (slice_int hζ i hs hs4 hb hc hn' hn''))
  intro r
  simpa only [dist_eq_norm] using dist_triangle (far ζ i p (pt r s)) (far ζ i b (pt r s)) (far ζ i c (pt r s))

theorem axis {ζ : ℝ → ℝ} (hζ : ZetaAdmSmooth1197 ζ) : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (j : Fin 3) (p : Point),
    p∈KWMW272.Slab → ∀ {a w s : ℝ}, 0<w → w≤p 3/2048 → |a|≤w → 0<s → s<4 →
    (2*s≤p 3 ∨ 2*p 3≤s) →
    distance ζ i s p (step p j a 1)≤C*(w/p 3)*(min (p 3) s/max (p 3) s) := by
  obtain ⟨A,hA,H⟩ := Input3HorizontalSegment.integral hζ
  refine ⟨4*A,by positivity,?_⟩
  intro i j p hp a w s hw hsmall ha hs hs4 hc
  let y := p 3
  let z := step p j a 1
  let m := min y s
  let M := max y s
  let d := |y-s|
  have dh := (scale hp.1 hs hc).2
  have neq : p 3≠s := sub_ne_zero.mp (abs_pos.mp dh)
  have hz : z 3=y := height p j a 1
  have hh := H i j p hp a (by linarith [hp.1]) s hs hs4 neq
  have he (r : Space) : Input3HorizontalSegment.raw ζ i p z (pt r s)=‖far ζ i p (pt r s)-far ζ i z (pt r s)‖ := by
    have e1 := cut_eq hζ hp.1 hs hc (z:=p) (by rw [sub_self,abs_zero];linarith [hp.1]) (pt_height r s) i
    have e2 := cut_eq hζ hp.1 hs hc (z:=z) (by change |z 3-y|≤y/1024;rw [hz,sub_self,abs_zero];linarith [hp.1]) (pt_height r s) i
    rw [Input3HorizontalSegment.raw,e2.2,e1.1,e2.1,one_mul]
  change (∫ r in Dcell,Input3HorizontalSegment.raw ζ i p z (pt r s))≤_ at hh
  simp_rw [he] at hh
  apply hh.trans
  have scale' := dir_scale hp.1 hs hc
  have nn : 0≤4*y⁻¹*(m/M) := by dsimp only [y,m,M];have := hp.1;positivity
  have hh' := mul_le_mul ha scale' (show 0≤y^(-(1/3):ℝ)*(m/d)*d^(-(2/3):ℝ) by dsimp only [y,m,d];have := hp.1;positivity) hw.le
  change A*|a| * y^(-(1/3):ℝ)*(m/d)*d^(-(2/3):ℝ)≤4*A*(w/y)*(m/M)
  convert mul_le_mul_of_nonneg_left hh' hA.le using 1 <;> ring

end Input3ExteriorMove
