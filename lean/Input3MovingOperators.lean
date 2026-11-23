import Input3MovingTorus
import Input3SlopeFourierRows
open MeasureTheory Set KWTargetPerturbation Input3PhysicalKernel Input3SourceBand Input3HolderRadial Input3SeparatedKernel CubeOrthogonality1160
open Input3NearSlope Input3Shell
set_option autoImplicit false
noncomputable section
namespace Input3MovingOperators

theorem slice_guard {p : Point} (hp : p∈KWMW272.Slab) {s : ℝ} (hs : 0<s) (hs4 : s<4)
    (hn : p 3≠s) (r : Space) : Guard p (pt r s) :=
  ⟨hp,(pt_slab _ _).mpr ⟨hs,hs4⟩,(guard_iff _ _).mpr (Or.inr (by simpa only [pt_height] using hn))⟩

theorem centered_disp (p : Point) (s : ℝ) (r : Space) : disp p (pt (-r+horizontal p) s)=r := by
  ext j; simp [pt,disp,horizontal,Fin.snoc_castSucc]

theorem slice_physical_cont (i : Fin 5) {p : Point} (hp : p∈KWMW272.Slab) {s : ℝ}
    (hs : 0<s) (hs4 : s<4) (hn : p 3≠s) : Continuous (fun r => physical i p (pt r s)) :=
  continuous_iff_continuousOn_univ.mpr ((Input3PhysicalKernel.continuousOn i).comp
    (continuous_const.prodMk (continuous_pt.comp (continuous_const.prodMk continuous_id))).continuousOn (fun r _ => slice_guard hp hs hs4 hn r))

theorem slice_freq_cont (i : Fin 5) (j : Fin 3) {p : Point} (hp : p∈KWMW272.Slab) {s : ℝ}
    (hs : 0<s) (hs4 : s<4) (hn : p 3≠s) : Continuous (fun r => freqOp i j p (pt r s)) := by
  let L : Matrix (Fin 24) (Fin 24) ℝ →L[ℝ] Op := LinearMap.toContinuousLinearMap GmLiftAssy269.liftL269
  have hc : Continuous (fun r : Space => disp p (pt r s)) := by
    have h (r : Space) : disp p (pt r s)=horizontal p-r := by ext k; simp [disp,horizontal,pt,Fin.snoc_castSucc]
    simp_rw [h]; exact continuous_const.sub continuous_id
  change Continuous (fun r : Space => L (fun k l => (freqEntry i j (p 3) s (disp p (pt r s)) k l).re))
  apply L.continuous.comp
  exact continuous_pi (fun k => continuous_pi (fun l => Complex.continuous_re.comp
    ((Input3MovingEntries.freq_cont i j hp.1 hp.2 hs hs4 hn k l).comp hc)))

attribute [local irreducible] freqOp physical

theorem slice_freq_per (i : Fin 5) (j : Fin 3) {p : Point} (hp : p∈KWMW272.Slab) {s : ℝ}
    (hs : 0<s) (hs4 : s<4) (hn : p 3≠s) (r : Space) (u : Fin 3) :
    freqOp i j p (pt (r+Pi.single u 6) s)=freqOp i j p (pt r s) := by
  have h := physical_horizontal i j hp (slice_guard hp hs hs4 hn (r+Pi.single u 6)).2.1 (by simpa only [pt_height] using hn)
  have h' := physical_horizontal i j hp (slice_guard hp hs hs4 hn r).2.1 (by simpa only [pt_height] using hn)
  have he (t : ℝ) : physical i (p+Pi.single j.castSucc t) (pt (r+Pi.single u 6) s)=physical i (p+Pi.single j.castSucc t) (pt r s) := by
    rw [pt_add,(periodic i _ _ u).1]
  exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (he t).symm)).unique h'

theorem values : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (p : Point), p∈KWMW272.Slab → ∀ s : ℝ, 0<s → s<4 →
    p 3≠s → (∫ r in Input3SourceModes.Dcell, (rT p (pt r s))^(1/3:ℝ)*‖physical i p (pt r s)‖)≤
    C*(min (p 3) s)*|p 3-s|^(-(2/3):ℝ) := by
  obtain ⟨B,hB,H⟩ := Input3MovingEntries.values
  refine ⟨576*(2:ℝ)^(1/3:ℝ)*B,by positivity,?_⟩
  intro i p hp s hs hs4 hn
  apply (Input3MovingTorus.radial_matrix p s (by norm_num : (0:ℝ)≤1/3) (slice_physical_cont i hp hs hs4 hn)
    (fun r j => by rw [pt_add,(periodic i _ _ j).1]) (fun k l r => kernel i (p 3) s r k l)
    (fun k l => Input3LocalFourierL2.kernel_cont i hp.1 hp.2 hs hs4 hn k l) _ (fun k l => (H i _ s hp.1 hp.2 hs hs4 hn k l).1)).trans_eq
  · ring
  · intro r
    have hg := slice_guard hp hs hs4 hn (-r+horizontal p)
    rw [onGuard i _ _ hg.1 hg.2.1 hg.2.2,centered_disp,pt_height]
    rfl

theorem gradients : ∃ C : ℝ, 0<C ∧ ∀ (i : Fin 5) (j : Fin 3) (p : Point), p∈KWMW272.Slab → ∀ s : ℝ, 0<s → s<4 →
    p 3≠s → (∫ r in Input3SourceModes.Dcell, (rT p (pt r s))^(1/3:ℝ)*‖freqOp i j p (pt r s)‖)≤
    C*(min (p 3) s/|p 3-s|)*|p 3-s|^(-(2/3):ℝ) := by
  obtain ⟨B,hB,H⟩ := Input3MovingEntries.gradients
  refine ⟨576*(2:ℝ)^(1/3:ℝ)*B,by positivity,?_⟩
  intro i j p hp s hs hs4 hn
  apply (Input3MovingTorus.radial_matrix p s (by norm_num : (0:ℝ)≤1/3) (slice_freq_cont i j hp hs hs4 hn)
    (slice_freq_per i j hp hs hs4 hn) (fun k l r => freqEntry i j (p 3) s r k l)
    (fun k l => Input3MovingEntries.freq_cont i j hp.1 hp.2 hs hs4 hn k l)
    _ (fun k l => (H i j _ s hp.1 hp.2 hs hs4 hn k l).1)).trans_eq
  · ring
  · intro r; unfold Input3NearSlope.freqOp; rw [centered_disp,pt_height]

end Input3MovingOperators
