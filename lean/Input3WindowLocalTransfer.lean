import Input3WindowParseval
import Input3SymmetricFrequencyWindow
import Input3PositiveMeanLimit
open MeasureTheory Set Filter Metric CubeOrthogonality1160 Input3AllPeriodSeparation
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3ContinuousWindow

def smoothReadout (t : ℕ) (f : Space→ℂ) : Space→ℂ :=
  regularized 3 (box t) (fun n => (window t n:ℂ)) f

theorem smooth_cont (t : ℕ) (f : Space→ℂ) : Continuous (smoothReadout t f) := waveSum_cont .. 

theorem smooth_error (f : Space→ℂ) (hf : Continuous f) (hp : ∀ x j, f (x+Pi.single j 6)=f x) :
    Tendsto (fun t => ∫ r in Q 3, ‖smoothReadout t f r-f r‖^2) atTop (𝓝 0) := by
  apply square_error f hf hp
  · intro t n;rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (window_mem t n).1]
    exact (window_mem t n).2
  · intro n
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_full n] with t ht
    simp [ht.1,ht.2]

theorem shifted_error (f : Space→ℂ) (hf : Continuous f) (hp : ∀ x j, f (x+Pi.single j 6)=f x) (x : Space) :
    Tendsto (fun t => ∫ r in Q 3, ‖smoothReadout t f (r+x)-f (r+x)‖^2) atTop (𝓝 0) := by
  apply (smooth_error f hf hp).congr
  intro t
  let g := fun z => ‖smoothReadout t f z-f z‖^2
  have hc : Continuous g := ((smooth_cont t f).sub hf).norm.pow 2
  have ht := Input3CubeTorus.cube_translate (fun r => (g r:ℂ)) (Complex.continuous_ofReal.comp hc)
    (fun r j => by simp only [g,smoothReadout,regularized,waveSum_per,hp]) x
  rw [integral_complex_ofReal,integral_complex_ofReal] at ht
  exact Complex.ofReal_injective ht.symm

/-- A uniform bound in a neighborhood of the horizontal origin passes to
a continuous representative from convergence of the squared errors on the cell. -/
theorem local_bound {F : ℕ→Space→ℂ} {f : Space→ℂ} (hc : ∀ t, Continuous (F t)) (hf : Continuous f)
    (hl : Tendsto (fun t => ∫ r in Q 3, ‖F t r-f r‖^2) atTop (𝓝 0)) {C : ℝ}
    (hB : ∃ O∈𝓝 (0:Space), ∀ᶠ t in atTop, ∀ r∈O, ‖F t r‖≤C) : ‖f 0‖≤C := by
  by_contra! hbad
  let δ := (‖f 0‖-C)/2
  have hd : 0<δ := by dsimp [δ];linarith
  have hn : {r : Space | C+δ<‖f r‖}∈𝓝 0 :=
    (isOpen_lt continuous_const hf.norm).mem_nhds (show C+δ<‖f 0‖ by dsimp [δ];linarith)
  obtain ⟨O,hO,hb⟩ := hB
  have hQ : Q 3∈𝓝 (0:Space) :=
    Input3PositiveApprox.cell_open.mem_nhds Input3PositiveApprox.zero_in_cell
  obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp (inter_mem (inter_mem hO hn) hQ)
  let B := ball (0:Space) ε
  have hBQ : B⊆Q 3 := fun r hr => (hεs hr).2
  have hmeas : volume B ≠ ⊤ := measure_ne_top_of_subset hBQ Input3PositiveApprox.cell_finite
  have hv : 0<volume.real B := ENNReal.toReal_pos (isOpen_ball.measure_pos volume ⟨0,mem_ball_self hε⟩).ne' hmeas
  have hlow : ∀ᶠ t in atTop, volume.real B*δ^2 ≤ ∫ r in Q 3, ‖F t r-f r‖^2 := by
    filter_upwards [hb] with t ht
    have hi := integrableOn_Q_of_continuous 3 (((hc t).sub hf).norm.pow 2)
    have H := setIntegral_mono_on (μ:=volume) (s:=B)
      (integrableOn_const.2 (Or.inr hmeas.lt_top)) (hi.mono_set hBQ) isOpen_ball.measurableSet
      (f:=fun _ => δ^2) (fun r hr => by
        have h1 := ht r (hεs hr).1.1
        have h2 : C+δ<‖f r‖ := (hεs hr).1.2
        have h3 := norm_sub_norm_le (f r) (F t r)
        rw [norm_sub_rev] at h3
        exact pow_le_pow_left₀ hd.le (by linarith) 2)
    simpa only [setIntegral_const,smul_eq_mul] using H.trans
      (setIntegral_mono_set hi (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall hBQ))
  exact (not_le_of_gt (mul_pos hv (sq_pos_of_pos hd))) (le_of_tendsto_of_tendsto tendsto_const_nhds hl hlow)

end Input3ContinuousWindow
