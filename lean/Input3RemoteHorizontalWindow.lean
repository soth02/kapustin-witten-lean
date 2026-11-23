import Input3RemoteResidualStencil
import Input3RemoteConstantWindow
open Set Filter GmOffDiagSym159 GmOffDiagOverlap159 Input3SeparatedKernel Input3HorizontalScale Input3ContinuousWindow
open scoped BigOperators Topology
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

theorem residual_mass : ∃ C : ℝ, 0<C ∧ ∀ {T : ℕ}, 32≤T → ∀ (i : Fin 5) {y s : ℝ},
    0<y → y≤4 → 0<s → s≤4 → ∀ (j : Fin 3) (p q : Fin 24),
    let f := fun n : Lattice => window T n • ((coeff i y s n-coeff i y s 0) p q)
    Summable (fun n => ‖(diff j)^[6] f n‖) ∧ (∑' n, ‖(diff j)^[6] f n‖)≤C*y := by
  obtain ⟨C,hC,H⟩ := residual_stencil
  refine ⟨8*C*(32:ℝ)⁻¹^2,by positivity,?_⟩
  intro T hT i y s hy hy4 hs hs4 j p q f
  have h := H hT i hy hy4 hs hs4 j p q
  obtain ⟨sm,hd⟩ := Input3ScaledLattice.high_mass (by norm_num : (0:ℝ)<32) (mul_nonneg hC.le hy.le) 1 _ (fun _ => norm_nonneg _) h
  exact ⟨sm,hd.trans_eq (by ring)⟩

theorem horizontal_window {c : ℝ} (hc : 0<c) : ∃ D : ℝ, 0<D ∧ ∀ {T : ℕ}, 32≤T →
    ∀ (i : Fin 5) {y s : ℝ}, 0<y → y≤4 → 0<s → s≤4 →
    ∀ (j : Fin 3) (r : Fin 3→ℝ), c≤‖dj j r‖ → ∀ k l,
    ‖∑ n∈Input3ContinuousWindow.box T, (window T n:ℂ)*((1/216:ℂ)*(ephase r n*coeff i y s n k l))‖≤D*(y+(T:ℝ)⁻¹^3) := by
  obtain ⟨A,hA,H⟩ := residual_mass
  obtain ⟨B,hB,V⟩ := constant_window hc
  obtain ⟨E,hE,Q⟩ := Input3UniformNearSymbol.rows
  let D := max (c⁻¹^6*A) (B*E)
  have hD : 0<D := lt_of_lt_of_le (by positivity : 0<c⁻¹^6*A) (le_max_left ..)
  refine ⟨D,hD,?_⟩
  intro T hT i y s hy hy4 hs hs4 j r hp k l
  let Z := coeff i y s 0 k l
  let f := fun n : Lattice => (coeff i y s n-coeff i y s 0) k l
  let a := fun n : Lattice => (window T n:ℂ)*((1/216:ℂ)*ephase r n)
  have eq : (∑ n∈Input3ContinuousWindow.box T, (window T n:ℂ)*((1/216:ℂ)*(ephase r n*coeff i y s n k l))) =
      F216 (fun n => window T n • f n) r+(∑ n∈Input3ContinuousWindow.box T,a n)*Z := by
    rw [synth_finite T (by omega),Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn;dsimp only [a,Z,f,Matrix.sub_apply];ring
  rw [eq]
  have hZ := (Input3UniformModes.entry_le (coeff i y s 0) k l).trans (Q i y s hy hy4 hs hs4 0)
  have z : ‖Z‖≤E := by simpa only [show lam 0=0 by simp [lam,xi],zero_mul,add_zero,mul_one,mul_zero,Real.exp_zero] using hZ
  obtain ⟨sm,hd⟩ := H hT i hy hy4 hs hs4 j k l
  have h := phase_six j r (fun n => window T n • f n) (weighted_finite T (by omega) f) sm hc hp
  have hv := V hT j r hp
  apply (norm_add_le ..).trans
  rw [norm_mul]
  have h1 := h.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have h2 := mul_le_mul hv z (norm_nonneg Z) (by positivity)
  have h3 := mul_le_mul_of_nonneg_right (show c⁻¹^6*A≤D from le_max_left ..) hy.le
  have h4 := mul_le_mul_of_nonneg_right (show B*E≤D from le_max_right ..) (show 0≤(T:ℝ)⁻¹^3 by positivity)
  change ‖F216 (fun n => window T n • f n) r‖+‖∑ n∈Input3ContinuousWindow.box T,a n‖*‖Z‖≤_
  change ‖∑ n∈Input3ContinuousWindow.box T,a n‖*‖Z‖≤_ at h2
  linarith only [h1,h2,h3,h4]

end Input3RemoteFloor
