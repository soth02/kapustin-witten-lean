import KWPoissonRectangle

noncomputable section
open Set KWBoxLinear KWCoordinateLaplacian KWRLap453
open scoped ContDiff
namespace KWPoisson

noncomputable def freq (n : ℕ) (i : Fin 3) (m : ℤ) : ℝ := m*speed n i
noncomputable def wave (n : ℕ) (i : Fin 3) (m : ℤ) (z : ℝ) := Real.sin (freq n i m*(z-low n i))
noncomputable def mode (n : ℕ) (m : Fin 3 → ℤ) (p : Point) :=
  wave n 0 (m 0) p.1 * wave n 1 (m 1) p.2.1 * wave n 2 (m 2) p.2.2

theorem wave_smooth (n : ℕ) (i : Fin 3) (m : ℤ) : ContDiff ℝ ∞ (wave n i m) :=
  Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

theorem mode_smooth (n : ℕ) (m : Fin 3 → ℤ) : ContDiff ℝ ∞ (mode n m) :=
  (((wave_smooth n 0 _).comp contDiff_fst).mul ((wave_smooth n 1 _).comp (contDiff_fst.comp contDiff_snd))).mul
    ((wave_smooth n 2 _).comp (contDiff_snd.comp contDiff_snd))

theorem wave_eq (n : ℕ) (i : Fin 3) (m : ℤ) (p : Point) :
    wave n i m (coord i p) = Real.sin (m*angle n i p) := by simp [wave,freq,angle,mul_assoc]

theorem wave_face {n : ℕ} (hn : 0 < n) (i : Fin 3) (m : ℤ) {p : Point}
    (h : coord i p = low n i ∨ coord i p = radius n) : wave n i m (coord i p) = 0 := by
  rw [wave_eq]
  rcases h with h|h
  · simp [angle,h]
  · simp [angle,h,angle_top hn]

theorem mode_face {n : ℕ} (hn : 0 < n) (m : Fin 3 → ℤ) {p : Point}
    (hp : p ∈ domain n \ interior (domain n)) : mode n m p = 0 := by
  obtain ⟨i,hi⟩ := face hp
  have h := wave_face hn i (m i) hi
  fin_cases i
  · change wave n 0 (m 0) p.1 = 0 at h
    simp [mode,h]
  · change wave n 1 (m 1) p.2.1 = 0 at h
    simp [mode,h]
  · change wave n 2 (m 2) p.2.2 = 0 at h
    simp [mode,h]

private theorem waveJet (a b L z : ℝ) :
    deriv (deriv (fun t : ℝ => L*Real.sin (a*(t-b)))) z = -a^2*(L*Real.sin (a*(z-b))) := by
  have dh (t : ℝ) : HasDerivAt (fun t : ℝ => a*(t-b)) a t := by
    simpa using ((hasDerivAt_id t).sub_const b).const_mul a
  have e : deriv (fun t : ℝ => L*Real.sin (a*(t-b))) = fun t => L*(Real.cos (a*(t-b))*a) := by
    funext t
    exact (((dh t).sin).const_mul L).deriv
  rw [e,((((dh z).cos).mul_const a).const_mul L).deriv]
  ring

noncomputable def eigen (n : ℕ) (m : Fin 3 → ℤ) := (freq n 0 (m 0))^2+(freq n 1 (m 1))^2+(freq n 2 (m 2))^2

theorem mode_lap (n : ℕ) (m : Fin 3 → ℤ) (p : Point) :
    classicalLap (mode n m) p = -(eigen n m * mode n m p) := by
  have e0 : xSlice (mode n m) p = fun z => (wave n 1 (m 1) p.2.1*wave n 2 (m 2) p.2.2) * Real.sin (freq n 0 (m 0)*(z-low n 0)) := by
    funext z
    change wave n 0 (m 0) z*wave n 1 (m 1) p.2.1*wave n 2 (m 2) p.2.2 = _
    unfold wave
    ring
  have e1 : wSlice (mode n m) p = fun z => (wave n 0 (m 0) p.1*wave n 2 (m 2) p.2.2) * Real.sin (freq n 1 (m 1)*(z-low n 1)) := by
    funext z
    change wave n 0 (m 0) p.1*wave n 1 (m 1) z*wave n 2 (m 2) p.2.2 = _
    unfold wave
    ring
  have e2 : ySlice (mode n m) p = fun z => (wave n 0 (m 0) p.1*wave n 1 (m 1) p.2.1) * Real.sin (freq n 2 (m 2)*(z-low n 2)) := by
    funext z
    change wave n 0 (m 0) p.1*wave n 1 (m 1) p.2.1*wave n 2 (m 2) z = _
    unfold wave
    ring
  rw [← reg_lap ((mode_smooth n m).of_le two_le_infty)]
  unfold laplacian
  rw [e0,e1,e2,waveJet,waveJet,waveJet]
  unfold eigen mode wave
  ring

/-- Finite forcing data with an actual smooth zero-boundary classical solution. -/
def Solves (n : ℕ) (f : Field n) (u : Point → ℝ) : Prop :=
  ContDiff ℝ ∞ u ∧ (∀ p ∈ domain n \ interior (domain n), u p = 0) ∧
    ∀ p : domain n, -classicalLap u p = f p

noncomputable def solvable (n : ℕ) : Submodule ℝ (Field n) where
  carrier := {f | ∃ u, Solves n f u}
  zero_mem' := ⟨fun _ => 0,contDiff_const,fun _ _ => rfl,fun p => by simp [classicalLap]⟩
  add_mem' := by
    rintro f g ⟨u,hu,bu,eu⟩ ⟨v,hv,bv,ev⟩
    exact ⟨_,hu.add hv,fun p hp => by simp [bu p hp,bv p hp],fun p => by
      rw [lap_add (hu.of_le two_le_infty) (hv.of_le two_le_infty),neg_add,eu p,ev p]; rfl⟩
  smul_mem' := by
    rintro c f ⟨u,hu,bu,eu⟩
    exact ⟨fun p => c*u p,contDiff_const.mul hu,fun p hp => by simp [bu p hp],fun p => by
      rw [lap_scale (hu.of_le two_le_infty),← mul_neg,eu p]; rfl⟩

noncomputable def modeField (n : ℕ) (m : Fin 3 → ℤ) := onBox n _ (mode_smooth n m).continuous

theorem mode_solvable {n : ℕ} (hn : 0 < n) (m : Fin 3 → ℤ) : modeField n m ∈ solvable n := by
  by_cases h : eigen n m = 0
  · have he : freq n 0 (m 0) = 0 := by
      unfold eigen at h
      nlinarith [sq_nonneg (freq n 0 (m 0)),sq_nonneg (freq n 1 (m 1)),sq_nonneg (freq n 2 (m 2))]
    have z : modeField n m = 0 := by ext p; simp [modeField,onBox,mode,wave,he]
    rw [z]
    exact Submodule.zero_mem _
  · refine ⟨fun p => (eigen n m)⁻¹*mode n m p,contDiff_const.mul (mode_smooth n m),
      fun p hp => by simp [mode_face hn m hp],?_⟩
    intro p
    rw [lap_scale ((mode_smooth n m).of_le two_le_infty),mode_lap]
    change -(_ * -(_ * _)) = mode n m p
    field_simp

end KWPoisson
