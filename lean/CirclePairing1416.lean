import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory
open scoped Interval InnerProductSpace

namespace CirclePairing1416
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

noncomputable def phase (k : ℤ) (s : ℝ) : ℂ := Complex.exp ((k : ℂ) * (s : ℂ) * Complex.I)

lemma phase_add (k : ℤ) (s t : ℝ) : phase k (s+t) = phase k s * phase k t := by
  unfold phase
  rw [Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

lemma phase_periodic (k : ℤ) : Function.Periodic (phase k) (2 * Real.pi) := by
  intro s
  rw [phase_add]
  have h : phase k (2 * Real.pi) = 1 := by
    unfold phase
    push_cast
    rw [mul_assoc, Complex.exp_int_mul_two_pi_mul_I]
  rw [h, mul_one]

lemma phase_continuous (k : ℤ) : Continuous (phase k) := by
  unfold phase
  fun_prop

noncomputable def project (U : ℝ → H →L[ℂ] H) (k : ℤ) (x : H) : H :=
  ∫ s in (0 : ℝ)..(2 * Real.pi), phase (-k) s • U s x

def Pairing (C : Submodule ℂ H) (B : C →ₗ[ℂ] C) (x y : H) : Prop :=
  ∀ u : C, ⟪(B u : H), x⟫_ℂ = ⟪(u : H), y⟫_ℂ

lemma integrand_continuous (U : ℝ → H →L[ℂ] H)
    (hc : ∀ x, Continuous (fun s => U s x)) (k : ℤ) (x : H) :
    Continuous (fun s => phase (-k) s • U s x) :=
  (phase_continuous (-k)).smul (hc x)

theorem pairing_project (U : ℝ → H →L[ℂ] H)
    (hc : ∀ x, Continuous (fun s => U s x))
    (hd : ∀ s a b, ⟪U s a, b⟫_ℂ = ⟪a, U (-s) b⟫_ℂ)
    (C : Submodule ℂ H) (B : C →ₗ[ℂ] C)
    (hp : ∀ s u, (u : H) ∈ C → U s u ∈ C)
    (hb : ∀ s (u : C), (B ⟨U s u, hp s u u.property⟩ : H) = U s (B u))
    (x y : H) (hxy : Pairing C B x y) (k : ℤ) :
    Pairing C B (project U k x) (project U k y) := by
  intro u
  have hx := (integrand_continuous U hc k x).intervalIntegrable (μ := volume) (a := 0) (b := 2*Real.pi)
  have hy := (integrand_continuous U hc k y).intervalIntegrable (μ := volume) (a := 0) (b := 2*Real.pi)
  unfold project
  change (innerSL ℂ (B u : H)) (∫ s in (0 : ℝ)..2*Real.pi, phase (-k) s • U s x) = (innerSL ℂ (u : H)) (∫ s in (0 : ℝ)..2*Real.pi, phase (-k) s • U s y)
  rw [← (innerSL ℂ (B u : H)).intervalIntegral_comp_comm hx,
      ← (innerSL ℂ (u : H)).intervalIntegral_comp_comm hy]
  apply intervalIntegral.integral_congr
  intro s hs
  simp only [innerSL_apply, inner_smul_right]
  congr 1
  calc
    ⟪(B u : H), U s x⟫_ℂ = ⟪U (-s) (B u : H), x⟫_ℂ := by
      simpa using (hd (-s) (B u : H) x).symm
    _ = ⟪(B ⟨U (-s) u, hp (-s) u u.property⟩ : H), x⟫_ℂ := by rw [hb]
    _ = ⟪U (-s) (u : H), y⟫_ℂ := hxy _
    _ = ⟪(u : H), U s y⟫_ℂ := by simpa using hd (-s) (u : H) y

theorem project_equivariant (U : ℝ → H →L[ℂ] H)
    (hc : ∀ x, Continuous (fun s => U s x))
    (hper : ∀ s, U (s + 2 * Real.pi) = U s)
    (hadd : ∀ s t x, U (s+t) x = U s (U t x)) (k : ℤ) (t : ℝ) (x : H) :
    U t (project U k x) = phase k t • project U k x := by
  let f : ℝ → H := fun s => phase (-k) s • U s x
  have hf : Function.Periodic f (2 * Real.pi) := by
    intro s
    dsimp [f]
    rw [phase_periodic (-k) s, hper]
  have hi := (integrand_continuous U hc k x).intervalIntegrable (μ := volume) (a := 0) (b := 2*Real.pi)
  unfold project
  rw [← (U t).intervalIntegral_comp_comm hi]
  calc
    (∫ s in (0 : ℝ)..2*Real.pi, U t (phase (-k) s • U s x)) =
        ∫ s in (0 : ℝ)..2*Real.pi, phase k t • f (s+t) := by
      apply intervalIntegral.integral_congr
      intro s hs
      dsimp [f]
      rw [map_smul, phase_add, smul_smul, ← hadd]
      have h : phase k t * (phase (-k) s * phase (-k) t) = phase (-k) s := by
        unfold phase
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [h, add_comm]
    _ = phase k t • ∫ s in (0 : ℝ)..2*Real.pi, f (s+t) :=
      intervalIntegral.integral_smul _ _
    _ = phase k t • ∫ s in (0 : ℝ)..2*Real.pi, f s := by
      rw [intervalIntegral.integral_comp_add_right]
      congr 1
      simpa [add_comm] using hf.intervalIntegral_add_eq t 0

end CirclePairing1416
