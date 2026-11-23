import CPhysUnit557OriginalWindow240
import CPhysTail016FullHeight235
import CPhysUnitCorrectionPoleLimit159
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557OriginalFullHeight240
theorem literal_unit557_original_full_height_of_residual
    (Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (hSym : ∀ j : Fin 8, (Cj j).transpose = Cj j)
    (g : P) (hg : Dn 1 g) :
    let α : ℝ := 556 / 557;
    let δ : ℝ := 1 / 557;
    let Λ : Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ :=
      CPhysUnitLambda145.Lambda CPhysUnitLambda145.ModeM;
    let Corr : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, ((2 * t - 1) ^ j.val) • Cj j;
    let Corrp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      ∑ j : Fin 8, (2 * (j.val : ℝ) * (2 * t - 1) ^ (j.val - 1)) • Cj j;
    let S : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (t • Λ - (p t / (2 * t)) • 1) + (t * p t) • Corr t;
    let Sp : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      α • (Λ + (1 / (2 * t ^ 2) + 1 / 2) • 1) +
      (1 - 3 * t ^ 2) • Corr t + (t * p t) • Corrp t;
    let B : ℝ → Mat24 := fun t => (M t).transpose * C t;
    let R : ℝ → Mat24 := fun t => B t * (G + a t • L) +
      (M t).transpose * V0 t - (1 / 2 : ℝ) • (1 : Mat24);
    let Z : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j =>
      (R t i j : ℂ) + Complex.I * (B t i j : ℂ);
    let Xc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (X i j : ℂ);
    let Gc : Matrix (Fin 24) (Fin 24) ℂ := fun i j => (G i j : ℂ);
    let F : Matrix (Fin 24) (Fin 24) ℂ := Gc + Complex.I • 1;
    let Qinput : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (((1 / 4 + 1 / t ^ 2 : ℝ) : ℂ)) • 1 +
      (((p t)⁻¹ : ℝ) : ℂ) • (F.conjTranspose * F);
    let K : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t => (s t : ℂ) • (Xc * Z t);
    let Kp : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t i j => deriv (fun v => K v i j) t;
    let Pm : ℝ → Matrix (Fin 24) (Fin 24) ℂ := fun t =>
      (Z t).conjTranspose * Z t - Kp t - (δ : ℂ) • Qinput t;
    let rho : (Matrix (Fin 24) (Fin 24) ℂ) → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun A i j =>
      Fin.addCases
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).re)
          (fun q : Fin 24 => -(A r q).im) j)
        (fun r : Fin 24 => Fin.addCases
          (fun q : Fin 24 => (A r q).im)
          (fun q : Fin 24 => (A r q).re) j) i;
    let H : ℝ → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ := fun t =>
      rho (Pm t) - (α * p t)⁻¹ • (S t * S t) + Sp t;
    (∀ t : ℝ, 0 < t → t < 1 → ∀ x : Fin (24 + 24) → ℝ,
      0 ≤ ∑ i : Fin (24 + 24), x i * ((H t).mulVec x) i) →
    δ * (∫ t in Set.Ioo (0 : ℝ) 1, AnDensity 1 g t) ≤
      ∫ t in Set.Ioo (0 : ℝ) 1,
        square (Tn 1 g t - (1 / 2 : ℂ) • extend g t) := by
  classical
  intro α δ Λ Corr Corrp S Sp B R Z Xc Gc F Qinput K Kp Pm rho H hPos
  -- the window's two currents at the SAME Cj, g and tuple order
  let x : ℝ → Fin (24 + 24) → ℝ := fun t =>
    Fin.addCases (fun k => (extend g t k).re) (fun k => (extend g t k).im)
  let JH : ℝ → ℝ := fun t =>
    (∑ i : Fin 24, ∑ j : Fin 24,
      star (extend g t i) * K t i j * extend g t j).re
  let JS : ℝ → ℝ := fun t =>
    ∑ i : Fin (24 + 24), x t i * ((S t).mulVec (x t)) i
  -- JHI at n = 1: its Z carries `I * ((1 : ℤ) : ℂ)`, normalised by Int.cast_one / mul_one
  have hJH : Filter.Tendsto JH (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    have h0 := CPhysOutputCurrentIdentification144.matrix_current_pole_limit 1 g hg
    simp only [Int.cast_one, mul_one] at h0
    exact h0
  have hJS : Filter.Tendsto JS (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) :=
    CPhysUnitCorrectionPoleLimit159.mode_one_polynomial_correction_current_pole_limit g hg Cj
  have hA := CPhysDomainAnDensityIntegrable138.domain_anDensity_integrable 1 g hg
  have hO := CPhysDomainBnDensityIntegrable125.domain_bnDensity_integrable 1 g hg
  have tA := CPhysTail016FullHeight235.primitive_tendsto _ hA
  have tO := CPhysTail016FullHeight235.primitive_tendsto _ hO
  have hL := tA.const_mul δ
  have hR := (tO.sub hJH).add hJS
  have hev : ∀ᶠ c in nhdsWithin (1 : ℝ) (Set.Iio 1),
      δ * (∫ t in (0 : ℝ)..c, AnDensity 1 g t) ≤
        (∫ t in (0 : ℝ)..c, square (Tn 1 g t - (1 / 2 : ℂ) • extend g t)) -
          JH c + JS c := by
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with c hc
    exact CPhysUnit557OriginalWindow240.literal_unit557_original_window_of_residual
      Cj hSym g hg c hc.1 hc.2 hPos
  have := le_of_tendsto_of_tendsto hL hR hev
  rw [sub_zero, add_zero] at this
  exact this
end CPhysUnit557OriginalFullHeight240
