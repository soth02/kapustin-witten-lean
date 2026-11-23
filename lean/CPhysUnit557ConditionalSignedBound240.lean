import CPhysUnit557OriginalFullHeight240
import CPhysConjugateEnergy013
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal
namespace CPhysUnit557ConditionalSignedBound240
theorem literal_unit557_signed_of_residual
    (Cj : Fin 8 → Matrix (Fin (24 + 24)) (Fin (24 + 24)) ℝ)
    (hSym : ∀ j : Fin 8, (Cj j).transpose = Cj j)
    (n : ℤ) (hn : n = 1 ∨ n = -1) :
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
    KWMW43Channels.ChanBound1 KWCPhys363.c_phys (557 : ℝ) n := by
  intro α δ Λ Corr Corrp S Sp B R Z Xc Gc F Qinput K Kp Pm rho H hPos
  have h1 : KWMW43Channels.ChanBound1 KWCPhys363.c_phys (557 : ℝ) 1 := by
    change ∀ g : P, Dn 1 g → An 1 g ≤ ENNReal.ofReal (557 : ℝ) * Bn 1 g
    intro g hg
    have hFull : δ * (∫ t in Set.Ioo (0 : ℝ) 1, AnDensity 1 g t) ≤
        ∫ t in Set.Ioo (0 : ℝ) 1,
          square (Tn 1 g t - (1 / 2 : ℂ) • extend g t) :=
      CPhysUnit557OriginalFullHeight240.literal_unit557_original_full_height_of_residual
        Cj hSym g hg hPos
    have hReal : (∫ t in Set.Ioo (0 : ℝ) 1, AnDensity 1 g t) ≤
        (557 : ℝ) * (∫ t in Set.Ioo (0 : ℝ) 1,
          square (Tn 1 g t - (1 / 2 : ℂ) • extend g t)) := by
      dsimp only [δ] at hFull
      linarith
    rw [CPhysDomainAnDensityIntegrable138.domain_An_eq_ofReal_integral 1 g hg,
      CPhysDomainBnDensityIntegrable125.domain_Bn_eq_ofReal_integral 1 g hg]
    calc
      ENNReal.ofReal (∫ h in Set.Ioo (0 : ℝ) 1, AnDensity 1 g h)
        ≤ ENNReal.ofReal ((557 : ℝ) * (∫ h in Set.Ioo (0 : ℝ) 1,
            square (Tn 1 g h - (1 / 2 : ℂ) • extend g h))) :=
          ENNReal.ofReal_le_ofReal hReal
      _ = ENNReal.ofReal (557 : ℝ) *
          ENNReal.ofReal (∫ h in Set.Ioo (0 : ℝ) 1,
            square (Tn 1 g h - (1 / 2 : ℂ) • extend g h)) :=
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 557)
  rcases hn with rfl | rfl
  · exact h1
  · exact KWCPhysConjugateEnergy013.bound_conjugate (557 : ℝ) 1 h1
end CPhysUnit557ConditionalSignedBound240
