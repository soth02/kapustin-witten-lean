import GmLatticeHelpers213
import GmMatrixNorm211
import GmOffDiagOverlap159
open scoped BigOperators
open GmOffDiagSym159 GmOffDiagOverlap159
set_option autoImplicit false
namespace GmHighLattice248
set_option maxHeartbeats 800000 in
theorem high_lattice_of_hyps248
    (htrans :
    ∀ (j : Fin 3) (b : (Fin 3 → ℤ) → M24) (f : ℝ → M24) (n : Fin 3 → ℤ) (h : ℝ),
      (∀ k : ℕ, k ≤ 6 → b (n + k • ej j) = f ((k : ℝ) * h)) →
      Nat.iterate (diff j) 6 b n =
        Nat.iterate (fun g : ℝ → M24 => fun t : ℝ => g (t + h) - g t) 6 f 0)
    (hadd :
    ∀ (h : ℝ) (f g : ℝ → M24), ∀ m : ℕ, ∀ t : ℝ,
      Nat.iterate (fun F : ℝ → M24 => fun u : ℝ => F (u + h) - F u) m
          (fun u : ℝ => f u + g u) t =
        Nat.iterate (fun F : ℝ → M24 => fun u : ℝ => F (u + h) - F u) m f t +
        Nat.iterate (fun F : ℝ → M24 => fun u : ℝ => F (u + h) - F u) m g t)
    (hne :
    ∀ (n : Fin 3 → ℤ), (∃ l : Fin 3, 12 < |(n l : ℝ)|) →
      ∀ (j : Fin 3) (k : ℕ), k ≤ 6 → n + k • ej j ≠ 0)
    (hxi :
    ∀ (n : Fin 3 → ℤ) (j : Fin 3) (k : ℕ),
      (fun l : Fin 3 => xi n l + (if l = j then (k : ℝ) * (Real.pi / 3) else 0)) =
        xi (n + k • ej j))
    (hlam :
    ∀ (n : Fin 3 → ℤ), (∃ l : Fin 3, 12 < |(n l : ℝ)|) →
      4 * Real.pi ≤ lam n)
    (hrad :
    ∀ (n : Fin 3 → ℤ), (∃ l : Fin 3, 12 < |(n l : ℝ)|) → ∀ (j : Fin 3),
      ∀ t : ℝ, t ∈ Set.Icc 0 (6 * (Real.pi / 3)) →
        lam n / 2 ≤ Real.sqrt (∑ k : Fin 3, (xi n k + (if k = j then t else 0))^2))
    (hw :
    ∀ (n : Fin 3 → ℤ), n ≠ 0 →
      1 + ∑ l : Fin 3, |(n l : ℝ)| ≤ 12 / Real.pi * lam n)
    (hsample :
    ∀ (y s : ℝ) (m : Fin 3 → ℤ), m ≠ 0 →
    ∀ (ξ : Fin 3 → ℝ), ξ = xi m → ∀ i : Fin 5,
      let β : Bool := decide (s ≤ y);
      let ρ : ℝ := Real.sqrt (∑ k : Fin 3, (ξ k)^2);
      let H : M24 := (-Complex.I) • ∑ k : Fin 3, ((ξ k : ℝ) : ℂ) • Jc k;
      let T : M24 := ((ρ⁻¹ : ℝ) : ℂ) • H;
      let fpp : ℕ → ℝ → ℝ := fun a v => if β then
        Vp a (v*y) * Rm a (v*s) - Rp a (v*y) * Rm a (v*s) * qa a v
        else Rp a (v*y) * Vm a (v*s) - Rp a (v*y) * Rm a (v*s) * qa a v;
      let fpm : ℕ → ℝ → ℝ := fun a v => if β then
        -(Vp a (v*y) * Rp a (v*s)) + Rp a (v*y) * Rp a (v*s) * qa a v
        else -(Rp a (v*y) * Vp a (v*s)) + Rp a (v*y) * Rp a (v*s) * qa a v;
      let fmp : ℕ → ℝ → ℝ := fun a v => if β then
        Vm a (v*y) * Rm a (v*s) - Rm a (v*y) * Rm a (v*s) * qa a v
        else Rm a (v*y) * Vm a (v*s) - Rm a (v*y) * Rm a (v*s) * qa a v;
      let fmm : ℕ → ℝ → ℝ := fun a v => if β then
        -(Vm a (v*y) * Rp a (v*s)) + Rm a (v*y) * Rp a (v*s) * qa a v
        else -(Rm a (v*y) * Vp a (v*s)) + Rm a (v*y) * Rp a (v*s) * qa a v;
      let K : ℕ → M24 := fun a =>
        (fpp a ρ : ℂ) • Ec (a : ℤ) +
        (fpm a ρ : ℂ) • (Ec (a : ℤ) * T) +
        (fmp a ρ : ℂ) • (T * Ec (a : ℤ)) +
        (fmm a ρ : ℂ) • Ec (-(a : ℤ));
      let Q : ℕ → M24 := fun a =>
        if i = 0 then K a
        else if i = 1 then (Complex.I * ((y * ξ 0 : ℝ) : ℂ)) • K a
        else if i = 2 then (Complex.I * ((y * ξ 1 : ℝ) : ℂ)) • K a
        else if i = 3 then (Complex.I * ((y * ξ 2 : ℝ) : ℂ)) • K a
        else (Ac + (y : ℂ) • H) * K a;
      mult i (if s ≤ y then kPlus m y s else kMinus m y s) m y = Q 1 + Q 2)
    (hseg :
    ∀ c : ℝ, 0 < c → c < 2 → ∃ C : ℝ, 0 < C ∧
      ∀ a : ℕ, (a = 1 ∨ a = 2) →
      ∀ y s : ℝ, c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
      ∀ β : Bool, (if β then s ≤ y else y ≤ s) →
      ∀ ξ : Fin 3 → ℝ, ∀ j : Fin 3,
      ∀ h R : ℝ, 0 < h → 1 ≤ R →
        let r : ℝ := Real.sqrt (∑ k : Fin 3, (ξ k)^2);
        1 ≤ r →
        let η : ℝ → Fin 3 → ℝ := fun t k => ξ k + (if k = j then t else 0);
        let ρ : ℝ → ℝ := fun t => Real.sqrt (∑ k : Fin 3, (η t k)^2);
        let H : ℝ → M24 := fun t =>
          (-Complex.I) • ∑ k : Fin 3, ((η t k : ℝ) : ℂ) • Jc k;
        let T : ℝ → M24 := fun t => (((ρ t)⁻¹ : ℝ) : ℂ) • H t;
        let fpp : ℝ → ℝ := fun v => if β then
          Vp a (v*y) * Rm a (v*s) - Rp a (v*y) * Rm a (v*s) * qa a v
          else Rp a (v*y) * Vm a (v*s) - Rp a (v*y) * Rm a (v*s) * qa a v;
        let fpm : ℝ → ℝ := fun v => if β then
          -(Vp a (v*y) * Rp a (v*s)) + Rp a (v*y) * Rp a (v*s) * qa a v
          else -(Rp a (v*y) * Vp a (v*s)) + Rp a (v*y) * Rp a (v*s) * qa a v;
        let fmp : ℝ → ℝ := fun v => if β then
          Vm a (v*y) * Rm a (v*s) - Rm a (v*y) * Rm a (v*s) * qa a v
          else Rm a (v*y) * Vm a (v*s) - Rm a (v*y) * Rm a (v*s) * qa a v;
        let fmm : ℝ → ℝ := fun v => if β then
          -(Vm a (v*y) * Rp a (v*s)) + Rm a (v*y) * Rp a (v*s) * qa a v
          else -(Rm a (v*y) * Vp a (v*s)) + Rm a (v*y) * Rp a (v*s) * qa a v;
        let K : ℝ → M24 := fun t =>
          (fpp (ρ t) : ℂ) • Ec (a : ℤ) +
          (fpm (ρ t) : ℂ) • (Ec (a : ℤ) * T t) +
          (fmp (ρ t) : ℂ) • (T t * Ec (a : ℤ)) +
          (fmm (ρ t) : ℂ) • Ec (-(a : ℤ));
        let Q : Fin 5 → ℝ → M24 := fun i t =>
          if i = 0 then K t
          else if i = 1 then (Complex.I * ((y * η t 0 : ℝ) : ℂ)) • K t
          else if i = 2 then (Complex.I * ((y * η t 1 : ℝ) : ℂ)) • K t
          else if i = 3 then (Complex.I * ((y * η t 2 : ℝ) : ℂ)) • K t
          else (Ac + (y : ℂ) • H t) * K t;
        (∀ t : ℝ, t ∈ Set.Icc 0 (6 * h) → R ≤ ρ t) →
        ∀ i : Fin 5,
          GmAffineEntrySumNorm1301.N
            (Nat.iterate
              (fun g : ℝ → M24 => fun t : ℝ => g (t + h) - g t)
              6 (Q i) 0) ≤
            C * h ^ 6 * (R⁻¹) ^ 5 *
              Real.exp (-(|y - s| * R) / 2)) :
    ∀ c : ℝ, 0 < c → c < 2 →
      ∃ C : ℝ, 0 < C ∧
        ∀ (i : Fin 5) (j : Fin 3) (y s : ℝ),
          c ≤ y → y ≤ 4 - c → c ≤ s → s ≤ 4 - c →
          ∀ n : Fin 3 → ℤ, (∃ l : Fin 3, 12 < |(n l : ℝ)|) →
            letI : NormedAddCommGroup (Matrix (Fin 24) (Fin 24) ℂ) :=
              Matrix.linftyOpNormedAddCommGroup;
            ‖Nat.iterate (diff j) 6
                (fun m : Fin 3 → ℤ =>
                  mult i (if s ≤ y then kPlus m y s else kMinus m y s) m y) n‖ ≤
              C * (1 + ∑ l : Fin 3, |(n l : ℝ)|) ^ (-5 : ℤ) := by
  intro c hc hc2
  obtain ⟨C, hC, hCseg⟩ := hseg c hc hc2
  refine ⟨2 * C * (Real.pi / 3)^6 * (24 / Real.pi)^5, by positivity, ?_⟩
  intro i j y s hy hy' hs hs' n hn
  have hn0 : n ≠ 0 := by
    have hh := hne n hn j 0 (by omega)
    simpa only [zero_smul, add_zero] using hh
  have hL := hlam n hn
  have hLp : 0 < lam n := by linarith [Real.pi_pos]
  have hR : 1 ≤ lam n / 2 := by linarith [Real.pi_gt_three]
  have hr : 1 ≤ Real.sqrt (∑ k : Fin 3, (xi n k)^2) :=
    GmLatticeValues213.lattice_radius n hn0
  have hb : (if decide (s ≤ y) then s ≤ y else y ≤ s) := by
    by_cases hh : s ≤ y <;> simp [hh] <;> linarith
  let ξ := xi n
  let β : Bool := decide (s ≤ y)
  let Qall : ℕ → ℝ → M24 := fun a =>
    let η : ℝ → Fin 3 → ℝ := fun t k => ξ k + (if k = j then t else 0);
    let ρ : ℝ → ℝ := fun t => Real.sqrt (∑ k : Fin 3, (η t k)^2);
    let H : ℝ → M24 := fun t =>
          (-Complex.I) • ∑ k : Fin 3, ((η t k : ℝ) : ℂ) • Jc k;
    let T : ℝ → M24 := fun t => (((ρ t)⁻¹ : ℝ) : ℂ) • H t;
    let fpp : ℝ → ℝ := fun v => if β then
          Vp a (v*y) * Rm a (v*s) - Rp a (v*y) * Rm a (v*s) * qa a v
          else Rp a (v*y) * Vm a (v*s) - Rp a (v*y) * Rm a (v*s) * qa a v;
    let fpm : ℝ → ℝ := fun v => if β then
          -(Vp a (v*y) * Rp a (v*s)) + Rp a (v*y) * Rp a (v*s) * qa a v
          else -(Rp a (v*y) * Vp a (v*s)) + Rp a (v*y) * Rp a (v*s) * qa a v;
    let fmp : ℝ → ℝ := fun v => if β then
          Vm a (v*y) * Rm a (v*s) - Rm a (v*y) * Rm a (v*s) * qa a v
          else Rm a (v*y) * Vm a (v*s) - Rm a (v*y) * Rm a (v*s) * qa a v;
    let fmm : ℝ → ℝ := fun v => if β then
          -(Vm a (v*y) * Rp a (v*s)) + Rm a (v*y) * Rp a (v*s) * qa a v
          else -(Rm a (v*y) * Vp a (v*s)) + Rm a (v*y) * Rp a (v*s) * qa a v;
    let K : ℝ → M24 := fun t =>
          (fpp (ρ t) : ℂ) • Ec (a : ℤ) +
          (fpm (ρ t) : ℂ) • (Ec (a : ℤ) * T t) +
          (fmp (ρ t) : ℂ) • (T t * Ec (a : ℤ)) +
          (fmm (ρ t) : ℂ) • Ec (-(a : ℤ));
    let Q : Fin 5 → ℝ → M24 := fun i t =>
          if i = 0 then K t
          else if i = 1 then (Complex.I * ((y * η t 0 : ℝ) : ℂ)) • K t
          else if i = 2 then (Complex.I * ((y * η t 1 : ℝ) : ℂ)) • K t
          else if i = 3 then (Complex.I * ((y * η t 2 : ℝ) : ℂ)) • K t
          else (Ac + (y : ℂ) • H t) * K t;
    Q i
  have hbound (a : ℕ) (ha : a = 1 ∨ a = 2) :
      GmAffineEntrySumNorm1301.N
        (Nat.iterate (fun g : ℝ → M24 => fun t => g (t + Real.pi / 3) - g t)
          6 (Qall a) 0) ≤
      C * (Real.pi / 3)^6 * ((lam n / 2)⁻¹)^5 *
        Real.exp (-(|y-s| * (lam n / 2))/2) := by
    exact hCseg a ha y s hy hy' hs hs' β hb ξ j (Real.pi / 3) (lam n / 2)
      (by positivity) hR hr (hrad n hn j) i
  have htransport := htrans j
    (fun m => mult i (if s ≤ y then kPlus m y s else kMinus m y s) m y)
    (fun t => Qall 1 t + Qall 2 t) n (Real.pi / 3) (by
      intro k hk
      exact hsample y s (n + k • ej j) (hne n hn j k hk)
        (fun l => xi n l + (if l = j then (k : ℝ) * (Real.pi / 3) else 0))
        (hxi n j k) i)
  rw [htransport, hadd]
  apply le_trans (GmMatrixNorm211.complex_linfty_le_entrysum211 _)
  apply le_trans (GmAffineEntrySumNorm1301.N_add _ _)
  have htwo := add_le_add (hbound 1 (Or.inl rfl)) (hbound 2 (Or.inr rfl))
  have hexp : Real.exp (-(|y-s| * (lam n / 2))/2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by
      have hh : 0 ≤ |y-s| * (lam n / 2) := mul_nonneg (abs_nonneg _) (by linarith)
      linarith only [hh])
  have htwo' :
      GmAffineEntrySumNorm1301.N
        (Nat.iterate (fun g : ℝ → M24 => fun t => g (t + Real.pi / 3) - g t) 6 (Qall 1) 0) +
      GmAffineEntrySumNorm1301.N
        (Nat.iterate (fun g : ℝ → M24 => fun t => g (t + Real.pi / 3) - g t) 6 (Qall 2) 0) ≤
      2 * C * (Real.pi / 3)^6 * ((lam n / 2)⁻¹)^5 := by
    nlinarith [mul_le_mul_of_nonneg_left hexp
      (by positivity : 0 ≤ C * (Real.pi / 3)^6 * ((lam n / 2)⁻¹)^5)]
  apply le_trans htwo'
  let w : ℝ := 1 + ∑ l : Fin 3, |(n l : ℝ)|
  have hwp : 0 < w := by dsimp [w]; positivity
  have hwR : w ≤ (24 / Real.pi) * (lam n / 2) := by
    calc
      w ≤ 12 / Real.pi * lam n := hw n hn0
      _ = (24 / Real.pi) * (lam n / 2) := by ring
  have hinv : (lam n / 2)⁻¹ ≤ (24 / Real.pi) * w⁻¹ := by
    have hh : 1 / (lam n / 2) ≤ (24 / Real.pi) / w :=
      (div_le_div_iff₀ (by linarith : 0 < lam n / 2) hwp).mpr (by simpa using hwR)
    simpa only [one_mul, one_div, div_eq_mul_inv] using hh
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ (lam n / 2)⁻¹) hinv 5
  have hh := mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 2 * C * (Real.pi / 3)^6)
  simpa only [mul_pow, zpow_neg, zpow_ofNat, inv_pow, mul_assoc] using hh

end GmHighLattice248
