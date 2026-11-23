/-
Branch `actual-integrability-004`, module 3 of 3.

`P004` on the ACTUAL profiles, and the two required Gram consumers: the weighted
derivative energy and the mode-dependent weighted mass, both with the literal
non-unit Gram weight `g i = if (i : ℕ) < 8 then 1 else 2` and an explicit finite
`Fin 24` sum (no supremum norm, no Pi bound).

The ONLY supplier is `KWHighJoin093.high_mode_actual_admission093`.  The signed
density `profile_integrable090` is NOT used anywhere in this branch.
-/
import WeightedProducts004

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace KWIntegrability004

open KWInteger084
open KWData086
open KWHigh093

/-! ### `P004` — the actual weighted products, original hypotheses only -/

/-- **Primary target `P004`.**  For the original core pair, radius and integer
mode law, EACH of the three weighted coordinate products of the ACTUAL meridian
profiles is absolutely integrable on `Ioo 0 1`, separately, for every finite
power `a` of `1/h` and every choice of fields `b c` and coordinates `i j`. -/
theorem actual_weighted_products004
    (n : ℤ) (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
    (hn : 2 ≤ n) (hm : Mode084 n p r)
    (a : ℕ) (b c : Bool) (i j : Fin 24) :
    MeasureTheory.IntegrableOn
      (fun h : ℝ => (1 - h^2) * profileDeriv004 b p r h i *
        profileDeriv004 c p r h j / h^a) (Set.Ioo (0:ℝ) 1) ∧
    MeasureTheory.IntegrableOn
      (fun h : ℝ => profile004 b p r h i * profile004 c p r h j /
        ((1 - h^2) * h^a)) (Set.Ioo (0:ℝ) 1) ∧
    MeasureTheory.IntegrableOn
      (fun h : ℝ => profile004 b p r h i * profileDeriv004 c p r h j /
        h^a) (Set.Ioo (0:ℝ) 1) := by
  obtain ⟨-, hcd, hcol, hbnd, -, -, -⟩ :=
    KWHighJoin093.high_mode_actual_admission093 n p hp r hr hn hm
  obtain ⟨δ, hδ0, hδ1, hcol⟩ := hcol
  obtain ⟨C, ρ, hC, hρ0, hρ1, hbnd⟩ := hbnd
  have hPc : ∀ (e : Bool) (k : Fin 24),
      ContDiffOn ℝ (⊤ : ℕ∞) (fun h : ℝ => profile004 e p r h k) (Set.Ioo (0:ℝ) 1) := by
    intro e k; cases e
    · simpa only [profile004_false] using (hcd k).1
    · simpa only [profile004_true] using (hcd k).2
  have hPz : ∀ (e : Bool) (k : Fin 24), ∀ h ∈ Set.Ioo (0:ℝ) δ, profile004 e p r h k = 0 := by
    intro e k h hh; cases e
    · rw [profile004_false]; exact (hcol h hh k).1
    · rw [profile004_true]; exact (hcol h hh k).2
  have hPd : ∀ (e : Bool) (k : Fin 24) (h : ℝ),
      deriv (fun t : ℝ => profile004 e p r t k) h = profileDeriv004 e p r h k :=
    fun e k h => (profileDeriv004_eq_deriv e p r h k).symm
  have hPb : ∀ (e : Bool) (k : Fin 24), ∀ h ∈ Set.Ioo ρ 1,
      |profile004 e p r h k| ≤ C * s093 h := by
    intro e k h hh; cases e
    · rw [profile004_false]; exact (hbnd h hh k).1
    · rw [profile004_true]; exact (hbnd h hh k).2.1
  have hPdb : ∀ (e : Bool) (k : Fin 24), ∀ h ∈ Set.Ioo ρ 1,
      s093 h * |deriv (fun t : ℝ => profile004 e p r t k) h| ≤ C := by
    intro e k h hh; cases e
    · rw [hPd false k h, profileDeriv004_false]; exact (hbnd h hh k).2.2.1
    · rw [hPd true k h, profileDeriv004_true]; exact (hbnd h hh k).2.2.2
  have key := weighted_products_generic004
    (fun h : ℝ => profile004 b p r h i) (fun h : ℝ => profile004 c p r h j)
    δ C ρ (hPc b i) (hPc c j) hδ0 hδ1 (hPz b i) (hPz c j) hC hρ0 hρ1
    (hPb b i) (hPb c j) (hPdb b i) (hPdb c j) a
  simp only [hPd] at key
  exact key

/-! ### Plain (unweighted-denominator) products, for the `+2` part of the mass -/

/-- Generic companion: with the same exposed clauses the PLAIN product `F * G` is
integrable on `Ioo 0 1` as well.  Used only for the additive `+2` mass term. -/
theorem plain_product_generic004
    (F G : ℝ → ℝ) (δ C ρ : ℝ)
    (hFc : ContDiffOn ℝ (⊤ : ℕ∞) F (Set.Ioo (0:ℝ) 1))
    (hGc : ContDiffOn ℝ (⊤ : ℕ∞) G (Set.Ioo (0:ℝ) 1))
    (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hFz : ∀ h ∈ Set.Ioo (0:ℝ) δ, F h = 0)
    (hGz : ∀ h ∈ Set.Ioo (0:ℝ) δ, G h = 0)
    (hC : 0 ≤ C) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hFb : ∀ h ∈ Set.Ioo ρ 1, |F h| ≤ C * s093 h)
    (hGb : ∀ h ∈ Set.Ioo ρ 1, |G h| ≤ C * s093 h) :
    MeasureTheory.IntegrableOn (fun h : ℝ => F h * G h) (Set.Ioo (0:ℝ) 1) := by
  refine integrableOn_Ioo01_of_collar_bound004 _ δ ρ (C^2) hδ0 hδ1 hρ0 hρ1
    (hFc.continuousOn.mul hGc.continuousOn) ?_ ?_
  · intro h hh; rw [hFz h hh]; ring
  · intro h hx
    have hh0 : 0 < h := lt_trans hρ0 hx.1
    have hnn : (0:ℝ) ≤ 1 - h^2 := by nlinarith [hx.2]
    have hsq : s093 h * s093 h = 1 - h^2 := by
      show Real.sqrt (1 - h^2) * Real.sqrt (1 - h^2) = 1 - h^2
      exact Real.mul_self_sqrt hnn
    have hsnn : (0:ℝ) ≤ s093 h := by
      show (0:ℝ) ≤ Real.sqrt (1 - h^2); exact Real.sqrt_nonneg _
    rw [abs_mul]
    calc |F h| * |G h| ≤ (C * s093 h) * (C * s093 h) :=
          mul_le_mul (hFb h hx) (hGb h hx) (abs_nonneg _) (mul_nonneg hC hsnn)
      _ = C^2 * (1 - h^2) := by rw [← hsq]; ring
      _ ≤ C^2 := by nlinarith [sq_nonneg C, hx.1, hh0]

/-! ### The literal Gram weight and the two actual consumers -/

/-- The literal non-unit Gram weight: `1` on the first 8 slots, `2` on the other 16. -/
noncomputable def gram004 (i : Fin 24) : ℝ := if (i : ℕ) < 8 then 1 else 2

/-- The ACTUAL Gram-weighted derivative energy density, an explicit `Fin 24` sum. -/
noncomputable def derivEnergy004 (p : Pair084) (r h : ℝ) : ℝ :=
  (1 - h^2) * ∑ i : Fin 24, gram004 i * ((du086 p r h i)^2 + (dv086 p r h i)^2)

/-- The ACTUAL Gram-weighted mode-`n` mass density, an explicit `Fin 24` sum.
For `n = 2` this is the roadmap's `(4/s^2 + 2) G` mass. -/
noncomputable def massEnergy004 (n : ℤ) (p : Pair084) (r h : ℝ) : ℝ :=
  ((n : ℝ)^2 / (1 - h^2) + 2) *
    ∑ i : Fin 24, gram004 i * ((uMer086 p r h i)^2 + (vMer086 p r h i)^2)

section Consumers

variable (n : ℤ) (p : Pair084) (hp : PairCore084 p) (r : ℝ) (hr : 0 < r)
  (hn : 2 ≤ n) (hm : Mode084 n p r)

include hp hr hn hm in
/-- **Consumer 1.**  The actual Gram-weighted derivative energy is integrable on
`Ioo 0 1`.  The `(1-h^2)` derivative weight is essential (see the controls). -/
theorem actual_derivative_energy_integrable004 :
    MeasureTheory.IntegrableOn (fun h : ℝ => derivEnergy004 p r h) (Set.Ioo (0:ℝ) 1) := by
  have hd : ∀ (e : Bool) (k : Fin 24), MeasureTheory.IntegrableOn
      (fun h : ℝ => (1 - h^2) * (profileDeriv004 e p r h k)^2) (Set.Ioo (0:ℝ) 1) := by
    intro e k
    refine ((actual_weighted_products004 n p hp r hr hn hm 0 e e k k).1).congr_fun
      ?_ measurableSet_Ioo
    intro x _; simp only [pow_zero, div_one]; ring
  have hsum : MeasureTheory.IntegrableOn
      (fun h : ℝ => ∑ i : Fin 24,
          (gram004 i * ((1 - h^2) * (profileDeriv004 false p r h i)^2)
            + gram004 i * ((1 - h^2) * (profileDeriv004 true p r h i)^2)))
      (Set.Ioo (0:ℝ) 1) := by
    refine MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => ?_)
    exact ((hd false i).const_mul (gram004 i)).add ((hd true i).const_mul (gram004 i))
  refine hsum.congr_fun (fun h _ => ?_) measurableSet_Ioo
  rw [derivEnergy004, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [profileDeriv004_false, profileDeriv004_true]; ring

include hp hr hn hm in
/-- **Consumer 2.**  The actual Gram-weighted mode-`n` mass is integrable on
`Ioo 0 1`, INCLUDING the singular `n^2/(1-h^2)` part. -/
theorem actual_mass_energy_integrable004 :
    MeasureTheory.IntegrableOn (fun h : ℝ => massEnergy004 n p r h) (Set.Ioo (0:ℝ) 1) := by
  have hsing : ∀ (e : Bool) (k : Fin 24), MeasureTheory.IntegrableOn
      (fun h : ℝ => (profile004 e p r h k)^2 / (1 - h^2)) (Set.Ioo (0:ℝ) 1) := by
    intro e k
    refine ((actual_weighted_products004 n p hp r hr hn hm 0 e e k k).2.1).congr_fun
      ?_ measurableSet_Ioo
    intro x _; simp only [pow_zero, mul_one]; ring
  have hplain : ∀ (e : Bool) (k : Fin 24), MeasureTheory.IntegrableOn
      (fun h : ℝ => (profile004 e p r h k)^2) (Set.Ioo (0:ℝ) 1) := by
    intro e k
    obtain ⟨-, hcd, hcol, hbnd, -, -, -⟩ :=
      KWHighJoin093.high_mode_actual_admission093 n p hp r hr hn hm
    obtain ⟨δ, hδ0, hδ1, hcol⟩ := hcol
    obtain ⟨C, ρ, hC, hρ0, hρ1, hbnd⟩ := hbnd
    have hPc : ContDiffOn ℝ (⊤ : ℕ∞) (fun h : ℝ => profile004 e p r h k)
        (Set.Ioo (0:ℝ) 1) := by
      cases e
      · simpa only [profile004_false] using (hcd k).1
      · simpa only [profile004_true] using (hcd k).2
    have hPz : ∀ h ∈ Set.Ioo (0:ℝ) δ, profile004 e p r h k = 0 := by
      intro h hh; cases e
      · rw [profile004_false]; exact (hcol h hh k).1
      · rw [profile004_true]; exact (hcol h hh k).2
    have hPb : ∀ h ∈ Set.Ioo ρ 1, |profile004 e p r h k| ≤ C * s093 h := by
      intro h hh; cases e
      · rw [profile004_false]; exact (hbnd h hh k).1
      · rw [profile004_true]; exact (hbnd h hh k).2.1
    have := plain_product_generic004 (fun h : ℝ => profile004 e p r h k)
      (fun h : ℝ => profile004 e p r h k) δ C ρ hPc hPc hδ0 hδ1 hPz hPz hC hρ0 hρ1 hPb hPb
    exact this.congr_fun (fun x _ => by ring) measurableSet_Ioo
  have hsum : MeasureTheory.IntegrableOn
      (fun h : ℝ => ∑ i : Fin 24,
          ((gram004 i * ((n:ℝ)^2 * ((profile004 false p r h i)^2 / (1 - h^2)))
            + gram004 i * ((n:ℝ)^2 * ((profile004 true p r h i)^2 / (1 - h^2))))
           + (gram004 i * (2 * (profile004 false p r h i)^2)
            + gram004 i * (2 * (profile004 true p r h i)^2))))
      (Set.Ioo (0:ℝ) 1) := by
    refine MeasureTheory.integrable_finset_sum Finset.univ (fun i _ => ?_)
    exact ((((hsing false i).const_mul ((n:ℝ)^2)).const_mul (gram004 i)).add
        (((hsing true i).const_mul ((n:ℝ)^2)).const_mul (gram004 i))).add
      ((((hplain false i).const_mul (2:ℝ)).const_mul (gram004 i)).add
        (((hplain true i).const_mul (2:ℝ)).const_mul (gram004 i)))
  refine hsum.congr_fun (fun h _ => ?_) measurableSet_Ioo
  rw [massEnergy004, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [profile004_false, profile004_true]; ring

end Consumers

end KWIntegrability004

#check @KWIntegrability004.actual_weighted_products004
#check @KWIntegrability004.actual_derivative_energy_integrable004
#check @KWIntegrability004.actual_mass_energy_integrable004
#print axioms KWIntegrability004.actual_weighted_products004
#print axioms KWIntegrability004.actual_derivative_energy_integrable004
#print axioms KWIntegrability004.actual_mass_energy_integrable004
