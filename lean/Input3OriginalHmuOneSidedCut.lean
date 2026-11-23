import Input3OneSidedChartDerivative
import Input3OneSidedFieldBounds
open KWTargetPerturbation KWMW268 KWOneSided419 KWFmu370 KWFprime255 KWHmu396 KWCut443
open Input3NormTransport KWA3OrdinaryParametrix Set
set_option autoImplicit false
noncomputable section
namespace Input3OneSidedCut

/-- Quantitative change from the original two-ended Hmu quotient norm to all five
defining tests of the actual one-sided 443 carrier. The constant precedes every
period box and element, and the tested cut includes the face at height three. -/
theorem original_bounds (μ : ℝ) : ∃ A : ℝ, 0≤A ∧ ∀ (k : ℕ) (v : HmuSub k μ),
    let M := A*hq k μ (mkH k μ v)
    C0BoundCut rS1 k (1/3) M (weighted k μ v) ∧ ∀ i : Fin 4,
      C0BoundCut rS1 k (1/3) M (fun p => rS1 (p 3) • fderiv ℝ (weighted k μ v) p (Pi.single i 1)) := by
  obtain ⟨K,hK,H⟩ := cut_of_hq
  obtain ⟨L0,hL0,hv0,hl0⟩ := coeff_laws (fun _ h => smooth_mult μ h)
  obtain ⟨LD,hLD,hvD,hlD⟩ := coeff_laws (fun _ h => dcoeff_smooth μ h)
  choose LV hLV hvV hlV using fun i : Fin 4 => coeff_laws (fun _ h => vcoeff_smooth μ i h)
  let S := ∑ j : Fin 4, LV j
  have hS : 0≤S := Finset.sum_nonneg (fun j _ => hLV j)
  have hsingle (i : Fin 4) : LV i≤S := Finset.single_le_sum (fun j _ => hLV j) (Finset.mem_univ i)
  let A := 4*(L0+LD+S)*K
  have hA : 0≤A := by dsimp [A];positivity
  refine ⟨A,hA,?_⟩
  intro k v
  let N := hq k μ (mkH k μ v)
  let M := K*N
  have hN : 0≤N := by dsimp only [N];rw [hq_mk];exact hmuNorm_nonneg ..
  have hM : 0≤M := mul_nonneg hK.le hN
  have hAN := mul_nonneg hA hN
  obtain ⟨HU,HD⟩ := H k μ (mkH k μ v)
  change CutHeightBound k M (hF k μ v) at HU
  change ∀ i : Fin 4, CutHeightBound k M (fun p => (p 3) • fderiv ℝ (hF k μ v) p (Pi.single i 1)) at HD
  refine ⟨?_,?_⟩
  · have hb := scalar_product hL0 hM hv0 hl0 HU
    have he : 4*L0*M ≤ A*N := by
      dsimp only [M,A]
      nlinarith only [mul_nonneg (add_nonneg hLD hS) (mul_nonneg hK.le hN)]
    exact cut_guard hAN (covered hb he (fun p hp => (field_eq v hp.1).symm))
  · intro i
    have hd := scalar_product hLD hM hvD hlD (HD i)
    have hv := scalar_product (hLV i) hM (hvV i) (hlV i) HU
    have he : 4*LD*M+4*LV i*M ≤ A*N := by
      dsimp only [M,A]
      nlinarith only [mul_le_mul_of_nonneg_right (hsingle i) (mul_nonneg hK.le hN),mul_nonneg hL0 (mul_nonneg hK.le hN)]
    exact cut_guard hAN (covered (cut_sum hd hv) he (fun p hp => ((field_derivative v hp.1).2 i).symm))

/-- The true original smooth-lift carrier maps by identity on raw states into the
corrected one-sided cut carrier at every period and weight. -/
theorem original_subset (k : ℕ) (μ : ℝ) : KWMW272.HmuS k μ ⊆ HmuS1cut k μ := by
  intro v hv
  let u : HmuSub k μ := ⟨v,hv⟩
  obtain ⟨A,hA,H⟩ := original_bounds μ
  obtain ⟨h0,hi⟩ := H k u
  refine ⟨hv.1,fun p hp => (field_derivative u hp).1.differentiableWithinAt, A*hq k μ (mkH k μ u),?_,h0,hi⟩
  rw [hq_mk];exact mul_nonneg hA (hmuNorm_nonneg ..)

end Input3OneSidedCut
