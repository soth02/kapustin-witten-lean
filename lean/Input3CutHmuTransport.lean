import Input3CutHeightNorms
open KWTargetPerturbation KWMW268 KWFmu370 KWFprime255 KWFprime257 KWFprimeLimit261 KWHmu396
set_option autoImplicit false
noncomputable section
namespace Input3NormTransport

theorem bound_of_c0 {k : ℕ} {F : Point → St} {C M : ℝ} (hC : 0≤C) (h : C0Bound k (1/3) C F)
    (hm : c0Norm k (1/3) F ≤ M) : C0Bound k (1/3) M F := by
  have hs : supQ k F ≤ M := (le_add_of_nonneg_right (holQ_nonneg ..)).trans hm
  have hh : holQ k (1/3) F ≤ M := (le_add_of_nonneg_left (supQ_nonneg ..)).trans hm
  refine ⟨fun p hp => (le_ciSup (supQ_bdd h) ⟨p,hp⟩).trans hs,?_⟩
  intro p hp q hq hd
  by_cases hx : p=q
  · subst q; simp
  · have hdpos := Real.rpow_pos_of_pos (div_pos (dist_pos.mpr hx) (rS_pos hp.2.1 hp.2.2)) (1/3:ℝ)
    exact (div_le_iff₀ hdpos).mp ((le_ciSup (holQ_bdd hC h) ⟨(p,q),hp,hq,hd⟩).trans hh)

/-- On every period box and for every weight, the original quotient norm controls the
height-scaled weighted chart and its four height-scaled derivatives on the closed cut. -/
theorem cut_of_hq : ∃ K : ℝ, 0<K ∧ ∀ (k : ℕ) (μ : ℝ) (x : HmuQ k μ),
    let U := fun p : Point => (rS (p 3))^(-μ) • Tq k μ x p
    CutHeightBound k (K*hq k μ x) U ∧ ∀ i : Fin 4,
      CutHeightBound k (K*hq k μ x) (fun p => (p 3) • fderiv ℝ U p (Pi.single i 1)) := by
  obtain ⟨L,hL,hLip⟩ := psi_lip
  let K := 36+27*L
  refine ⟨K,by dsimp [K]; linarith,?_⟩
  intro k μ x
  obtain ⟨v,rfl⟩ := mkH_surj x
  dsimp only
  let U := hF k μ v
  let D := hD k μ v
  let M := hmuNorm k (1/3) μ v
  have hM : 0 ≤ M := hmuNorm_nonneg .. 
  obtain ⟨C,hC,h0,hj⟩ := hmu_bounds k μ v v.property
  have ha : 0≤ ∑ i : Fin 4, c0Norm k (1/3) (D i) := Finset.sum_nonneg (fun i _ => c0Norm_nonneg ..)
  have hu : c0Norm k (1/3) U ≤ M := le_add_of_nonneg_right ha
  have hd (i : Fin 4) : c0Norm k (1/3) (D i) ≤ M :=
    (Finset.single_le_sum (fun j _ => c0Norm_nonneg k (1/3) (D j)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (c0Norm_nonneg k (1/3) U))
  change CutHeightBound k (K*M) U ∧ ∀ i : Fin 4, CutHeightBound k (K*M) (fun p => (p 3) • fderiv ℝ U p (Pi.single i 1))
  refine ⟨?_,?_⟩
  · have h := to_cut hM (bound_of_c0 hC h0 hu)
    have hle : 12*M ≤ K*M := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith) hM
    exact ⟨fun p hp h3 => (h.1 p hp h3).trans hle,fun p hp h3 q hq hq3 hdist =>
      (h.2 p hp h3 q hq hq3 hdist).trans (mul_le_mul_of_nonneg_right hle
        (Real.rpow_nonneg (div_nonneg dist_nonneg hp.2.1.le) _))⟩
  · intro i
    have h := derivative_cut hL hM hLip (bound_of_c0 hC (hj i) (hd i))
    have e (p : Point) (hp : p∈Q0box k) :
        (psi (p 3))⁻¹ • D i p = (p 3) • fderiv ℝ U p (Pi.single i 1) := by
      change (psi (p 3))⁻¹ • ((rS (p 3)) • _) = _
      rw [smul_smul,←rS_div_eq_psi hp.2.1,←div_eq_mul_inv,inv_div,div_mul_cancel₀ _ (rS_pos hp.2.1 hp.2.2).ne']
    exact ⟨fun p hp h3 => by dsimp only; rw [←e p hp]; exact h.1 p hp h3,fun p hp h3 q hq hq3 hdist => by
      dsimp only; rw [←e p hp,←e q hq]; exact h.2 p hp h3 q hq hq3 hdist⟩

end Input3NormTransport
