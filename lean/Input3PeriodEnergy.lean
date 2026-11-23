import Input3PeriodLift
open Set Filter KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 KWHmu396
open KWXprimeU1 (RhoD)
open KWOneSided419 MeasureTheory
open scoped Topology
set_option autoImplicit false
noncomputable section
namespace Input3Period

theorem chart_bounds (k : ℕ) (x : X k) : ∃ C : ℝ, 0≤C ∧ RhoBound k C (Xchart k x) ∧
    ∀ i, RhoBound k C (RhoD (Xchart k x) i) := by
  obtain ⟨_,_,e,⟨C,hC,hU,hD⟩,_⟩ := xRep_spec x
  refine ⟨C,hC,RhoBound_congr e hU,?_⟩
  intro i
  apply RhoBound_congr _ (hD i)
  intro p hp
  have he := Filter.eventuallyEq_of_mem ((KWL0321.Q0box_open k).mem_nhds hp) e
  simp only [RhoD,he.fderiv_eq]

theorem suprema {k : ℕ} {C : ℝ} (hC : 0≤C) {U : Point → St} (h : RhoBound k C U) :
    BddAbove (VSet k U) ∧ BddAbove (HSet k U) := by
  constructor
  · refine ⟨C,?_⟩
    rintro r (rfl|⟨p,hp,rfl⟩)
    · exact hC
    · exact h.1 p hp
  · refine ⟨C,?_⟩
    rintro r (rfl|⟨p,hp,q,hq,hd0,hd,rfl⟩)
    · exact hC
    · exact div_le_of_le_mul₀ (Real.rpow_pos_of_pos (div_pos hd0 hp.2.1) _).le hC (h.2 p hp q hq hd)

theorem NN_dominates {k : ℕ} {C : ℝ} (hC : 0≤C) {U : Point → St} (h : RhoBound k C U) :
    0≤NN k U ∧ ∀ p∈Q0box k, ‖U p‖≤NN k U := by
  obtain ⟨hV,hH⟩ := suprema hC h
  have h1 : 0≤sSup (VSet k U) := le_csSup hV (mem_insert ..)
  have h2 : 0≤sSup (HSet k U) := le_csSup hH (mem_insert ..)
  refine ⟨add_nonneg h1 h2,fun p hp => ?_⟩
  exact (le_csSup hV (mem_insert_of_mem _ ⟨p,hp,rfl⟩)).trans (le_add_of_nonneg_right h2)

theorem Nx_dominates (k : ℕ) (x : X k) : 0≤Nx k x ∧ ∀ p∈Q0box k,
    ‖Xchart k x p‖≤Nx k x ∧ ∀ i, ‖RhoD (Xchart k x) i p‖≤Nx k x := by
  obtain ⟨C,hC,hU,hD⟩ := chart_bounds k x
  obtain ⟨hV,HV⟩ := NN_dominates hC hU
  have HD := fun i => NN_dominates hC (hD i)
  have hS := Finset.sum_nonneg (s:=Finset.univ) (fun i _ => (HD i).1)
  refine ⟨add_nonneg hV hS,fun p hp => ⟨(HV p hp).trans (le_add_of_nonneg_right hS),fun i => ?_⟩⟩
  exact ((HD i).2 p hp).trans ((Finset.single_le_sum (fun j _ => (HD j).1) (Finset.mem_univ i)).trans (le_add_of_nonneg_left hV))

/-- The original corrected norm bounds the true one-sided energy, with the chart
volume retaining the period dependence. Covers every 443 exponent. -/
theorem energy_bound (k : ℕ) (x : X k) {lam : ℝ} (hlam : lam≤ -(1/2:ℝ)) :
    (∫⁻ p in Q0box k, ENNReal.ofReal (weightedDensityW rS1 lam (T268 k (IX k x)) p))
      ≤ ENNReal.ofReal ((4:ℝ)^(-2*lam-1)*(5*(Nx k x)^2))*volume (Q0box k) := by
  rw [IX_T]
  let e := -2*lam-1
  have he : 0≤e := by dsimp only [e];linarith
  obtain ⟨hX,H⟩ := Nx_dominates k x
  apply LE.le.trans _ (le_of_eq (setLIntegral_const (Q0box k) _))
  apply setLIntegral_mono' (KWL0321.Q0box_open k).measurableSet
  intro p hp
  apply ENNReal.ofReal_le_ofReal
  have hy := hp.2.1
  have hnorm (i : Fin 4) : ‖rS1 (p 3) • fderiv ℝ (Xchart k x) p (Pi.single i 1)‖≤Nx k x := by
    apply LE.le.trans _ ((H p hp).2 i)
    rw [RhoD,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rS1_pos hy),abs_of_pos hy]
    exact mul_le_mul_of_nonneg_right (Input3OneSidedCut.rS1_le_y _) (norm_nonneg _)
  have hd := Finset.sum_le_sum (s:=Finset.univ) (fun (i:Fin 4) _ => pow_le_pow_left₀ (norm_nonneg _) (hnorm i) 2)
  have hs : scaledJetW rS1 (Xchart k x) p ≤ 5*(Nx k x)^2 := by
    unfold scaledJetW
    apply (add_le_add (pow_le_pow_left₀ (norm_nonneg _) ((H p hp).1) 2) hd).trans_eq
    simp;ring
  exact mul_le_mul (Real.rpow_le_rpow (rS1_pos hy).le (rS1_le4 hy.le hp.2.2.le) he) hs
    (by unfold scaledJetW;positivity) (by positivity)

theorem IX_energy (k : ℕ) (x : X k) {lam : ℝ} (hlam : lam≤ -(1/2:ℝ)) : IX k x∈XlamS1 k lam := by
  refine ⟨(IX_mem k x).1,?_,(energy_bound k x hlam).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (KWMW272X.Q0box_vol k))⟩
  rw [IX_T]
  exact ((xRep_spec x).1.differentiableOn (by simp)).mono (fun _ h => h.2) |>.congr (xRep_spec x).2.2.1.symm

end Input3Period
