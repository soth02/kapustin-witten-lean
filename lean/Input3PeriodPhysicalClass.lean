import Input3PeriodForcingRealization
open Set KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 KWHmu396 MWLitLprimePhysicalLinearMap772
open KWXprimeU1 (RhoD)
set_option autoImplicit false
noncomputable section
namespace Input3Period

theorem RhoBound_lin {k : ℕ} (A : KWFmu370.St →ₗ[ℝ] KWFmu370.St) {C : ℝ} {f : Point → KWFmu370.St}
    (hf : RhoBound k C f) :
    RhoBound k (linBound A * C) (fun p => A (f p)) := by
  refine ⟨fun p hp => ?_, fun p hp q hq hd => ?_⟩
  · exact (norm_lin_le A (f p)).trans (mul_le_mul_of_nonneg_left (hf.1 p hp) (linBound_nonneg A))
  · have hsub : A (f p) - A (f q) = A (f p - f q) := (map_sub A (f p) (f q)).symm
    rw [hsub]
    calc
      ‖A (f p - f q)‖ ≤ linBound A * ‖f p - f q‖ := norm_lin_le A (f p - f q)
      _ ≤ linBound A * (C * (dist p q / p 3) ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hf.2 p hp q hq hd) (linBound_nonneg A)
      _ = (linBound A * C) * (dist p q / p 3) ^ (1 / 3 : ℝ) := by ring

theorem RhoBound_sum {k : ℕ} {ι : Type*} (s : Finset ι) (C : ι → ℝ)
    (f : ι → Point → KWFmu370.St)
    (hf : ∀ i ∈ s, RhoBound k (C i) (f i)) :
    RhoBound k (∑ i ∈ s, C i) (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using RhoBound_zero
  | @insert a s ha ih =>
    have hfun : (fun p => ∑ i ∈ insert a s, f i p) =
        (f a + fun p => ∑ i ∈ s, f i p) := by
      funext p
      simp [Finset.sum_insert ha, Pi.add_apply]
    rw [Finset.sum_insert ha, hfun]
    exact RhoBound_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem slab_periodic {k : ℕ} {U : Point → KWFmu370.St}
    (hper : KWGraph545.PeriodicInterior k U) :
    KWGraph545.PeriodicInterior k (lphysSlab U) := by
  intro p hp j
  let v : Point := Pi.single (Fin.castSucc j) (2 * KWMW268.a k)
  have hv3 : v 3 = 0 := by
    have hne : (3 : Fin 4) ≠ Fin.castSucc j := (Fin.castSucc_lt_last j).ne'
    exact Pi.single_eq_of_ne hne _
  have hf : ∀ x ∈ KWMW272.Slab, U (x + v) = U x := fun x hx => hper x hx j
  have hfd : fderiv ℝ U (p + v) = fderiv ℝ U p := fderiv_translate_slab hf hp
  have hp3 : (p + v) 3 = p 3 := by rw [Pi.add_apply, hv3, add_zero]
  have hUp : U (p + v) = U p := hf p hp
  change lphysSlab U (p + v) = lphysSlab U p
  unfold lphysSlab
  rw [hfd, hp3, hUp]

def weightedPhysical (U : Point → St) (p : Point) : St :=
  Jop (∑ i : Fin 4, Mop i (RhoD U i p) + B1op (U p))

theorem weighted_equation (U : Point → St) {p : Point} (hp : p 3≠0) :
    p 3 • lphysSlab U p=weightedPhysical U p := by
  unfold lphysSlab weightedPhysical RhoD
  rw [←map_smul Jop,smul_add,Finset.smul_sum,smul_smul,mul_inv_cancel₀ hp,one_smul]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]

theorem weighted_bound {k : ℕ} (U : Point → St) {C : ℝ} (hC : 0≤C)
    (h0 : RhoBound k C U) (hD : ∀ i, RhoBound k C (RhoD U i)) :
    ∃ D : ℝ, 0≤D ∧ RhoBound k D (fun p => p 3 • lphysSlab U p) := by
  have hsum : RhoBound k (∑ i : Fin 4, linBound (Mop i) * C)
      (fun p => ∑ i : Fin 4, Mop i (KWXprimeU1.RhoD U i p)) :=
    RhoBound_sum Finset.univ (fun i => linBound (Mop i) * C)
      (fun i p => Mop i (KWXprimeU1.RhoD U i p))
      (fun i _ => RhoBound_lin (Mop i) (hD i))
  have hb1 : RhoBound k (linBound B1op * C)
      (fun p => B1op (U p)) :=
    RhoBound_lin B1op h0
  have hadd : RhoBound k
      ((∑ i : Fin 4, linBound (Mop i) * C) + linBound B1op * C)
      (fun p => (∑ i : Fin 4, Mop i (KWXprimeU1.RhoD U i p)) +
        B1op (U p)) :=
    RhoBound_add hsum hb1
  have hj : RhoBound k
      (linBound Jop * ((∑ i : Fin 4, linBound (Mop i) * C) + linBound B1op * C))
      (weightedPhysical U) :=
    RhoBound_lin Jop hadd
  refine ⟨linBound Jop * ((∑ i : Fin 4, linBound (Mop i) * C) + linBound B1op * C), ?_, RhoBound_congr (fun p hp => (weighted_equation U hp.2.1.ne').symm) hj⟩
  exact mul_nonneg (linBound_nonneg Jop)
    (add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (linBound_nonneg (Mop i)) hC)
      (mul_nonneg (linBound_nonneg B1op) hC))

theorem physical_realization (k : ℕ) (x : X k) :
    ∃! f : F k, EqOn (Fchart k f) (lphysSlab (Xchart k x)) (Q0box k) := by
  obtain ⟨hU,pU,eU,⟨C,hC,h0,hD⟩,_⟩ := xRep_spec x
  obtain ⟨D,hD0,hb⟩ := weighted_bound (xRep x) hC h0 hD
  have H := forcing_of_field (lphysSlab (xRep x)) (lphysSlab_continuousOn hU) (slab_periodic pU) hD0 hb
  have he : EqOn (lphysSlab (xRep x)) (lphysSlab (Xchart k x)) (Q0box k) := fun _ hp =>
    Input3AllPeriodSeparation.cartesian_congr eU hp
  obtain ⟨f,hf,hu⟩ := H
  exact ⟨f,hf.trans he,fun z hz => hu z (hz.trans he.symm)⟩

def physicalClass (k : ℕ) (x : X k) : F k := (physical_realization k x).exists.choose

theorem physicalClass_chart (k : ℕ) (x : X k) :
    EqOn (Fchart k (physicalClass k x)) (lphysSlab (Xchart k x)) (Q0box k) :=
  (physical_realization k x).exists.choose_spec

end Input3Period
