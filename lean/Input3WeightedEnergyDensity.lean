import Input3WeightedRawDescent
import Input3WeightedHeightScalars
open Set KWTargetPerturbation KWMW268 KWMW272 KWGraph545 KWFmu370 KWOneSided419
open Input3Period
open Input3AllPeriodRealization (raw T_raw)
open Input3OneSidedCut (scale rS1_le_y)
open Input3FiniteForcing (fieldSlots)
open KWXprimeU1 (RhoD)
set_option autoImplicit false
noncomputable section
namespace Input3WeightedRawDescent

theorem slot_growth {k : ℕ} {μ M : ℝ} {U : Point→St} (i : Fin 5)
    (h : RhoBound k M (normalizedSlot μ U i)) {p : Point} (hp : p∈Q0box k) :
    ‖fieldSlots U i p‖≤M*(p 3)^μ := by
  have hb := h.1 p hp
  rw [normalizedSlot,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hp.2.1 _),
    Real.rpow_neg hp.2.1.le,←div_eq_inv_mul] at hb
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hp.2.1 _)).mp hb

theorem density {k : ℕ} {μ : ℝ} {U : Point→St} (h : Bounds k μ U) (lam : ℝ) :
    ∃ D : ℝ, 0≤D ∧ ∀ p∈Q0box k, weightedDensityW rS1 lam (T268 k (raw k U)) p ≤
      D*(p 3)^(2*(μ-lam)-1) := by
  obtain ⟨M,hM,H⟩ := common h
  let e := -2*lam-1
  have hC : Continuous (fun y : ℝ => (scale y)^e) := continuous_iff_continuousAt.mpr
    (fun y => ((Real.contDiffAt_rpow_const_of_ne (p:=e) (scale_pos y).ne').comp y (Input3OneSidedCut.smooth_scale y)).continuousAt)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=4)).exists_bound_of_continuousOn hC.continuousOn
  have b0 : 0≤B := (norm_nonneg _).trans (hB 1 (by constructor <;> norm_num))
  refine ⟨B*(5*M^2),by positivity,?_⟩
  intro p hp
  let y := p 3
  have hy : 0<y := hp.2.1
  have hz (i : Fin 5) := slot_growth i (H i) hp
  have he := Filter.eventuallyEq_of_mem ((KWL0321.Q0box_open k).mem_nhds hp) (T_raw k U)
  have hR (i : Fin 4) : ‖rS1 y • fderiv ℝ (T268 k (raw k U)) p (Pi.single i 1)‖≤M*y^μ := by
    rw [he.fderiv_eq]
    apply LE.le.trans _ (hz i.succ)
    change _≤‖y • fderiv ℝ U p (Pi.single i 1)‖
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rS1_pos hy),abs_of_pos hy]
    exact mul_le_mul_of_nonneg_right (rS1_le_y _) (norm_nonneg _)
  have hj : scaledJetW rS1 (T268 k (raw k U)) p≤5*(M*y^μ)^2 := by
    have hd := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hR i) 2)
    unfold scaledJetW
    rw [T_raw k U hp]
    exact (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hz 0) 2) hd).trans_eq (by simp; ring)
  have hweight : (rS1 y)^e≤B*y^e := by
    rw [←scale_times_height hy,Real.mul_rpow (scale_pos y).le hy.le]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hy.le _)
    exact (le_abs_self _).trans (hB y ⟨hy.le,hp.2.2.le⟩)
  have hx := mul_le_mul hweight hj (show 0≤scaledJetW rS1 (T268 k (raw k U)) p by
    unfold scaledJetW;positivity) (mul_nonneg b0 (Real.rpow_nonneg hy.le _))
  change (rS1 y)^e*scaledJetW rS1 (T268 k (raw k U)) p≤_
  apply hx.trans_eq
  have hpow : y^e*(y^μ)^2=y^(2*(μ-lam)-1) := by
    rw [←Real.rpow_mul_natCast hy.le,←Real.rpow_add hy]
    congr 1;dsimp [e];ring
  change B*y^e*(5*(M*y^μ)^2)=B*(5*M^2)*y^(2*(μ-lam)-1)
  rw [←hpow]
  ring

end Input3WeightedRawDescent
