import Input3PeriodDilation
open Set KWTargetPerturbation KWMW268 KWMW272 KWFmu370
open Input3Period
set_option autoImplicit false
noncomputable section
namespace Input3PeriodApprox

theorem unrestricted_difference {k : ℕ} {B : ℝ} {U : Point→St} (hB : 0≤B) (h : RhoBound k B U)
    {p q : Point} (hp : p∈Q0box k) (hq : q∈Q0box k) :
    ‖U p-U q‖ ≤ (4*B)*(dist p q/p 3)^(1/3:ℝ) := by
  have h0 : 0≤dist p q/p 3 := div_nonneg dist_nonneg hp.2.1.le
  by_cases d : dist p q≤p 3/2
  · exact (h.2 p hp q hq d).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg h0 _))
  have hhalf : (1/2:ℝ)≤dist p q/p 3 := (le_div_iff₀ hp.2.1).mpr (by linarith [lt_of_not_ge d])
  have hh : (1/2:ℝ) ≤ (1/2:ℝ)^(1/3:ℝ) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (by norm_num : 0<(1/2:ℝ)) (by norm_num : (1/2:ℝ)≤1) (by norm_num : (1/3:ℝ)≤1)
  have hd := hh.trans (Real.rpow_le_rpow (by norm_num) hhalf (by norm_num))
  apply (norm_sub_le ..).trans
  nlinarith only [h.1 p hp,h.1 q hq,mul_le_mul_of_nonneg_left hd hB]

def cost (k l : ℕ) : ℝ := 4*(1+ratio k l)
theorem cost_pos (k l : ℕ) : 0<cost k l := by unfold cost;linarith [ratio_pos k l]

theorem rho_dilate {l : ℕ} (k : ℕ) {B : ℝ} {U : Point→St} (hB : 0≤B) (h : RhoBound l B U) :
    RhoBound k (cost k l*B) (U ∘ dilate k l) := by
  have hr := ratio_pos k l
  have one : 1≤cost k l := by unfold cost;linarith
  refine ⟨fun p hp => (h.1 _ (cell_map k l hp)).trans (le_mul_of_one_le_left hB one),?_⟩
  intro p hp q hq _
  have hd := dist_dilate k l p q
  have he : dist (dilate k l p) (dilate k l q)/p 3 ≤ (1+ratio k l)*(dist p q/p 3) := by
    rw [←mul_div_assoc];exact div_le_div_of_nonneg_right hd hp.2.1.le
  have hh := Real.rpow_le_rpow (div_nonneg dist_nonneg hp.2.1.le) he (by norm_num : (0:ℝ)≤1/3)
  rw [Real.mul_rpow (by linarith : 0≤1+ratio k l) (div_nonneg dist_nonneg hp.2.1.le)] at hh
  have hL : (1+ratio k l)^(1/3:ℝ) ≤ 1+ratio k l := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤1+ratio k l) (by norm_num : (1/3:ℝ)≤1)
  have H := unrestricted_difference hB h (cell_map k l hp) (cell_map k l hq)
  rw [height] at H
  apply H.trans
  apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (div_nonneg dist_nonneg hp.2.1.le) _))) (by positivity : 0≤4*B)).trans_eq
  dsimp [cost];ring

theorem rho_NN {k : ℕ} {B : ℝ} {U : Point→St} (hB : 0≤B) (h : RhoBound k B U) :
    RhoBound k (NN k U) U := by
  obtain ⟨V,H⟩ := suprema hB h
  obtain ⟨hn,hv⟩ := NN_dominates hB h
  refine ⟨hv,?_⟩;intro p hp q hq hd
  rcases (dist_nonneg (x:=p) (y:=q)).eq_or_lt with h0|h0
  · have e : p=q := dist_eq_zero.mp h0.symm
    subst q;simp
  have d := Real.rpow_pos_of_pos (div_pos h0 hp.2.1) (1/3:ℝ)
  apply (div_le_iff₀ d).mp
  exact (le_csSup H (mem_insert_of_mem _ ⟨p,hp,q,hq,h0,hd,rfl⟩)).trans
    (le_add_of_nonneg_left (le_csSup V (mem_insert ..)))

theorem NN_bound {k : ℕ} {B : ℝ} {U : Point→St} (hB : 0≤B) (h : RhoBound k B U) : NN k U≤2*B := by
  have h₁ : sSup (VSet k U)≤B := by
    apply csSup_le ⟨0,mem_insert ..⟩;rintro r (rfl|⟨p,hp,rfl⟩);exact hB;exact h.1 p hp
  have h₂ : sSup (HSet k U)≤B := by
    apply csSup_le ⟨0,mem_insert ..⟩;rintro r (rfl|⟨p,hp,q,hq,hd0,hd,rfl⟩);exact hB
    exact div_le_of_le_mul₀ (Real.rpow_pos_of_pos (div_pos hd0 hp.2.1) _).le hB (h.2 p hp q hq hd)
  unfold NN;linarith only [h₁,h₂]

end Input3PeriodApprox
