import Input3PeriodEnergy
open KWTargetPerturbation KWMW268 KWFmu370 Set
set_option autoImplicit false
noncomputable section
namespace Input3Localization

/-- Interpolation on the actual open cell. A small uniform value and a bounded
ordinary Lipschitz constant force smallness in the corrected relative-height norm. -/
theorem interpolate {k : ℕ} (F : Point → St) {S L : ℝ} (hS : 0≤S) (hL : 0≤L)
    (sup : ∀ p∈Q0box k, ‖F p‖≤S)
    (lip : ∀ p∈Q0box k, ∀ q∈Q0box k, ‖F p-F q‖≤L*dist p q) :
    Input3Period.NN k F≤S+(2*S)^(2/3:ℝ)*(4*L)^(1/3:ℝ) := by
  let C := (2*S)^(2/3:ℝ)*(4*L)^(1/3:ℝ)
  have hC : 0≤C := by dsimp [C];positivity
  have h1 : sSup (Input3Period.VSet k F)≤S := by
    apply csSup_le ⟨0,mem_insert ..⟩
    rintro _ (rfl|⟨p,hp,rfl⟩)
    · exact hS
    · exact sup p hp
  apply add_le_add h1
  apply csSup_le ⟨0,mem_insert ..⟩
  rintro _ (rfl|⟨p,hp,q,hq,hd,_,rfl⟩)
  · exact hC
  let t := dist p q/p 3
  have ht : 0<t := div_pos hd hp.2.1
  apply (div_le_iff₀ (Real.rpow_pos_of_pos ht _)).mpr
  have ha := (norm_sub_le (F p) (F q)).trans ((add_le_add (sup p hp) (sup q hq)).trans_eq (by ring : S+S=2*S))
  have hb : ‖F p-F q‖≤(4*L)*t := by
    apply (lip p hp q hq).trans
    have e : dist p q=t*p 3 := (div_mul_cancel₀ _ hp.2.1.ne').symm
    calc L*dist p q=L*(t*p 3) := congrArg (L*·) e
      _ ≤ L*(t*4) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp.2.2.le ht.le) hL
      _ = _ := by ring
  have hv := norm_nonneg (F p-F q)
  rcases eq_or_lt_of_le hv with hz | hz
  · rw [←hz];exact mul_nonneg hC (Real.rpow_nonneg ht.le _)
  have he : ‖F p-F q‖=‖F p-F q‖^(2/3:ℝ)*‖F p-F q‖^(1/3:ℝ) := by
    rw [←Real.rpow_add hz,show (2/3:ℝ)+1/3=1 by norm_num,Real.rpow_one]
  calc ‖F p-F q‖ = _ := he
    _ ≤ (2*S)^(2/3:ℝ)*((4*L)*t)^(1/3:ℝ) :=
      mul_le_mul (Real.rpow_le_rpow hv ha (by norm_num)) (Real.rpow_le_rpow hv hb (by norm_num))
        (Real.rpow_nonneg hv _) (Real.rpow_nonneg (by positivity) _)
    _ = _ := by rw [Real.mul_rpow (by positivity : 0≤4*L) ht.le];ring

end Input3Localization
