import A3HolderWeight

/-! Raw height-scale estimates imply estimates for the actual normalized
field. The derivative of the height power is accounted for explicitly. -/
noncomputable section
namespace KWA3HeightHolderNormalization
open KWTargetPerturbation KWTargetApproximation KWA3HolderSpace KWA3HolderWeight Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem normalized_pointwise {Ω : Set Point} (hΩ : HeightPatch Ω)
    (a A : ℝ) (f : Point → E)
    (hf : ∀ p∈Ω, ‖f p‖ ≤ A*(p 3)^a) :
    ∀ p∈Ω, ‖normalizedField a f p‖ ≤ A := by
  intro p hp
  have hy := (hΩ p hp).1
  rw [normalizedField,norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hy _)]
  calc
    (p 3)^(-a)*‖f p‖ ≤ (p 3)^(-a)*(A*(p 3)^a) :=
      mul_le_mul_of_nonneg_left (hf p hp) (Real.rpow_nonneg hy.le _)
    _ = A := by
      rw [mul_left_comm,←Real.rpow_add hy]
      simp

theorem normalized_difference (a : ℝ) (f : Point → E) (p q : Point)
    (hp : 0<p 3) (hq : 0<q 3) :
    normalizedField a f p-normalizedField a f q =
      (p 3)^(-a) • (f p-f q)+
        ((q 3/p 3)^a-1) • normalizedField a f q := by
  have he : (p 3)^(-a)*(q 3)^a=(q 3/p 3)^a := by
    rw [Real.div_rpow hq.le hp.le,Real.rpow_neg hp.le]
    ring
  have hqf := normalizedField_recover a f q hq
  calc
    _ = (p 3)^(-a) • (f p-f q)+
        ((p 3)^(-a) • f q-normalizedField a f q) := by
      simp only [normalizedField,smul_sub]
      abel
    _ = _ := by
      rw [←hqf,smul_smul,he,sub_smul,one_smul]

theorem height_ratio_close (p q : Point) (hp : 0<p 3)
    (hpq : dist p q≤p 3/2) :
    q 3/p 3 ∈ Icc (1/2 : ℝ) (3/2) ∧
      |q 3/p 3-1| ≤ dist p q/p 3 := by
  have hc : |p 3-q 3|≤dist p q := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs,dist_eq_norm] using norm_le_pi_norm (p-q) (3 : Fin 4)
  have hab := abs_le.mp (hc.trans hpq)
  constructor
  · constructor
    · apply (le_div_iff₀ hp).2; linarith
    · apply (div_le_iff₀ hp).2; linarith
  · rw [div_sub_one hp.ne',abs_div,abs_of_pos hp,abs_sub_comm]
    exact div_le_div_of_nonneg_right hc hp.le

theorem ratio_le_holder (gamma x : ℝ) (hgamma : 0<gamma) (hg1 : gamma≤1)
    (hx0 : 0≤x) (hx1 : x≤1) : x≤x^gamma := by
  by_cases hz : x=0
  · simp [hz,Real.zero_rpow hgamma.ne']
  · simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hx0 (Ne.symm hz)) hx1 hg1

/-- The close-pair estimate is normalized using the actual ratio power.
The constant L is generated from its derivative by rpow_ratio_lipschitz. -/
theorem normalized_close_pairs {Ω : Set Point} (hΩ : HeightPatch Ω)
    (a gamma A B : ℝ) (hgamma : 0<gamma) (hg1 : gamma≤1)
    (hA : 0≤A) (hB : 0≤B) (f : Point → E)
    (hval : ∀ p∈Ω, ‖f p‖≤A*(p 3)^a)
    (hraw : ∀ p∈Ω, ∀ q∈Ω, dist p q<p 3/16 →
      ‖f p-f q‖≤B*(p 3)^a*(dist p q/p 3)^gamma) :
    ∃ D : ℝ, 0≤D ∧ ∀ p∈Ω, ∀ q∈Ω, dist p q<p 3/16 →
      ‖normalizedField a f p-normalizedField a f q‖≤D*(dist p q/p 3)^gamma := by
  obtain ⟨L,hL,hLip⟩ := rpow_ratio_lipschitz a
  refine ⟨B+L*A,by positivity,?_⟩
  intro p hp q hq hpq
  have hy := (hΩ p hp).1
  have hqy := (hΩ q hq).1
  have hhalf : dist p q≤p 3/2 := by linarith
  have hr := height_ratio_close p q hy hhalf
  have hx0 : 0≤dist p q/p 3 := div_nonneg dist_nonneg hy.le
  have hx1 : dist p q/p 3≤1 := (div_le_iff₀ hy).2 (by linarith)
  have hpow := ratio_le_holder gamma _ hgamma hg1 hx0 hx1
  have hlip : |(q 3/p 3)^a-1|≤L*(dist p q/p 3)^gamma :=
    (hLip _ hr.1).trans ((mul_le_mul_of_nonneg_left hr.2 hL).trans
      (mul_le_mul_of_nonneg_left hpow hL))
  have hfirst : ‖(p 3)^(-a) • (f p-f q)‖≤B*(dist p q/p 3)^gamma := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hy _)]
    calc
      _ ≤ (p 3)^(-a)*(B*(p 3)^a*(dist p q/p 3)^gamma) :=
        mul_le_mul_of_nonneg_left (hraw p hp q hq hpq) (Real.rpow_nonneg hy.le _)
      _ = _ := by
        have hc : (p 3)^(-a)*(p 3)^a=1 := by rw [←Real.rpow_add hy]; simp
        calc
          _ = ((p 3)^(-a)*(p 3)^a)*(B*(dist p q/p 3)^gamma) := by ring
          _ = _ := by rw [hc,one_mul]
  have hsecond : ‖((q 3/p 3)^a-1) • normalizedField a f q‖≤
      (L*A)*(dist p q/p 3)^gamma := by
    rw [norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ (L*(dist p q/p 3)^gamma)*A := mul_le_mul hlip
        (normalized_pointwise hΩ a A f hval q hq) (norm_nonneg _)
        (mul_nonneg hL (Real.rpow_nonneg hx0 _))
      _ = _ := by ring
  rw [normalized_difference a f p q hy hqy]
  exact (norm_add_le _ _).trans ((add_le_add hfirst hsecond).trans_eq (by ring))

end KWA3HeightHolderNormalization
