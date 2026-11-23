import CPhysDomainPoleJetBound122
import CPhysDomainConnectionPoleWeight132
import CPhysOutputTnPrincipalSplit115
import CPhysLiteralCurrentSquareBound127

set_option autoImplicit false
namespace CPhysDomainBnDensityBound125

open KWCPhys363

/-- Literal coefficient families of the split output after factoring `s⁻¹` from `C h`. -/
noncomputable def BY (h : ℝ) : Mat24 := (M h).transpose * Y
noncomputable def BV (h : ℝ) : Mat24 := (M h).transpose * V0 h

theorem square_neg (v : C24) : square (-v) = square v := by
  simp only [square, Pi.neg_apply, norm_neg]

theorem square_sub_le (x y : C24) : square (x - y) ≤ 2 * square x + 2 * square y := by
  rw [sub_eq_add_neg]
  have := CPhysDomainConnectionPoleWeight132.square_add_le x (-y)
  rwa [square_neg] at this

/-- Finite-dimensional action bound for the literal coordinate square. -/
theorem square_mv_le (B : Mat24) (v : C24) (R : ℝ)
    (hR : ‖(fun i k => B i k : Fin 24 → Fin 24 → ℝ)‖ ≤ R) :
    square (mv B v) ≤ 13824 * R ^ 2 * square v := by
  have h0 : 0 ≤ ‖(fun i k => B i k : Fin 24 → Fin 24 → ℝ)‖ := norm_nonneg _
  have hR0 : 0 ≤ R := h0.trans hR
  have hn : ‖mv B v‖ ≤ 24 * R * ‖v‖ :=
    (CPhysLiteralCurrentSquareBound127.mv_norm_le B v).trans (by gcongr)
  have hn2 : ‖mv B v‖ ^ 2 ≤ (24 * R * ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hv := CPhysLiteralCurrentSquareBound127.norm_sq_le_square v
  calc
    square (mv B v) ≤ 24 * ‖mv B v‖ ^ 2 := CPhysDomainPoleJetBound122.square_le_norm _
    _ ≤ 24 * (24 * R * ‖v‖) ^ 2 := by linarith
    _ = 13824 * R ^ 2 * ‖v‖ ^ 2 := by ring
    _ ≤ 13824 * R ^ 2 * square v := by gcongr

theorem mv_zero (B : Mat24) : mv B 0 = 0 := by
  funext i
  simp [mv]

/-- On the collar the whole shifted output vanishes. -/
theorem density_collar (n : ℤ) (g : P) (ε : ℝ)
    (hcol : ∀ x : Height, (x : ℝ) < ε → g x = 0) (h : ℝ) (hh : h < ε) :
    square (Tn n g h - (1 / 2 : ℂ) • extend g h) = 0 := by
  have he := CPhysDomainPoleJetBound122.collar_extend_zero g ε hcol h hh
  have hd := CPhysDomainPoleJetBound122.collar_heightDeriv_zero g ε hcol h hh
  have ha : angular n g h = 0 := by
    funext k
    simp [angular, he, mv_zero]
  simp [Tn, he, hd, ha, mv_zero, square]

theorem coefficients_bounded (δ : ℝ) (hδ : 0 < δ) : ∃ R : ℝ, 0 ≤ R ∧
    ∀ h ∈ Set.Icc δ 1,
      ‖(fun i k => BY h i k : Fin 24 → Fin 24 → ℝ)‖ ≤ R ∧
      ‖(fun i k => BV h i k : Fin 24 → Fin 24 → ℝ)‖ ≤ R := by
  have hp : Continuous p := by unfold p; fun_prop
  have hs : Continuous s := Real.continuous_sqrt.comp hp
  have hm : Continuous M := by unfold M; fun_prop
  have hY : ContinuousOn BY (Set.Icc δ 1) := by
    unfold BY
    exact (hm.matrix_transpose.matrix_mul continuous_const).continuousOn
  have hv : ContinuousOn V0 (Set.Icc δ 1) := by
    intro h hh
    have hd : h * q h ≠ 0 := by unfold q; nlinarith [sq_nonneg h, hh.1]
    have hq : ContinuousAt (fun x : ℝ => x * q x) h := by unfold q; fun_prop
    have hc1 : ContinuousAt (fun x => p x / (x * q x)) h := hp.continuousAt.div hq hd
    have hc2 : ContinuousAt (fun x : ℝ => (1 + 3*x^2) / (x * q x)) h := by
      apply ContinuousAt.div _ hq hd
      fun_prop
    exact ((hc1.smul continuousAt_const).add (hc2.smul continuousAt_const)).continuousWithinAt
  have hV : ContinuousOn BV (Set.Icc δ 1) := by
    unfold BV
    exact hm.matrix_transpose.continuousOn.mul hv
  obtain ⟨r1, hr1⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun h => (fun i k => BY h i k : Fin 24 → Fin 24 → ℝ)) hY
  obtain ⟨r2, hr2⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun h => (fun i k => BV h i k : Fin 24 → Fin 24 → ℝ)) hV
  refine ⟨max 0 (max r1 r2), le_max_left _ _, ?_⟩
  intro h hh
  constructor
  · exact (hr1 h hh).trans ((le_max_left r1 r2).trans (le_max_right 0 _))
  · exact (hr2 h hh).trans ((le_max_right r1 r2).trans (le_max_right 0 _))

theorem domain_bnDensity_bounded
    (n : ℤ) (g : KWCPhys363.P) (hg : KWCPhys363.Dn n g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, h ∈ Set.Ioo (0 : ℝ) 1 →
      KWCPhys363.square
        (KWCPhys363.Tn n g h - (1 / 2 : ℂ) • KWCPhys363.extend g h) ≤ C := by
  obtain ⟨CJ, hCJ, hJ⟩ := CPhysDomainPoleJetBound122.domain_pole_jet_bound n g hg
  obtain ⟨CF, hCF, hF⟩ :=
    CPhysDomainConnectionPoleWeight132.domain_connection_angular_pole_bound n g hg
  obtain ⟨ε, hε, hcol⟩ := hg.2
  let δ : ℝ := min ε 1
  have hδ : 0 < δ := lt_min hε one_pos
  obtain ⟨R, hR, hb⟩ := coefficients_bounded δ hδ
  let RX : ℝ := ‖(fun i k => X i k : Fin 24 → Fin 24 → ℝ)‖
  have hRX : 0 ≤ RX := norm_nonneg _
  refine ⟨13824 * (8 * RX ^ 2 * CJ + 8 * R ^ 2 * CF + 4 * R ^ 2 * CJ) + CJ,
    by positivity, fun h hh => ?_⟩
  by_cases hhε : h < ε
  · rw [density_collar n g ε hcol h hhε]
    positivity
  have hδh : δ ≤ h := (min_le_left ε 1).trans (not_lt.mp hhε)
  have hbh := hb h ⟨hδh, hh.2.le⟩
  obtain ⟨hE, hE'⟩ := hJ h hh
  have hFh := hF h hh
  have hp : 0 < p h := by unfold p; nlinarith [hh.1, hh.2]
  have hs2 : s h ^ 2 = p h := Real.sq_sqrt hp.le
  have hs0 : s h ≠ 0 := by
    intro h0; rw [h0] at hs2; linarith
  set E := extend g h
  set E' := heightDeriv g h
  set F := angular n g h + (a h : ℂ) • mv L E
  have hsplit := CPhysOutputTnPrincipalSplit115.Tn_principal_split n g h hh.1 hh.2
  have hC : (M h).transpose * C h = (s h)⁻¹ • BY h := by
    unfold C BY; rw [Matrix.mul_smul]
  rw [hC, CPhysFrameMatrixActionLinearity108.mv_smul_mat] at hsplit
  rw [hsplit]
  set t1 : C24 := ((-(s h) : ℝ) : ℂ) • mv X E'
  set t2 : C24 := (((s h)⁻¹ : ℝ) : ℂ) • mv (BY h) F
  set t3 : C24 := mv (BV h) E
  have hhalf : (1 / 2 : ℂ) • E = ((1 / 2 : ℝ) : ℂ) • E := by norm_num
  have q1 : square t1 ≤ 13824 * RX ^ 2 * CJ := by
    have hX := square_mv_le X E' RX le_rfl
    calc
      square t1 = (-(s h)) ^ 2 * square (mv X E') :=
        CPhysDomainConnectionPoleWeight132.square_real_smul _ _
      _ = p h * square (mv X E') := by rw [neg_sq, hs2]
      _ ≤ p h * (13824 * RX ^ 2 * square E') := by gcongr
      _ = 13824 * RX ^ 2 * (p h * square E') := by ring
      _ ≤ 13824 * RX ^ 2 * CJ := by gcongr
  have q2 : square t2 ≤ 13824 * R ^ 2 * CF := by
    have hY := square_mv_le (BY h) F R hbh.1
    have hinv : (s h)⁻¹ ^ 2 * p h = 1 := by
      rw [← hs2, inv_pow]; field_simp
    calc
      square t2 = (s h)⁻¹ ^ 2 * square (mv (BY h) F) :=
        CPhysDomainConnectionPoleWeight132.square_real_smul _ _
      _ ≤ (s h)⁻¹ ^ 2 * (13824 * R ^ 2 * square F) := by gcongr
      _ ≤ (s h)⁻¹ ^ 2 * (13824 * R ^ 2 * (CF * p h)) := by gcongr
      _ = 13824 * R ^ 2 * CF * ((s h)⁻¹ ^ 2 * p h) := by ring
      _ = 13824 * R ^ 2 * CF := by rw [hinv, mul_one]
  have q3 : square t3 ≤ 13824 * R ^ 2 * CJ := by
    have hV := square_mv_le (BV h) E R hbh.2
    calc
      square t3 ≤ 13824 * R ^ 2 * square E := hV
      _ ≤ 13824 * R ^ 2 * CJ := by gcongr
  have q4 : square ((1 / 2 : ℂ) • E) ≤ CJ / 4 := by
    rw [hhalf, CPhysDomainConnectionPoleWeight132.square_real_smul]
    linarith
  have a1 := CPhysDomainConnectionPoleWeight132.square_add_le t1 t2
  have a2 := CPhysDomainConnectionPoleWeight132.square_add_le (t1 + t2) t3
  have a3 := square_sub_le (t1 + t2 + t3) ((1 / 2 : ℂ) • E)
  show square (t1 + t2 + t3 - (1 / 2 : ℂ) • E) ≤ _
  linarith
end CPhysDomainBnDensityBound125
