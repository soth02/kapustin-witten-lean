import JMBQuantitative
set_option autoImplicit false
open scoped BigOperators ContDiff
open KWCPhys363
namespace JMBOutput
open CPhysDomainBnDensityBound125
/-- Quantitative pointwise specialization of the accepted output calculation.
Unlike its per-profile existential, this accepts common jet constants explicitly. -/
theorem output_bound (n : ℤ) (g : P) (h R RX CJ CF : ℝ)
    (hh : h ∈ Set.Ioo (0 : ℝ) 1)
    (hR : 0 ≤ R) (hCJ : 0 ≤ CJ) (hCF : 0 ≤ CF)
    (hRX : ‖(fun i k => X i k : Fin 24 → Fin 24 → ℝ)‖ ≤ RX)
    (hbh : ‖(fun i k => BY h i k : Fin 24 → Fin 24 → ℝ)‖ ≤ R ∧
      ‖(fun i k => BV h i k : Fin 24 → Fin 24 → ℝ)‖ ≤ R)
    (hE : square (extend g h) ≤ CJ)
    (hE' : p h * square (heightDeriv g h) ≤ CJ)
    (hFh : square (angular n g h + (a h : ℂ) • mv L (extend g h)) ≤ CF * p h) :
    square (Tn n g h - (1 / 2 : ℂ) • extend g h) ≤
      13824 * (8 * RX^2 * CJ + 8 * R^2 * CF + 4 * R^2 * CJ) + CJ := by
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
    have hX := square_mv_le X E' RX hRX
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
end JMBOutput
