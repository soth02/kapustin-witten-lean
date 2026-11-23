import CPhysZeroFixedCorrectionQuadraticBound174
import CPhysRealZeroDomainInclusion107
import CPhysDomainPoleJetBound122
import CPhysDomainAngularPoleBound123
import CPhysHalfAngleChart144
set_option autoImplicit false
open scoped Matrix BigOperators Topology
namespace CPhysRealZeroFixedCorrectionPole174
open KWCPhys363

theorem extend_real (g : P0) (h : ℝ) (i : Fin 24) :
    extend (realInclusion g) h i = ((extend (realInclusion g) h i).re : ℂ) := by
  unfold extend
  split_ifs <;> simp [realInclusion]

theorem real_square (g : P0) (h : ℝ) :
    (∑ i : Fin 24, (extend (realInclusion g) h i).re ^ 2) =
      square (extend (realInclusion g) h) := by
  unfold square
  apply Finset.sum_congr rfl
  intro i hi
  conv_rhs => rw [extend_real g h i]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem angular_real (g : P0) (h : ℝ) (i : Fin 24) :
    angular 0 (realInclusion g) h i =
      ((G.mulVec (fun j => (extend (realInclusion g) h j).re) i) : ℂ) := by
  simp only [angular, Int.cast_zero, mul_zero, zero_mul, zero_add, mv,
    Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [extend_real g h j]
  simp only [Complex.ofReal_re]

theorem real_angular_square (g : P0) (h : ℝ) :
    (∑ i : Fin 24, (G.mulVec (fun j => (extend (realInclusion g) h j).re) i)^2) =
      square (angular 0 (realInclusion g) h) := by
  unfold square
  apply Finset.sum_congr rfl
  intro i hi
  rw [angular_real]
  simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem near_pole_chart (h : ℝ) (hh : (4 / 5 : ℝ) ≤ h) (hh1 : h < 1) :
    let t := h / (1 + s h)
    (1 / 2 : ℝ) ≤ t ∧ t < 1 ∧ (1 - t)^2 ≤ p h := by
  dsimp only
  let t := h / (1 + s h)
  have hh0 : 0 < h := by linarith
  obtain ⟨ht0, ht1, he⟩ := CPhysHalfAngleChart144.half_angle_inverse h hh0 hh1
  change 0 < t at ht0
  change t < 1 at ht1
  change 2 * t / (1 + t^2) = h at he
  have hd : 0 < 1 + t^2 := by positivity
  have ht : (1 / 2 : ℝ) ≤ t := by
    by_contra hn
    have hn' : t < 1 / 2 := lt_of_not_ge hn
    have hmul : (4 / 5 : ℝ) * (1 + t^2) ≤ 2 * t := by
      apply (le_div_iff₀ hd).mp
      rwa [he]
    have hp : 0 < (1 / 2 - t) * (2 - t) := mul_pos (by linarith) (by linarith)
    nlinarith
  have hs := (CPhysHalfAngleChart144.half_angle_chart t ht0 ht1).2.2.2.1
  rw [he] at hs
  have hδ : 1 - t ≤ s h := by
    rw [hs]
    apply (le_div_iff₀ hd).2
    nlinarith [mul_nonneg (le_of_lt ht0) (sq_nonneg (1 - t))]
  have hp : 0 ≤ p h := by unfold p; nlinarith
  have hs2 : (s h)^2 = p h := Real.sq_sqrt hp
  refine ⟨ht, ht1, ?_⟩
  nlinarith [Real.sqrt_nonneg (p h)]

theorem pole_squeeze (J : ℝ → ℝ) (C : ℝ)
    (hb : ∀ h : ℝ, (4 / 5 : ℝ) ≤ h → h < 1 → |J h| ≤ C * p h) :
    Filter.Tendsto J (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)) (nhds (0 : ℝ)) := by
  have hp : Filter.Tendsto (fun h : ℝ => C * p h)
      (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)) (nhds (0 : ℝ)) := by
    have hc : Continuous (fun h : ℝ => C * p h) :=
      continuous_const.mul (continuous_const.sub (continuous_id.pow 2))
    simpa [p] using (hc.tendsto (1 : ℝ)).mono_left
      (nhdsWithin_le_nhds : nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1) ≤ nhds 1)
  have he : ∀ᶠ h in nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1),
      |J h| ≤ C * p h := by
    have hl : ∀ᶠ h in nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1), (4 / 5 : ℝ) < h :=
      nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (4 / 5 : ℝ) < 1))
    filter_upwards [self_mem_nhdsWithin, hl] with h hi hlow
    exact hb h (le_of_lt hlow) hi.2
  have ha : Filter.Tendsto (fun h => |J h|)
      (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)) (nhds (0 : ℝ)) :=
    squeeze_zero' (Filter.Eventually.of_forall (fun h => abs_nonneg (J h))) he hp
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa only [Real.norm_eq_abs] using ha)

theorem actual_fixed_Q_current_pole_bound_and_limit
    (g : P0) (hg : D0r g) :
    let H1 : Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
      ![![CPhysZeroCorrectionBlock1PoleDivisibility165.h00, 0, 0, 0],
        ![0, (Polynomial.C (31/256 : ℝ) + Polynomial.X * (Polynomial.C (11/128 : ℝ) + Polynomial.X * (Polynomial.C (-1517/128 : ℝ) + Polynomial.X * (Polynomial.C (559/16 : ℝ) + Polynomial.X * (Polynomial.C (-3987/256 : ℝ) + Polynomial.X * (Polynomial.C (-8047/256 : ℝ) + Polynomial.X * (Polynomial.C (1355/128 : ℝ) + Polynomial.X * (Polynomial.C (1813/64 : ℝ) + Polynomial.X * (Polynomial.C (-1981/128 : ℝ) + Polynomial.X * 0))))))))), 0, 0],
        ![0, 0, 0, 0], ![0, 0, 0, 0]];
    let Hs : Fin 8 → Matrix (Fin 4) (Fin 4) (Polynomial ℝ) :=
      ![CPhysZeroCorrectionBlock0PoleDivisibility165.H0, H1,
        CPhysZeroCorrectionBlock2PoleDivisibility165.fixedH,
        CPhysZeroCorrectionBlock3PoleDivisibility165.H,
        CPhysZeroCorrectionBlock2PoleDivisibility165.fixedH,
        CPhysZeroCorrectionBlock3PoleDivisibility165.H, H1,
        CPhysZeroCorrectionBlock7PoleDivisibility165.H7];
    let b : Fin 24 → Fin 8 :=
      ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 3,
        4, 4, 5, 5, 5, 5, 6, 6, 7, 7, 7, 7];
    let l : Fin 24 → Fin 4 :=
      ![0, 1, 2, 3, 0, 1, 0, 1, 0, 1, 2, 3,
        0, 1, 0, 1, 2, 3, 0, 1, 0, 1, 2, 3];
    let Hp : Matrix (Fin 24) (Fin 24) (Polynomial ℝ) :=
      fun i j => if b i = b j then Hs (b i) (l i) (l j) else 0;
    let O : Mat24 := fun i j => CPhysZeroCertificateBasis163.colsR j i;
    let Γinv : Mat24 := Matrix.diagonal
      (fun i => (CPhysZeroCertificateBasis163.gammaR i)⁻¹);
    let Heval : ℝ → Mat24 := fun t i j => (Hp i j).eval t;
    let θ : ℝ → ℝ := fun h => h / (1 + s h);
    let Q : ℝ → Mat24 := fun h =>
      O * Γinv * ((θ h)⁻¹ • Heval (θ h)) * Γinv * O.transpose;
    let r : ℝ → R24 := fun h i => (extend (realInclusion g) h i).re;
    let JQ : ℝ → ℝ := fun h =>
      ∑ i : Fin 24, ∑ j : Fin 24, r h i * Q h i j * r h j;
    (∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, (4 / 5 : ℝ) ≤ h → h < 1 →
      |JQ h| ≤ C * p h) ∧
      Filter.Tendsto JQ (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1))
        (nhds (0 : ℝ)) := by
  intro H1 Hs b l Hp O Γinv Heval θ Q r JQ
  obtain ⟨M, hM, hfixed⟩ := CPhysZeroFixedCorrectionQuadraticBound174.literal_fixed_Q_quadratic_bound
  have hdom := CPhysRealZeroDomainInclusion107.real_zero_domain_to_complex g hg
  obtain ⟨C0, hC0, hval⟩ := CPhysDomainPoleJetBound122.domain_pole_jet_bound 0 (realInclusion g) hdom
  obtain ⟨C1, hC1, hang⟩ := CPhysDomainAngularPoleBound123.domain_angular_pole_bound 0 (realInclusion g) hdom
  have hb : ∀ h : ℝ, (4 / 5 : ℝ) ≤ h → h < 1 → |JQ h| ≤ (M * (C0 + C1)) * p h := by
    intro h hh hh1
    have hi : h ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, hh1⟩
    obtain ⟨ht, ht1, hw⟩ := near_pole_chart h hh hh1
    have hf := hfixed (θ h) ht ht1 (r h)
    have hv : (∑ i : Fin 24, (r h i)^2) ≤ C0 := by
      rw [real_square]
      exact (hval h hi).1
    have ha : (∑ i : Fin 24, (G.mulVec (r h) i)^2) ≤ C1 * p h := by
      rw [real_angular_square]
      exact hang h ⟨hi.1, le_of_lt hi.2⟩
    have hm : (1 - θ h)^2 * (∑ i : Fin 24, (r h i)^2) ≤ p h * C0 :=
      mul_le_mul hw hv (by positivity) (by unfold p; nlinarith [hi.1, hi.2])
    calc |JQ h| ≤ M * ((1 - θ h)^2 * (∑ i : Fin 24, (r h i)^2) + (∑ i : Fin 24, (G.mulVec (r h) i)^2)) := hf
      _ ≤ M * (p h * C0 + C1 * p h) :=
        mul_le_mul_of_nonneg_left (add_le_add hm ha) (le_of_lt hM)
      _ = (M * (C0 + C1)) * p h := by ring
  exact ⟨⟨M * (C0 + C1), mul_nonneg (le_of_lt hM) (add_nonneg hC0 hC1), hb⟩, pole_squeeze JQ (M * (C0 + C1)) hb⟩
end CPhysRealZeroFixedCorrectionPole174
