import KWBoundaryModel

noncomputable section
namespace KWOrdinaryRates
open KWTargetApproximation KWTargetPerturbation KWMinimumTarget KWTargetBoundary
open KWTargetOrdinaryBound KWTargetScalarResidualInput
open KWA3ScalarRescaleDefs KWA3ScalarRescaledJets KWScalarCollarData
open KWA3ScalarForcingHolder (scalarBall coefficient forcing)
open KWScalarSchauderGradient (canonicalGradient)
open scoped ContDiff

private theorem factor_square (d : Data) (q : BoundaryPoint) (y : ℝ) (i : Fin 2) :
    (distance d i (extendPoint q y))^2=(planarDistance d i q)^2+y^2 := by
  have hplan : (planarDistance d i q)^2=(q 1-center d i)^2+(q 2)^2 := Real.sq_sqrt (by positivity)
  rw [hplan]
  exact KWKnotValueGeometry.distance_square d i (extendPoint q y)

/-- The literal static scalar minus the ordinary pole. The distance in this
estimate is planar distance to the nearer of the two roots. -/
theorem scalar_barrier (b : Fin 2 → ℝ → ℝ) (q : BoundaryPoint) (y : ℝ) (hy : 0 < y)
    (hd : 0 < rootDistance (KWFixedProfiles.datum b) q) :
    let d := KWFixedProfiles.datum b
    0 ≤ ordinaryRemainder d q y ∧ ordinaryRemainder d q y ≤ (4/3:ℝ)*(y/rootDistance d q)^2 := by
  let d := KWFixedProfiles.datum b
  let p := extendPoint q y
  let D := rootDistance d q
  let H (i : Fin 2) := planarDistance d i q
  let V (i : Fin 2) := distance d i p
  let k := y/D
  have hD : 0 < D := hd
  have hmin (i : Fin 2) : D ≤ H i := by fin_cases i; exact min_le_left _ _; exact min_le_right _ _
  have hH (i : Fin 2) : 0 < H i := hD.trans_le (hmin i)
  have hV (i : Fin 2) : 0 ≤ V i := Real.sqrt_nonneg _
  have hsq (i : Fin 2) : (V i)^2 = (H i)^2+y^2 := factor_square d q y i
  have hlo (i : Fin 2) : H i ≤ V i := by nlinarith [hsq i,hV i,hH i,sq_nonneg y]
  have hky : k*D=y := div_mul_cancel₀ _ hD.ne'
  have hkh (i : Fin 2) : y ≤ k*H i := by
    rw [← hky]
    exact mul_le_mul_of_nonneg_left (hmin i) (div_pos hy hD).le
  let L := Real.sqrt (1+k^2)
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hLsq : L^2=1+k^2 := Real.sq_sqrt (by positivity)
  have hup (i : Fin 2) : V i ≤ L*H i := by
    apply (sq_le_sq₀ (hV i) (mul_nonneg hL (hH i).le)).mp
    have h := pow_le_pow_left₀ hy.le (hkh i) 2
    rw [mul_pow] at h
    rw [hsq,mul_pow,hLsq]
    nlinarith only [h]
  let W := H 0*H 1
  have hW : 0 < W := mul_pos (hH 0) (hH 1)
  have hprod : W ≤ V 0*V 1 := mul_le_mul (hlo 0) (hlo 1) (hH 1).le (hV 0)
  have hmaj : V 0*V 1 ≤ (1+k^2)*W := calc
    _ ≤ (L*H 0)*(L*H 1) := mul_le_mul (hup 0) (hup 1) (hV 1) (mul_nonneg hL (hH 0).le)
    _ = (1+k^2)*W := by rw [← hLsq]; dsimp [W]; ring
  have hh : y^2 ≤ k^2*W := calc
    y^2 = y*y := sq y
    _ ≤ (k*H 0)*(k*H 1) := mul_le_mul (hkh 0) (hkh 1) hy.le (hy.trans_le (hkh 0)).le
    _ = _ := by dsimp [W]; ring
  have bounds := (Classical.choose_spec KWExistentialSource.reference).2 (KWScalarCoordinateBridge.spatialPoint p) hy
  change Real.log (y*(V 0*V 1)) ≤ U d p ∧ U d p ≤ Real.log (y*((V 0*V 1)+y^2/3)) at bounds
  change 0 ≤ U d p-Real.log (y*boundaryModulus d q) ∧ U d p-Real.log (y*boundaryModulus d q) ≤ _
  rw [modulus_product]
  change 0 ≤ U d p-Real.log (y*W) ∧ U d p-Real.log (y*W) ≤ 4/3*k^2
  have hnum : 0 < y*(V 0*V 1+y^2/3) := mul_pos hy (by linarith [hW.trans_le hprod,sq_nonneg y])
  constructor
  · exact sub_nonneg.mpr ((Real.log_le_log (mul_pos hy hW) (mul_le_mul_of_nonneg_left hprod hy.le)).trans bounds.1)
  · calc
      _ ≤ Real.log (y*(V 0*V 1+y^2/3))-Real.log (y*W) := sub_le_sub_right bounds.2 _
      _ = _ := (Real.log_div hnum.ne' (mul_pos hy hW).ne').symm
      _ ≤ _ := Real.log_le_sub_one_of_pos (div_pos hnum (mul_pos hy hW))
      _ ≤ 4/3*k^2 := by
        rw [sub_le_iff_le_add,div_le_iff₀ (mul_pos hy hW)]
        rw [show (4/3*k^2+1)*(y*W)=y*((4/3*k^2+1)*W) by ring]
        apply mul_le_mul_of_nonneg_left _ hy.le
        linarith only [hmaj,hh]

/-- Endpoint exponent two for the actual scalar value, gradient, and Hessian
in a single thin collar of every ordinary boundary point. -/
theorem thin_jets (b : Fin 2 → ℝ → ℝ) : ThinScalarJets (KWFixedProfiles.datum b) 2 := by
  let d := KWFixedProfiles.datum b
  have hs : ScalarData d := KWReferenceCurvature.scalar_data
  obtain ⟨Q,hQ,hq,hqlip⟩ := KWA3ScalarForcingHolder.coefficient_uniform
  obtain ⟨C,hC,est⟩ := KWSmallValueGradient.small_value_jet_bound
    KWActualScalarSchauder.actual_classical_scalar_schauder 8 8 Q (by norm_num) (by norm_num) hQ
  refine ⟨1/4,by norm_num,le_rfl,max 2 C,le_trans (by norm_num : (0:ℝ) ≤ 2) (le_max_left _ _),?_⟩
  intro q y hy hthin
  let p := extendPoint q y
  let D := rootDistance d q
  have hD : 0 < D := by change y < 1/4*D at hthin; linarith
  have hp : p 3 = y := rfl
  have hpq : boundaryPoint p = q := by ext i; fin_cases i <;> rfl
  have hthin' : p 3 < rootDistance d (boundaryPoint p)/4 := by rw [hp,hpq]; linarith
  have ratio (z : Spatial) (hz : z ∈ scalarBall) := KWScalarCollarNormalization.height_cube_ratio d p hy hthin' z hz
  have hS : 0 ≤ (y/D)^2 := sq_nonneg _
  have hsmall : y/D ≤ 1 := (div_le_one hD).mpr (by change y < 1/4*D at hthin; linarith)
  have hS1 : (y/D)^2 ≤ 1 := by nlinarith [div_pos hy hD]
  have hval (z : Spatial) (hz : z ∈ scalarBall) : |rescaledRemainder d p z| ≤ 8*((y/D)^2) := by
    let w := transversePoint p (p 3) z
    obtain ⟨hreg,hr⟩ := ratio z hz
    have hwD := KWA3ScalarCompactJets.root_distance_positive d _ hreg.2
    have h := scalar_barrier b (boundaryPoint w) (w 3) hreg.1 hwD
    change |KWActualRemainderJets.scalarRemainder d w| ≤ _
    rw [KWActualRemainderJets.scalar_remainder_eq d w hreg.1 hreg.2,abs_of_nonneg h.1]
    apply h.2.trans
    rw [hp,hpq] at hr
    have hsq := pow_le_pow_left₀ (div_pos hreg.1 hwD).le hr 2
    change (w 3 / rootDistance d (boundaryPoint w))^2 ≤ (2*(y/D))^2 at hsq
    nlinarith only [hsq,hS]
  have hj := est ((y/D)^2) hS (rescaledRemainder d p) coefficient
    (rescaled_smooth d hs.1 p scalarBall (fun z hz => (ratio z hz).1))
    (fun z hz => (hval z hz).trans (by linarith)) hval hq hqlip (by
      intro z hz
      rw [rescaled_remainder_equation d hs.1 hs.2.1 p z hy.ne' (ratio z hz).1]
      simp only [coefficient,div_eq_mul_inv,mul_comm])
  have hz : (0:Spatial) ∈ scalarBall := by simp [scalarBall]
  have value := scalar_barrier b q y hy hD
  have hC' := mul_le_mul_of_nonneg_right (le_max_right (2:ℝ) C) hS
  rw [Real.rpow_two]
  refine ⟨?_,?_,?_⟩
  · rw [abs_of_nonneg value.1]
    exact value.2.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left (2:ℝ) C] : (4/3:ℝ) ≤ max 2 C) hS)
  · intro i
    have h := (norm_le_pi_norm (canonicalGradient (rescaledRemainder d p) 0) i).trans hj.1
    change |spatialDeriv (rescaledRemainder d p) 0 i| ≤ _ at h
    rw [rescaled_gradient d hs.1 p 0 (ratio 0 hz).1 i,center_point,abs_mul,hp,abs_of_pos hy] at h
    exact h.trans hC'
  · intro i j
    have h := ((norm_le_pi_norm (hessian (rescaledRemainder d p) 0 i) j).trans
      (norm_le_pi_norm (hessian (rescaledRemainder d p) 0) i)).trans hj.2
    change |hessian (rescaledRemainder d p) 0 i j| ≤ _ at h
    rw [rescaled_hessian d hs.1 p 0 (ratio 0 hz).1 i j,center_point,abs_mul,hp,abs_of_nonneg (sq_nonneg y)] at h
    exact h.trans hC'

/-- The lower barrier forces the same quadratic order at every ordinary point
with height at most its planar distance to the nearer root. -/
theorem quadratic_lower (b : Fin 2 → ℝ → ℝ) (q : BoundaryPoint) (y : ℝ) (hy : 0 < y)
    (hthin : y ≤ rootDistance (KWFixedProfiles.datum b) q) :
    let d := KWFixedProfiles.datum b
    (1/4:ℝ)*(y/rootDistance d q)^2 ≤ ordinaryRemainder d q y := by
  let d := KWFixedProfiles.datum b
  let D := rootDistance d q
  let p := extendPoint q y
  let H (i : Fin 2) := planarDistance d i q
  let V (i : Fin 2) := distance d i p
  have hD : 0 < D := hy.trans_le hthin
  have hH (i : Fin 2) : 0 < H i := by
    fin_cases i
    · exact hD.trans_le (min_le_left _ _)
    · exact hD.trans_le (min_le_right _ _)
  have hV (i : Fin 2) : 0 ≤ V i := Real.sqrt_nonneg _
  have hsq (i : Fin 2) : (V i)^2 = (H i)^2+y^2 := factor_square d q y i
  have hle (i : Fin 2) : H i ≤ V i := by nlinarith [hsq i,hV i,hH i,sq_nonneg y]
  have hlog (i : Fin 2) : 0 ≤ Real.log (V i/H i) := Real.log_nonneg ((le_div_iff₀ (hH i)).mpr (by simpa using hle i))
  have bounds := (Classical.choose_spec KWExistentialSource.reference).2 (KWScalarCoordinateBridge.spatialPoint p) hy
  change Real.log (y*(V 0*V 1)) ≤ U d p ∧ _ at bounds
  have hl : Real.log (V 0/H 0)+Real.log (V 1/H 1) ≤ ordinaryRemainder d q y := by
    unfold ordinaryRemainder
    rw [modulus_product]
    apply (le_sub_iff_add_le).mpr
    calc
      _ = Real.log (y*(V 0*V 1)) := by
        rw [Real.log_div (hH 0 |>.trans_le (hle 0)).ne' (hH 0).ne',
          Real.log_div (hH 1 |>.trans_le (hle 1)).ne' (hH 1).ne']
        change _ + Real.log (y*(H 0*H 1)) = _
        rw [Real.log_mul hy.ne' (mul_pos (hH 0) (hH 1)).ne',Real.log_mul (hH 0).ne' (hH 1).ne',
          Real.log_mul hy.ne' (mul_pos ((hH 0).trans_le (hle 0)) ((hH 1).trans_le (hle 1))).ne',
          Real.log_mul ((hH 0).trans_le (hle 0)).ne' ((hH 1).trans_le (hle 1)).ne']
        ring
      _ ≤ _ := bounds.1
  obtain ⟨i,hi⟩ : ∃ i : Fin 2, H i=D := by
    rcases le_total (H 0) (H 1) with h|h
    · exact ⟨0,(min_eq_left h).symm⟩
    · exact ⟨1,(min_eq_right h).symm⟩
  have single : Real.log (V i/H i) ≤ ordinaryRemainder d q y := by
    apply le_trans _ hl
    fin_cases i
    · exact le_add_of_nonneg_right (hlog 1)
    · exact le_add_of_nonneg_left (hlog 0)
  let x := (y/D)^2
  have hx : 0 ≤ x := sq_nonneg _
  have hrat := (div_le_one hD).mpr hthin
  have hx1 : x ≤ 1 := by dsimp [x]; nlinarith [div_pos hy hD]
  have hfac : (V i/H i)^2=1+x := by
    dsimp [x]
    rw [div_pow,hsq,hi,div_pow]
    field_simp
  have hxpos : 0 < 1+x := by linarith
  have hfrac : x/2 ≤ 1-(1+x)⁻¹ := by
    rw [inv_eq_one_div,le_sub_iff_add_le,← le_sub_iff_add_le']
    rw [div_le_iff₀ hxpos]
    nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx1)]
  have small := hfrac.trans (Real.one_sub_inv_le_log_of_pos hxpos)
  rw [← hfac,Real.log_pow] at small
  change _ * x ≤ _
  norm_num at small
  linarith only [small,single]

/-- On each compact ordinary patch the value is O(y²), the first derivatives
are O(y), and all nine second derivatives are bounded by one constant. -/
theorem compact_jets (b : Fin 2 → ℝ → ℝ) (K : Set BoundaryPoint) (hK : IsCompact K)
    (ho : K ⊆ ordinaryBoundary (KWFixedProfiles.datum b)) :
    let d := KWFixedProfiles.datum b
    ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ p : Point, boundaryPoint p ∈ K → 0 < p 3 → p 3 < δ →
      |KWActualRemainderJets.scalarRemainder d p| ≤ C*(p 3)^2 ∧
      (∀ i, |gradientError d p i| ≤ C*p 3) ∧ (∀ i j, |hessianError d p i j| ≤ C) := by
  let d := KWFixedProfiles.datum b
  obtain ⟨C,hC,δ,hδ,bound⟩ := KWA3ScalarCompactJets.compact_scalar_jets d 2 (by norm_num) (thin_jets b) K hK ho
  refine ⟨C,hC,δ,hδ,?_⟩
  intro p hp hy hr
  obtain ⟨v,g,h⟩ := bound p hp hy hr
  rw [Real.rpow_two] at v g h
  refine ⟨v,fun i => (mul_le_mul_left hy).mp ?_,fun i j => (mul_le_mul_left (sq_pos_of_pos hy)).mp ?_⟩
  · simpa only [pow_two,mul_left_comm,mul_assoc,mul_comm] using g i
  · simpa only [mul_comm] using h i j

end KWOrdinaryRates
