import ActualRemainderJets
import OrdinaryReferenceBounds
import OrdinaryUniformJets

/-! Quantitative bounds for the actual Higgs remainder and its actual first
derivatives. The finite scalar collar hypothesis remains explicit; no field
or source bound, derivative array, or third scalar derivative is supplied. -/
noncomputable section
namespace KWActualHiggsRemainderBounds
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary
open KWTargetOrdinaryBound KWTargetScalarResidualInput
open KWActualRemainderJets KWOrdinaryReferenceBounds KWOrdinaryTransitionRegion
open KWStaticKWAlgebra KWMinimumTarget
open KWStaticKWDerivatives (coordDeriv coordDeriv_eq timeSpatial)
open KWTargetFermiProfileTangential

private theorem abs_sub_bound (a b : ℝ) : |a-b|≤|a|+|b| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)

private theorem exp_difference (C x : ℝ) (hC : 0≤C) (hx : |x|≤C) :
    |Real.exp x-1|≤Real.exp C*|x| := by
  have hCe : 1≤Real.exp C := Real.one_le_exp_iff.mpr hC
  have he : Real.exp x≤Real.exp C := Real.exp_le_exp.mpr ((le_abs_self x).trans hx)
  have hn := Real.add_one_le_exp (-x)
  by_cases hsign : 0≤x
  · rw [abs_of_nonneg hsign]
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hsign))]
    have hp := mul_le_mul_of_nonneg_left hn (Real.exp_pos x).le
    have hi : Real.exp x*Real.exp (-x)=1 := by rw [←Real.exp_add]; simp
    rw [hi] at hp
    nlinarith [mul_le_mul_of_nonneg_right he hsign]
  · have hx0 := le_of_not_ge hsign
    rw [abs_of_nonpos hx0,abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hx0))]
    have hl := Real.add_one_le_exp x
    nlinarith [mul_le_mul_of_nonneg_right hCe (neg_nonneg.mpr hx0)]

private theorem time_spatial_bound (v : Fin 3→ℝ) (C : ℝ) (hC : 0≤C)
    (hv : ∀i, |v i|≤C) (axis : Fin 4) : |timeSpatial v axis|≤C := by
  fin_cases axis
  · simpa [timeSpatial] using hC
  · simpa [timeSpatial] using hv 0
  · simpa [timeSpatial] using hv 1
  · simpa [timeSpatial] using hv 2

private theorem phase_products (d : Data) (p : Point)
    (ho : boundaryPoint p∈ordinaryBoundary d) (C : ℝ)
    (hC : 0≤C) (axis : Fin 4)
    (hh : ∀k:Fin 3, |coordDeriv (fun q=>boundaryT1 d (boundaryPoint q) k) p axis|≤C) :
    ∀k:Fin 3, |phaseRate d p axis*boundaryT1 d (boundaryPoint p) k|≤C ∧
      |phaseRate d p axis*boundaryT2 d (boundaryPoint p) k|≤C := by
  have htwo (k : Fin 3) : |phaseRate d p axis*boundaryT2 d (boundaryPoint p) k|≤C := by
    simpa only [coordDeriv_eq (phase_has_coord_derivatives d p ho axis k)] using hh k
  intro k
  refine ⟨?_,htwo k⟩
  fin_cases k
  · simpa [boundaryT1,M1,Pi.smul_apply] using hC
  · simpa [boundaryT1,boundaryT2,M1,M2,Pi.smul_apply] using htwo 2
  · have h := htwo 1
    simpa [boundaryT1,boundaryT2,M1,M2,Pi.smul_apply,abs_mul] using h

private theorem field_norm_bound (A : Fields) (C : ℝ) (hC : 0≤C)
    (h : ∀i k, |A i k|≤C) : ‖A‖≤C := by
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg hC).mpr
  exact h i

set_option maxHeartbeats 800000 in
/-- The height and constant precede every point, height, field component and
derivative direction. Derivatives are the canonical derivatives of the actual
Higgs remainder, obtained from the certified actual-field jet theorem. -/
theorem higgs_bounds (d : Data) (hd : ValidData d) (hs : ScalarSmooth d)
    (beta : ℝ) (hb1 : 1<beta) (_hb2 : beta<2) (hj : ThinScalarJets d beta) :
    ∃eta:ℝ, 0<eta ∧ eta<d.Y ∧ ∃C:ℝ, 0≤C ∧
      ∀q∈ordinaryRegion d, ∀y:ℝ, 0<y → y<eta →
        ‖higgsRemainder d (extendPoint q y)‖≤C*y^(beta-1) ∧
        (∀axis:Fin 4,
          ‖(fun i k=>coordDeriv (fun p=>higgsRemainder d p i k)
            (extendPoint q y) axis : Fields)‖≤C*y^(beta-2)) := by
  obtain ⟨eta,heta,hetaY,c,hc,hscalar⟩ :=
    KWOrdinaryUniformJets.uniform_jets d hd beta (by linarith) hj
  obtain ⟨P,hP,hphase⟩ := phase_bounds d hd
  let E := Real.exp c
  let B := E*c
  let C := c+B+(E*c+B+B*P)
  have hE : 0<E := Real.exp_pos c
  have hB : 0≤B := mul_nonneg hE.le hc
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨min eta 1,lt_min heta zero_lt_one,(min_le_left _ _).trans_lt hetaY,C,hC,?_⟩
  intro q hq y hy hyeta
  have hyeta' : y<eta := hyeta.trans_le (min_le_left _ _)
  have hy1 : y≤1 := (hyeta.trans_le (min_le_right _ _)).le
  have hp : extendPoint q y∈halfSpace := hy
  have hproj : boundaryPoint (extendPoint q y)=q := by ext i; fin_cases i <;> rfl
  have ho : boundaryPoint (extendPoint q y)∈ordinaryBoundary d := by
    rw [hproj]; exact ordinary_region_off_roots d hd hq
  obtain ⟨hv,hg,hh⟩ := hscalar q hq y hy hyeta'
  have hv' : |scalarRemainder d (extendPoint q y)|≤c*y^beta := by
    simpa only [scalar_remainder_eq d (extendPoint q y) hp ho,hproj] using hv
  have hv0 : |-(scalarRemainder d (extendPoint q y))|≤c := by
    rw [abs_neg]
    exact hv'.trans (by nlinarith [Real.rpow_le_one hy.le hy1 (show 0≤beta by linarith)])
  have he : Real.exp (-scalarRemainder d (extendPoint q y))≤E :=
    Real.exp_le_exp.mpr ((le_abs_self _).trans hv0)
  have hexp : |Real.exp (-scalarRemainder d (extendPoint q y))-1|≤B*y^beta := by
    have h := exp_difference c (-scalarRemainder d (extendPoint q y)) hc hv0
    rw [abs_neg] at h
    exact h.trans (by dsimp [B,E]; nlinarith [mul_le_mul_of_nonneg_left hv' (Real.exp_pos c).le])
  have hp1 : y^beta/y=y^(beta-1) := by rw [Real.rpow_sub hy,Real.rpow_one]
  have hp2 : y^beta/y^2=y^(beta-2) := by rw [Real.rpow_sub hy,Real.rpow_two]
  have hp12 : y^(beta-1)/y=y^(beta-2) := by
    calc _=y^((beta-1)-1) := by
           simpa only [Real.rpow_one] using (Real.rpow_sub hy (beta-1) 1).symm
         _=y^(beta-2) := by congr 1; ring
  have hpow : y^(beta-1)≤y^(beta-2) := by
    exact Real.rpow_le_rpow_of_exponent_ge hy hy1 (by linarith)
  have hg' (i:Fin 3) : |gradientError d (extendPoint q y) i|≤c*y^(beta-1) := by
    have h := (le_div_iff₀ hy).mpr (by simpa [mul_comm] using hg i)
    calc _≤(c*y^beta)/y := h
         _=c*y^(beta-1) := by rw [mul_div_assoc,hp1]
  have hh' (i j:Fin 3) : |hessianError d (extendPoint q y) i j|≤c*y^(beta-2) := by
    have h := (le_div_iff₀ (sq_pos_of_pos hy)).mpr (by simpa [mul_comm] using hh i j)
    calc _≤(c*y^beta)/y^2 := h
         _=c*y^(beta-2) := by rw [mul_div_assoc,hp2]
  let amp := (Real.exp (-scalarRemainder d (extendPoint q y))-1)/y
  have hamp : |amp|≤B*y^(beta-1) := by
    dsimp [amp]
    rw [abs_div,abs_of_pos hy]
    calc _≤(B*y^beta)/y := div_le_div_of_nonneg_right hexp hy.le
         _=B*y^(beta-1) := by rw [mul_div_assoc,hp1]
  have hbC : B≤C := by dsimp [C]; nlinarith [mul_nonneg hB hP]
  have hcC : c≤C := by dsimp [C]; nlinarith [mul_nonneg hB hP]
  have hjetC : E*c+B+B*P≤C := by dsimp [C]; linarith
  have hphaseValues (k:Fin 3) :
      |boundaryT1 d (boundaryPoint (extendPoint q y)) k|≤1 ∧
      |boundaryT2 d (boundaryPoint (extendPoint q y)) k|≤1 := by
    simpa only [hproj] using ⟨(hphase q hq y 0 k).1,(hphase q hq y 0 k).2.1⟩
  have hunitT (k:Fin 3) : |T k|≤1 := by fin_cases k <;> norm_num [T]
  constructor
  · apply field_norm_bound _ _ (mul_nonneg hC (Real.rpow_nonneg hy.le _))
    intro i k
    have hu1 := (hphaseValues k).1
    have hu2 := (hphaseValues k).2
    have hgk := (mul_le_mul_of_nonneg_left (hunitT k)
      (abs_nonneg (gradientError d (extendPoint q y) 2))).trans (by simpa using hg' 2)
    have hbk1 := (mul_le_mul_of_nonneg_left hu1 (abs_nonneg amp)).trans (by simpa using hamp)
    have hbk2 := (mul_le_mul_of_nonneg_left hu2 (abs_nonneg amp)).trans (by simpa using hamp)
    fin_cases i
    · apply le_trans ?_ (mul_le_mul_of_nonneg_right hcC (Real.rpow_nonneg hy.le _))
      simpa [higgsRemainder,Pi.smul_apply,abs_mul] using hgk
    · apply le_trans ?_ (mul_le_mul_of_nonneg_right hbC (Real.rpow_nonneg hy.le _))
      simpa [higgsRemainder,Pi.smul_apply,abs_mul,amp] using hbk1
    · apply le_trans ?_ (mul_le_mul_of_nonneg_right hbC (Real.rpow_nonneg hy.le _))
      simpa [higgsRemainder,Pi.smul_apply,abs_mul,amp] using hbk2
    · simpa [higgsRemainder] using mul_nonneg hC (Real.rpow_nonneg hy.le (beta-1))
  · intro axis
    have hpp := phase_products d (extendPoint q y) ho P hP axis
      (fun k=>(hphase q hq y axis k).2.2.1)
    have hgaxis := time_spatial_bound _ _ (mul_nonneg hc (Real.rpow_nonneg hy.le _)) hg' axis
    have hhaxis := time_spatial_bound _ _ (mul_nonneg hc (Real.rpow_nonneg hy.le _)) (hh' 2) axis
    let db := -Real.exp (-scalarRemainder d (extendPoint q y))*
      timeSpatial (gradientError d (extendPoint q y)) axis/y-
      (Real.exp (-scalarRemainder d (extendPoint q y))-1)*(if axis=3 then 1 else 0)/y^2
    have hdb : |db|≤(E*c+B)*y^(beta-2) := by
      have hz : |(if axis=3 then 1 else 0 : ℝ)|≤1 := by split_ifs <;> norm_num
      have hfirst : |-Real.exp (-scalarRemainder d (extendPoint q y))*
          timeSpatial (gradientError d (extendPoint q y)) axis/y|≤E*c*y^(beta-2) := by
        rw [abs_div,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _),abs_of_pos hy]
        calc
          _≤(E*(c*y^(beta-1)))/y := div_le_div_of_nonneg_right
            (mul_le_mul he hgaxis (abs_nonneg _) hE.le) hy.le
          _=E*c*y^(beta-2) := by rw [mul_assoc,mul_div_assoc,mul_div_assoc,hp12]
      have hsecond : |(Real.exp (-scalarRemainder d (extendPoint q y))-1)*
          (if axis=3 then 1 else 0 : ℝ)/y^2|≤B*y^(beta-2) := by
        rw [abs_div,abs_mul,abs_of_pos (sq_pos_of_pos hy)]
        calc
          _≤(B*y^beta)/y^2 := div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_left hz (abs_nonneg _)).trans (by simpa using hexp)) (sq_nonneg _)
          _=B*y^(beta-2) := by rw [mul_div_assoc,hp2]
      exact (abs_sub_bound _ _).trans (by nlinarith [hfirst,hsecond])
    have hmix (k:Fin 3) :
        |(amp*phaseRate d (extendPoint q y) axis)*boundaryT1 d (boundaryPoint (extendPoint q y)) k|
          ≤B*P*y^(beta-2) ∧
        |(amp*phaseRate d (extendPoint q y) axis)*boundaryT2 d (boundaryPoint (extendPoint q y)) k|
          ≤B*P*y^(beta-2) := by
      have hprod (z:ℝ) (hz:|phaseRate d (extendPoint q y) axis*z|≤P) :
          |(amp*phaseRate d (extendPoint q y) axis)*z|≤B*P*y^(beta-2) := by
        rw [mul_assoc,abs_mul]
        calc _≤(B*y^(beta-1))*P := mul_le_mul hamp hz (abs_nonneg _) (mul_nonneg hB (Real.rpow_nonneg hy.le _))
             _≤B*P*y^(beta-2) := by nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hB hP)]
      exact ⟨hprod _ (hpp k).1,hprod _ (hpp k).2⟩
    apply field_norm_bound _ _ (mul_nonneg hC (Real.rpow_nonneg hy.le _))
    intro i k
    rw [coordDeriv_eq (higgs_remainder_jets d hs (extendPoint q y) hp ho axis i k)]
    have hdb1 : |db*boundaryT1 d (boundaryPoint (extendPoint q y)) k|≤(E*c+B)*y^(beta-2) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hphaseValues k).1 (abs_nonneg db)).trans (by simpa using hdb)
    have hdb2 : |db*boundaryT2 d (boundaryPoint (extendPoint q y)) k|≤(E*c+B)*y^(beta-2) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hphaseValues k).2 (abs_nonneg db)).trans (by simpa using hdb)
    fin_cases i
    · have ht := (mul_le_mul_of_nonneg_left (hunitT k)
        (abs_nonneg (timeSpatial (hessianError d (extendPoint q y) 2) axis))).trans (by simpa using hhaxis)
      apply le_trans ?_ (mul_le_mul_of_nonneg_right hcC (Real.rpow_nonneg hy.le _))
      simpa [higgsRemainderJet,Pi.smul_apply,abs_mul] using ht
    · change |db*boundaryT1 d (boundaryPoint (extendPoint q y)) k+
        (amp*phaseRate d (extendPoint q y) axis)*boundaryT2 d (boundaryPoint (extendPoint q y)) k|≤_
      have hmul := mul_le_mul_of_nonneg_right hjetC (Real.rpow_nonneg hy.le (beta-2))
      exact (abs_add_le _ _).trans (by nlinarith [hdb1,(hmix k).2,hmul])
    · change |db*boundaryT2 d (boundaryPoint (extendPoint q y)) k-
        (amp*phaseRate d (extendPoint q y) axis)*boundaryT1 d (boundaryPoint (extendPoint q y)) k|≤_
      have hmul := mul_le_mul_of_nonneg_right hjetC (Real.rpow_nonneg hy.le (beta-2))
      exact (abs_sub_bound _ _).trans (by nlinarith [hdb2,(hmix k).1,hmul])
    · simpa [higgsRemainderJet] using mul_nonneg hC (Real.rpow_nonneg hy.le (beta-2))

end KWActualHiggsRemainderBounds
