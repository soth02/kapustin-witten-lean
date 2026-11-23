import FermiProfileTangential
import FermiRegularizerBounds
import FermiRatioDerivativeBounds

/-! Ordinary thin-collar bounds for the actual fixed Fermi profile. Scalar
rates are supplied through the named finite scalar-jet interface. These
theorems neither construct that scalar input nor estimate transition regions. -/
noncomputable section
namespace KWTargetFermiThinCoreBounds
open KWTargetPerturbation (Point halfSpace)
open KWTargetApproximation KWTargetBoundary KWTargetOrdinaryBound
open KWTargetFermiResidualProfile KWTargetFermiProfileTangential
open KWTargetFermiRegularizerBounds KWTargetScalarResidualInput
open KWStaticKWDerivatives (coordDeriv)

private theorem exp_difference_bound (C x : ℝ) (hC : 0≤C) (hx : |x|≤C) :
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

/-- Quantitative control of the actual nonlinear exponential error from a
scalar value bound. The scalar remainder is used exactly as defined. -/
theorem exponential_error_bound (d : Data) (beta C : ℝ) (hb : 0<beta) (hC : 0≤C)
    (q : BoundaryPoint) (y : ℝ) (hy : 0<y) (hr : 0<rootDistance d q)
    (hthin : y≤rootDistance d q)
    (hv : |ordinaryRemainder d q y|≤C*(y/rootDistance d q)^beta) :
    |exponentialError d (extendPoint q y)|≤Real.exp C*C*(y/rootDistance d q)^beta := by
  have hratio : 0≤y/rootDistance d q := (div_pos hy hr).le
  have hrat1 : y/rootDistance d q≤1 := (div_le_one hr).mpr hthin
  have hpow : (y/rootDistance d q)^beta≤1 := Real.rpow_le_one hratio hrat1 hb.le
  have hsmall : |-(ordinaryRemainder d q y)|≤C := by
    rw [abs_neg]
    exact hv.trans (by nlinarith)
  have he := exp_difference_bound C (-ordinaryRemainder d q y) hC hsmall
  have hq : boundaryPoint (extendPoint q y)=q := by ext i; fin_cases i <;> rfl
  change |Real.exp (-ordinaryRemainder d (boundaryPoint (extendPoint q y)) y)-1|≤_
  rw [hq]
  calc
    |Real.exp (-ordinaryRemainder d q y)-1|≤Real.exp C*|ordinaryRemainder d q y| := by simpa using he
    _ ≤ Real.exp C*(C*(y/rootDistance d q)^beta) :=
      mul_le_mul_of_nonneg_left hv (Real.exp_pos C).le
    _ = _ := by ring

/-- Each actual normalized phase coefficient is bounded by one. -/
theorem phase_component_bounds (d : Data) (q : BoundaryPoint)
    (ho : q∈ordinaryBoundary d) (k : Fin 3) :
    |boundaryT1 d q k|≤1 ∧ |boundaryT2 d q k|≤1 := by
  have hB : 0<boundaryModulus d q := ho
  have hs : (boundaryModulus d q)^2=
      (Pr d (extendPoint q 0))^2+(Pi d (extendPoint q 0))^2 := Real.sq_sqrt (by positivity)
  have hr : |Pr d (extendPoint q 0)|≤boundaryModulus d q :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (Pi d (extendPoint q 0))],
      by nlinarith [sq_nonneg (Pi d (extendPoint q 0))]⟩
  have hi : |Pi d (extendPoint q 0)|≤boundaryModulus d q :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (Pr d (extendPoint q 0))],
      by nlinarith [sq_nonneg (Pr d (extendPoint q 0))]⟩
  have hri : |Pr d (extendPoint q 0)/boundaryModulus d q|≤1 := by
    rw [abs_div,abs_of_pos hB]; exact (div_le_one hB).mpr hr
  have hii : |Pi d (extendPoint q 0)/boundaryModulus d q|≤1 := by
    rw [abs_div,abs_of_pos hB]; exact (div_le_one hB).mpr hi
  fin_cases k <;> constructor <;>
    simp [boundaryT1,boundaryT2,M1,M2,Pi.smul_apply,div_eq_mul_inv,
      mul_comm,abs_mul,abs_neg] at * <;> assumption

private theorem abs_mul_unit (x u : ℝ) (hu : |u|≤1) : |x*u|≤|x| := by
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_left hu (abs_nonneg x)

private theorem abs_unit_mul (u x : ℝ) (hu : |u|≤1) : |u*x|≤|x| := by
  simpa [mul_comm] using abs_mul_unit x u hu

private theorem component_bound (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) (Y G E : ℝ)
    (hY : 0≤Y) (hG : 0≤G) (hE : 0≤E)
    (hder : ∀i : Fin 3, |coordDeriv (modulusRatio d) p i.succ|≤2*Y)
    (hg : ∀i : Fin 3, |gradientError d p i|≤G)
    (he : |exponentialError d p/(p 3)|≤E)
    (hh : |heightDiscrepancy d p|≤Y) (row : Fin 7) (k : Fin 3) :
    |profile d p row k|≤2*Y+G+E := by
  obtain ⟨ha0,ha1⟩ := modulus_ratio_bounds d p hp ho
  have ha : |modulusRatio d p|≤1 := by rwa [abs_of_pos ha0]
  obtain ⟨ht1,ht2⟩ := phase_component_bounds d (boundaryPoint p) ho k
  have ht : |KWTargetFermiResidual.T k|≤1 := by fin_cases k <;> norm_num [KWTargetFermiResidual.T]
  obtain ⟨h0,h1,h2⟩ := tangential_rows d p hp ho
  obtain ⟨h4,h6⟩ := ordinary_rows d p hp ho
  have hgm (i : Fin 3) :
      |(modulusRatio d p*gradientError d p i)*boundaryT2 d (boundaryPoint p) k|≤G :=
    (abs_mul_unit _ _ ht2).trans ((abs_unit_mul _ _ ha).trans (hg i))
  have hdm (i : Fin 3) :
      |coordDeriv (modulusRatio d) p i.succ*boundaryT1 d (boundaryPoint p) k|≤2*Y :=
    (abs_mul_unit _ _ ht1).trans (hder i)
  have hem : |modulusRatio d p*exponentialError d p/(p 3)|≤E := by
    rw [mul_div_assoc]
    exact (abs_unit_mul _ _ ha).trans he
  have hgy : |modulusRatio d p*gradientError d p 2|≤G :=
    (abs_unit_mul _ _ ha).trans (hg 2)
  fin_cases row
  · change |profile d p (0 : Fin 7) k|≤_
    rw [h0]
    change |coordDeriv (modulusRatio d) p 1*boundaryT1 d (boundaryPoint p) k+
      (modulusRatio d p*gradientError d p 1)*boundaryT2 d (boundaryPoint p) k|≤_
    exact (abs_add _ _).trans ((add_le_add (hdm 0) (hgm 1)).trans (by linarith))
  · change |profile d p (1 : Fin 7) k|≤_
    rw [h1]
    change |coordDeriv (modulusRatio d) p 2*boundaryT1 d (boundaryPoint p) k-
      (modulusRatio d p*gradientError d p 0)*boundaryT2 d (boundaryPoint p) k|≤_
    exact (abs_sub _ _).trans ((add_le_add (hdm 1) (hgm 0)).trans (by linarith))
  · change |profile d p (2 : Fin 7) k|≤_
    rw [h2]
    exact (hdm 2).trans (by linarith)
  · change |(0 : ℝ)|≤_
    rw [abs_zero]
    positivity
  · change |profile d p (4 : Fin 7) k|≤_
    rw [h4]
    change |(modulusRatio d p*exponentialError d p/(p 3)-heightDiscrepancy d p-
      gradientError d p 2)*KWTargetFermiResidual.T k|≤_
    apply (abs_mul_unit _ _ ht).trans
    have htri := abs_sub (modulusRatio d p*exponentialError d p/(p 3)-heightDiscrepancy d p)
      (gradientError d p 2)
    have htri' := abs_sub (modulusRatio d p*exponentialError d p/(p 3)) (heightDiscrepancy d p)
    nlinarith [hg 2]
  · change |(0 : ℝ)|≤_
    rw [abs_zero]
    positivity
  · change |profile d p (6 : Fin 7) k|≤_
    rw [h6]
    change |(exponentialError d p/(p 3)+heightDiscrepancy d p-
      modulusRatio d p*gradientError d p 2)*boundaryT2 d (boundaryPoint p) k|≤_
    apply (abs_mul_unit _ _ ht2).trans
    have htri := abs_sub (exponentialError d p/(p 3)+heightDiscrepancy d p)
      (modulusRatio d p*gradientError d p 2)
    have htri' := abs_add (exponentialError d p/(p 3)) (heightDiscrepancy d p)
    nlinarith

private theorem power_quotient (y r beta : ℝ) (hy : 0<y) (hr : 0<r) :
    (y/r)^beta/y=y^(beta-1)/r^beta := by
  rw [Real.div_rpow hy.le hr.le,Real.rpow_sub hy,Real.rpow_one]
  ring

/-- Uniform component bound derived from the named scalar jet input and
the actual cancellations. The collar width and bound constant precede all
boundary points, heights, rows and Lie-algebra components. No profile/source
estimate is a hypothesis. This is an ordinary thin-collar pointwise bound. -/
theorem thin_profile_bound (d : Data) (beta : ℝ) (hb : 0<beta)
    (hThin : ThinScalarJets d beta) :
    ∃ c : ℝ, 0<c ∧ c≤1/4 ∧ ∃ K : ℝ, 0≤K ∧
      ∀ q : BoundaryPoint, ∀ y : ℝ, 0<y → y<c*rootDistance d q →
        ∀ row : Fin 7, ∀ k : Fin 3,
          |profile d (extendPoint q y) row k|≤
            K*(y/(rootDistance d q)^2+y^(beta-1)/(rootDistance d q)^beta) := by
  obtain ⟨c,hc,hc1,C,hC,hjets⟩ := hThin
  have hEC : 0≤Real.exp C*C := mul_nonneg (Real.exp_pos C).le hC
  refine ⟨c,hc,hc1,2+C+Real.exp C*C,by positivity,?_⟩
  intro q y hy hthin row k
  have hr : 0<rootDistance d q := by nlinarith
  have hyr : y≤rootDistance d q := by nlinarith
  have hordinary : q∈ordinaryBoundary d := by
    change 0<boundaryModulus d q
    rw [modulus_product]
    exact mul_pos (hr.trans_le (min_le_left _ _)) (hr.trans_le (min_le_right _ _))
  have hq : boundaryPoint (extendPoint q y)=q := by ext i; fin_cases i <;> rfl
  have hp : extendPoint q y∈halfSpace := hy
  have ho : boundaryPoint (extendPoint q y)∈ordinaryBoundary d := by rwa [hq]
  obtain ⟨hv,hg,_hessian⟩ := hjets q y hy hthin
  let Y := y/(rootDistance d q)^2
  let B := y^(beta-1)/(rootDistance d q)^beta
  have hY : 0≤Y := by dsimp [Y]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hder (i : Fin 3) : |coordDeriv (modulusRatio d) (extendPoint q y) i.succ|≤2*Y := by
    have hh := KWTargetFermiRatioDerivativeBounds.ratio_spatial_bounds d (extendPoint q y) hp ho
      (by simpa [hq] using hyr) i
    simpa [Y,hq,mul_div_assoc] using hh
  have hgrad (i : Fin 3) : |gradientError d (extendPoint q y) i|≤C*B := by
    calc
      |gradientError d (extendPoint q y) i|≤(C*(y/rootDistance d q)^beta)/y :=
        (le_div_iff₀ hy).mpr (by simpa [mul_comm] using hg i)
      _ = C*B := by rw [mul_div_assoc,power_quotient y (rootDistance d q) beta hy hr]
  have hexp : |exponentialError d (extendPoint q y)/y|≤(Real.exp C*C)*B := by
    rw [abs_div,abs_of_pos hy]
    calc
      |exponentialError d (extendPoint q y)|/y≤(Real.exp C*C*(y/rootDistance d q)^beta)/y :=
        div_le_div_of_nonneg_right (exponential_error_bound d beta C hb hC q y hy hr hyr hv) hy.le
      _ = (Real.exp C*C)*B := by rw [mul_div_assoc,power_quotient y (rootDistance d q) beta hy hr]
  have hheight : |heightDiscrepancy d (extendPoint q y)|≤Y := by
    obtain ⟨h0,h1⟩ := height_discrepancy_bounds d (extendPoint q y) hp ho
    rw [abs_of_nonneg h0]
    simpa [Y,hq] using h1
  have hbound := component_bound d (extendPoint q y) hp ho Y (C*B) ((Real.exp C*C)*B)
    hY (mul_nonneg hC hB) (mul_nonneg hEC hB) hder hgrad hexp hheight row k
  calc
    |profile d (extendPoint q y) row k|≤2*Y+C*B+(Real.exp C*C)*B := hbound
    _ ≤ (2+C+Real.exp C*C)*(Y+B) := by
      nlinarith [mul_nonneg hC hY,mul_nonneg hEC hY]

end KWTargetFermiThinCoreBounds
