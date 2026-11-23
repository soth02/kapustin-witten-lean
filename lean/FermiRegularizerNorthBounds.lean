import FermiRegularizerBounds
import FermiConnectionJets

/-! Global positive-height regularizer bounds, including above polynomial
zeros. All derivative estimates come from the actual polynomial and radius
derivatives. No scalar equation, scalar estimate, or assigned jet is used. -/
noncomputable section
namespace KWTargetFermiRegularizerNorthBounds
open KWTargetPerturbation (Point halfSpace)
open KWTargetApproximation KWTargetOrdinaryBound
open KWTargetFermiConnectionJets
open KWStaticKWDerivatives (HasCoordDeriv coordDeriv coordDeriv_eq hasCoordDeriv_mul slice)

private def offset (d : Data) (j : Fin 2) (p : Point) (i : Fin 3) : ℝ :=
  ![p 1-center d j,p 2,p 3] i

private def numeratorRate (p : Point) (i : Fin 3) : Fin 3 → ℝ :=
  (![![0,2*p 1,2*p 2],![0,-2*p 2,2*p 1],0] : Fin 3 → Fin 3 → ℝ) i

private theorem radius_square (d : Data) (j : Fin 2) (p : Point) :
    (distance d j p)^2=(p 1-center d j)^2+(p 2)^2+(p 3)^2 :=
  Real.sq_sqrt (by positivity)

private theorem geometry (d : Data) (p : Point) (hp : p∈halfSpace) (j : Fin 2) :
    0<distance d j p ∧ p 3≤distance d j p ∧
      ∀i : Fin 3, |offset d j p i|≤distance d j p := by
  have hy : 0<p 3 := hp
  have hR : 0<distance d j p := by unfold distance; positivity
  have hs := radius_square d j p
  refine ⟨hR,by nlinarith [sq_nonneg (p 1-center d j),sq_nonneg (p 2)],?_⟩
  intro i
  fin_cases i <;> simp [offset]
  all_goals apply abs_le.mpr; constructor <;>
    nlinarith [sq_nonneg (p 1-center d j),sq_nonneg (p 2),sq_nonneg (p 3)]

private theorem modulus_le_product (d : Data) (p : Point) :
    boundaryModulus d (boundaryPoint p)≤distanceProduct d p := by
  have hR (j : Fin 2) : planarDistance d j (boundaryPoint p)≤distance d j p := by
    have ha : (planarDistance d j (boundaryPoint p))^2=(p 1-center d j)^2+(p 2)^2 :=
      Real.sq_sqrt (by positivity)
    have hfull := radius_square d j p
    have h0 : 0≤planarDistance d j (boundaryPoint p) := Real.sqrt_nonneg _
    have h1 : 0≤distance d j p := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (p 3)]
  rw [modulus_product]
  exact mul_le_mul (hR 0) (hR 1) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private theorem numerator_bound (d : Data) (p : Point) (k : Fin 3) :
    |M1 d p k|≤distanceProduct d p := by
  have hB : 0≤boundaryModulus d (boundaryPoint p) := Real.sqrt_nonneg _
  have hs : (boundaryModulus d (boundaryPoint p))^2=(Pr d p)^2+(Pi d p)^2 :=
    Real.sq_sqrt (by positivity)
  have hPr : |Pr d p|≤boundaryModulus d (boundaryPoint p) :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (Pi d p)],by nlinarith [sq_nonneg (Pi d p)]⟩
  have hPi : |Pi d p|≤boundaryModulus d (boundaryPoint p) :=
    abs_le.mpr ⟨by nlinarith [sq_nonneg (Pr d p)],by nlinarith [sq_nonneg (Pr d p)]⟩
  apply le_trans _ (modulus_le_product d p)
  fin_cases k
  · simpa [M1] using hB
  · exact hPr
  · exact hPi

/-- Every actual J component is bounded by one, globally at positive height.
This includes the north axes where the boundary polynomial vanishes. -/
theorem regularizer_component_bound (d : Data) (p : Point) (hp : p∈halfSpace)
    (k : Fin 3) : |regularizer d p k|≤1 := by
  have hD : 0<distanceProduct d p := mul_pos (geometry d p hp 0).1 (geometry d p hp 1).1
  change |(distanceProduct d p)⁻¹*M1 d p k|≤1
  rw [mul_comm,←div_eq_mul_inv,abs_div,abs_of_pos hD]
  exact (div_le_one hD).mpr (numerator_bound d p k)

private theorem radius_jets (d : Data) (p : Point) (hp : p∈halfSpace)
    (j : Fin 2) (i : Fin 3) :
    HasCoordDeriv (distance d j) p i.succ (offset d j p i/distance d j p) := by
  have hy : 0<p 3 := hp
  have hn : (p 1-center d j)^2+(p 2)^2+(p 3)^2≠0 := by positivity
  fin_cases i
  · have hh := (((((hasDerivAt_id (p 1)).sub_const (center d j)).pow 2).add_const
      ((p 2)^2)).add_const ((p 3)^2)).sqrt hn
    change HasDerivAt (fun x : ℝ => Real.sqrt ((x-center d j)^2+(p 2)^2+(p 3)^2)) _ (p 1)
    convert hh using 1
    simp [offset,distance]
    ring
  · have hh := ((((hasDerivAt_id (p 2)).pow 2).const_add
      ((p 1-center d j)^2)).add_const ((p 3)^2)).sqrt hn
    change HasDerivAt (fun w : ℝ => Real.sqrt ((p 1-center d j)^2+w^2+(p 3)^2)) _ (p 2)
    convert hh using 1
    simp [offset,distance]
    ring
  · have hh := (((hasDerivAt_id (p 3)).pow 2).const_add
      ((p 1-center d j)^2+(p 2)^2)).sqrt hn
    change HasDerivAt (fun y : ℝ => Real.sqrt ((p 1-center d j)^2+(p 2)^2+y^2)) _ (p 3)
    convert hh using 1
    simp [offset,distance]
    ring

private theorem numerator_jets (d : Data) (p : Point) (i k : Fin 3) :
    HasCoordDeriv (fun q => M1 d q k) p i.succ (numeratorRate p i k) := by
  have hr := KWScalarCoordinateBridge.hasCoordDeriv_polyRe (roots d) p i.succ
  have hi := KWScalarCoordinateBridge.hasCoordDeriv_polyIm (roots d) p i.succ
  fin_cases k
  · fin_cases i <;> exact KWStaticKWDerivatives.hasCoordDeriv_const 0 p _
  · fin_cases i <;> simpa [M1,Pr,numeratorRate,roots,KWComplexRootPotential.slope,
      KWComplexRootPotential.polynomial,KWComplexRootPotential.factor,two_mul] using hr
  · fin_cases i <;> simpa [M1,Pi,numeratorRate,roots,KWComplexRootPotential.slope,
      KWComplexRootPotential.polynomial,KWComplexRootPotential.factor,two_mul] using hi

private theorem numerator_rate_bound (d : Data) (p : Point) (hp : p∈halfSpace)
    (i k : Fin 3) : |numeratorRate p i k|≤distance d 0 p+distance d 1 p := by
  have h0 := (geometry d p hp 0).1
  have h1 := (geometry d p hp 1).1
  have hx0 := (geometry d p hp 0).2.2 0
  have hx1 := (geometry d p hp 1).2.2 0
  have hw0 := (geometry d p hp 0).2.2 1
  have hw1 := (geometry d p hp 1).2.2 1
  simp only [offset,Matrix.cons_val_zero,Matrix.cons_val_one,center,ite_true,
    show (1 : Fin 2)≠0 by decide,ite_false,sub_neg_eq_add] at hx0 hx1 hw0 hw1
  have hx : |2*p 1|≤distance d 0 p+distance d 1 p := by
    obtain ⟨hx0a,hx0b⟩ := abs_le.mp hx0
    obtain ⟨hx1a,hx1b⟩ := abs_le.mp hx1
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hw : |2*p 2|≤distance d 0 p+distance d 1 p := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith
  fin_cases i <;> fin_cases k <;> simp [numeratorRate,abs_mul,abs_neg] at * <;> first | assumption | positivity

private def productRate (d : Data) (p : Point) (i : Fin 3) : ℝ :=
  offset d 0 p i/distance d 0 p*distance d 1 p+
    distance d 0 p*(offset d 1 p i/distance d 1 p)

private theorem product_rate_bound (d : Data) (p : Point) (hp : p∈halfSpace)
    (i : Fin 3) : |productRate d p i|≤distance d 0 p+distance d 1 p := by
  have h0 := (geometry d p hp 0).1
  have h1 := (geometry d p hp 1).1
  have hu (j : Fin 2) : |offset d j p i/distance d j p|≤1 := by
    rw [abs_div,abs_of_pos (geometry d p hp j).1]
    exact (div_le_one (geometry d p hp j).1).mpr ((geometry d p hp j).2.2 i)
  unfold productRate
  calc
    _ ≤ |offset d 0 p i/distance d 0 p*distance d 1 p|+
        |distance d 0 p*(offset d 1 p i/distance d 1 p)| := abs_add _ _
    _ ≤ distance d 1 p+distance d 0 p := by
      rw [abs_mul,abs_mul,abs_of_pos h0,abs_of_pos h1]
      exact add_le_add (by nlinarith [mul_le_mul_of_nonneg_right (hu 0) h1.le])
        (by nlinarith [mul_le_mul_of_nonneg_left (hu 1) h0.le])
    _ = _ := add_comm _ _

private theorem regularizer_jet (d : Data) (p : Point) (hp : p∈halfSpace) (i k : Fin 3) :
    regularizerDerivative d p i k=numeratorRate p i k/distanceProduct d p-
      regularizer d p k*(productRate d p i/distanceProduct d p) := by
  have hM := numerator_jets d p i k
  have hD := hasCoordDeriv_mul (radius_jets d p hp 0 i) (radius_jets d p hp 1 i)
  have hn : distanceProduct d p≠0 := ne_of_gt (mul_pos (geometry d p hp 0).1 (geometry d p hp 1).1)
  have hDn : slice (fun q => distance d 0 q*distance d 1 q) p i.succ (p i.succ)≠0 := by
    simpa [distanceProduct] using hn
  have hh := hM.div hD hDn
  have hh' : HasCoordDeriv (fun q => regularizer d q k) p i.succ
      (numeratorRate p i k/distanceProduct d p-
        regularizer d p k*(productRate d p i/distanceProduct d p)) := by
    unfold HasCoordDeriv
    convert hh using 1
    · ext t
      simp [slice,regularizer,distanceProduct,Pi.smul_apply,div_eq_mul_inv,mul_comm]
    · simp only [KWStaticKWDerivatives.slice_center]
      dsimp [regularizer,productRate,Pi.smul_apply]
      change _=(numeratorRate p i k*distanceProduct d p-M1 d p k*productRate d p i)/(distanceProduct d p)^2
      dsimp [productRate]
      field_simp [hn]
      ring
  exact coordDeriv_eq hh'

/-- Actual first derivatives of J satisfy a global two-radius bound, with
no ordinary-boundary restriction and no supplied derivative hypotheses. -/
theorem regularizer_derivative_bound (d : Data) (p : Point) (hp : p∈halfSpace)
    (i k : Fin 3) :
    |regularizerDerivative d p i k|≤2*((distance d 0 p)⁻¹+(distance d 1 p)⁻¹) := by
  have h0 := (geometry d p hp 0).1
  have h1 := (geometry d p hp 1).1
  have hD : 0<distanceProduct d p := mul_pos h0 h1
  have hM : |numeratorRate p i k/distanceProduct d p|≤
      (distance d 0 p+distance d 1 p)/distanceProduct d p := by
    rw [abs_div,abs_of_pos hD]
    exact div_le_div_of_nonneg_right (numerator_rate_bound d p hp i k) hD.le
  have hQ : |productRate d p i/distanceProduct d p|≤
      (distance d 0 p+distance d 1 p)/distanceProduct d p := by
    rw [abs_div,abs_of_pos hD]
    exact div_le_div_of_nonneg_right (product_rate_bound d p hp i) hD.le
  have hJ := regularizer_component_bound d p hp k
  have hJQ : |regularizer d p k*(productRate d p i/distanceProduct d p)|≤
      (distance d 0 p+distance d 1 p)/distanceProduct d p := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hJ (abs_nonneg _)).trans (by simpa using hQ)
  rw [regularizer_jet d p hp i k]
  calc
    _ ≤ |numeratorRate p i k/distanceProduct d p|+
        |regularizer d p k*(productRate d p i/distanceProduct d p)| := abs_sub _ _
    _ ≤ 2*((distance d 0 p+distance d 1 p)/distanceProduct d p) := by linarith
    _ = _ := by unfold distanceProduct; field_simp; ring

/-- A simpler global bound for north-region consumers. Together with an
actual north condition R_j≤A*y, this gives 4*A/R_j. -/
theorem regularizer_derivative_height_bound (d : Data) (p : Point) (hp : p∈halfSpace)
    (i k : Fin 3) : |regularizerDerivative d p i k|≤4/(p 3) := by
  have hy : 0<p 3 := hp
  have hR (j : Fin 2) : (distance d j p)⁻¹≤(p 3)⁻¹ :=
    inv_anti₀ hy ((geometry d p hp j).2.1)
  exact (regularizer_derivative_bound d p hp i k).trans (by
    rw [div_eq_mul_inv]
    linarith [hR 0,hR 1])

end KWTargetFermiRegularizerNorthBounds
