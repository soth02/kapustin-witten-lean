import FermiProfileTangential
import FermiRegularizerBounds

/-! Actual ratio derivatives and geometric bounds. No scalar equation or
assigned derivative is a premise. All radii are the literal Euclidean radii. -/
noncomputable section
namespace KWTargetFermiRatioDerivativeBounds
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary
open KWTargetOrdinaryBound KWTargetFermiResidualProfile
open KWTargetFermiProfileTangential KWTargetFermiRegularizerBounds
open KWStaticKWDerivatives (HasCoordDeriv coordDeriv coordDeriv_eq hasCoordDeriv_mul)

private def offset (d : Data) (j : Fin 2) (p : Point) (i : Fin 2) : ℝ :=
  if i=0 then p 1-center d j else p 2
private def singleRatio (d : Data) (j : Fin 2) (p : Point) : ℝ :=
  planarDistance d j (boundaryPoint p)/distance d j p

private theorem square_identity (d : Data) (j : Fin 2) (p : Point) :
    (distance d j p)^2=(planarDistance d j (boundaryPoint p))^2+(p 3)^2 := by
  unfold distance planarDistance boundaryPoint
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  rfl

private theorem geometry (d : Data) (p : Point) (_hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    0<rootDistance d (boundaryPoint p) ∧ ∀j:Fin 2,
      0<planarDistance d j (boundaryPoint p) ∧
      planarDistance d j (boundaryPoint p)≤distance d j p ∧
      rootDistance d (boundaryPoint p)≤planarDistance d j (boundaryPoint p) ∧
      ∀i:Fin 2, |offset d j p i|≤planarDistance d j (boundaryPoint p) := by
  have hB : 0<boundaryModulus d (boundaryPoint p) := ho
  rw [modulus_product] at hB
  have hn (j:Fin 2) : 0≤planarDistance d j (boundaryPoint p) := Real.sqrt_nonneg _
  have hpos (j:Fin 2) : 0<planarDistance d j (boundaryPoint p) := by
    fin_cases j
    · exact pos_of_mul_pos_left hB (hn 1)
    · exact pos_of_mul_pos_right hB (hn 0)
  refine ⟨lt_min (hpos 0) (hpos 1),?_⟩
  intro j
  refine ⟨hpos j,?_,?_,?_⟩
  · have hs := square_identity d j p
    have hR : 0≤distance d j p := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (p 3),hn j]
  · fin_cases j
    · exact min_le_left _ _
    · exact min_le_right _ _
  · intro i
    have ha : (planarDistance d j (boundaryPoint p))^2=(p 1-center d j)^2+(p 2)^2 :=
      Real.sq_sqrt (by positivity)
    fin_cases i <;> simp [offset]
    all_goals rw [abs_le]; constructor <;> nlinarith [hn j,sq_nonneg (p 1-center d j),sq_nonneg (p 2)]

private theorem radius_jets (d : Data) (j : Fin 2) (p : Point) (hp : p∈halfSpace)
    (ha : 0<planarDistance d j (boundaryPoint p)) (i : Fin 2) :
    HasCoordDeriv (fun q => planarDistance d j (boundaryPoint q)) p i.castSucc.succ
      (offset d j p i/planarDistance d j (boundaryPoint p)) ∧
    HasCoordDeriv (distance d j) p i.castSucc.succ (offset d j p i/distance d j p) := by
  have hy : 0<p 3 := hp
  have hasq : 0<(p 1-center d j)^2+(p 2)^2 := by
    exact Real.sqrt_pos.mp ha
  fin_cases i
  · have ha' := ((((hasDerivAt_id (p 1)).sub_const (center d j)).pow 2).add_const ((p 2)^2)).sqrt (ne_of_gt hasq)
    have hR' := (((((hasDerivAt_id (p 1)).sub_const (center d j)).pow 2).add_const ((p 2)^2)).add_const ((p 3)^2)).sqrt
      (by positivity : (p 1-center d j)^2+(p 2)^2+(p 3)^2≠0)
    constructor
    · change HasDerivAt (fun x : ℝ => Real.sqrt ((x-center d j)^2+(p 2)^2)) _ (p 1)
      convert ha' using 1
      simp [offset,planarDistance,boundaryPoint]
      ring
    · change HasDerivAt (fun x : ℝ => Real.sqrt ((x-center d j)^2+(p 2)^2+(p 3)^2)) _ (p 1)
      convert hR' using 1
      simp [offset,distance]
      ring
  · have ha' := (((hasDerivAt_id (p 2)).pow 2).const_add ((p 1-center d j)^2)).sqrt (ne_of_gt hasq)
    have hR' := ((((hasDerivAt_id (p 2)).pow 2).const_add ((p 1-center d j)^2)).add_const ((p 3)^2)).sqrt
      (by positivity : (p 1-center d j)^2+(p 2)^2+(p 3)^2≠0)
    constructor
    · change HasDerivAt (fun w : ℝ => Real.sqrt ((p 1-center d j)^2+w^2)) _ (p 2)
      convert ha' using 1
      simp [offset,planarDistance,boundaryPoint]
      ring
    · change HasDerivAt (fun w : ℝ => Real.sqrt ((p 1-center d j)^2+w^2+(p 3)^2)) _ (p 2)
      convert hR' using 1
      simp [offset,distance]
      ring

private theorem single_jet (d : Data) (j : Fin 2) (p : Point) (hp : p∈halfSpace)
    (ha : 0<planarDistance d j (boundaryPoint p)) (i : Fin 2) :
    HasCoordDeriv (singleRatio d j) p i.castSucc.succ
      (offset d j p i*(p 3)^2/(planarDistance d j (boundaryPoint p)*(distance d j p)^3)) := by
  obtain ⟨hA,hR⟩ := radius_jets d j p hp ha i
  have hy : 0<p 3 := hp
  have hn : distance d j p≠0 := by unfold distance; positivity
  have hns : KWStaticKWDerivatives.slice (distance d j) p i.castSucc.succ (p i.castSucc.succ)≠0 := by simpa using hn
  have hh := hA.div hR hns
  unfold HasCoordDeriv
  convert hh using 1
  simp only [KWStaticKWDerivatives.slice_center]
  have hs := square_identity d j p
  field_simp [hn,ne_of_gt ha]
  linear_combination -(offset d j p i)*(planarDistance d j (boundaryPoint p))*(distance d j p)^3*hs

private theorem ratio_product (d : Data) :
    modulusRatio d=(fun p => singleRatio d 0 p*singleRatio d 1 p) := by
  funext p
  simp [modulusRatio,singleRatio,modulus_product,distanceProduct,div_mul_div_comm]

private theorem single_bounds (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) (j : Fin 2) :
    0≤singleRatio d j p ∧ singleRatio d j p≤1 := by
  have h := (geometry d p hp ho).2 j
  exact ⟨div_nonneg h.1.le (h.1.trans_le h.2.1).le,
    (div_le_one (h.1.trans_le h.2.1)).mpr h.2.1⟩

private theorem term_bound (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) (j i : Fin 2) :
    |offset d j p i*(p 3)^2/(planarDistance d j (boundaryPoint p)*(distance d j p)^3)| ≤
      (p 3)^2/(rootDistance d (boundaryPoint p))^3 := by
  obtain ⟨hm,hgeom⟩ := geometry d p hp ho
  obtain ⟨ha,haR,hma,hv⟩ := hgeom j
  have hR := ha.trans_le haR
  have hmR := hma.trans haR
  have hratio : |offset d j p i|/planarDistance d j (boundaryPoint p)≤1 :=
    (div_le_one ha).mpr (hv i)
  have hid : |offset d j p i*(p 3)^2/(planarDistance d j (boundaryPoint p)*(distance d j p)^3)|=
      (p 3)^2*(|offset d j p i|/planarDistance d j (boundaryPoint p))/(distance d j p)^3 := by
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (p 3)),abs_of_pos (mul_pos ha (pow_pos hR _))]
    ring
  rw [hid]
  calc
    _ ≤ (p 3)^2/(distance d j p)^3 := by
      apply div_le_div_of_nonneg_right _ (pow_pos hR _).le
      nlinarith [sq_nonneg (p 3)]
    _ ≤ (p 3)^2/(rootDistance d (boundaryPoint p))^3 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hm _) (pow_le_pow_left₀ hm.le hmR 3)

theorem ratio_tangential_bound (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) (i : Fin 2) :
    |coordDeriv (modulusRatio d) p i.castSucc.succ| ≤
      2*(p 3)^2/(rootDistance d (boundaryPoint p))^3 := by
  have hgeom := (geometry d p hp ho).2
  have hm := (geometry d p hp ho).1
  have hh := hasCoordDeriv_mul (single_jet d 0 p hp (hgeom 0).1 i)
    (single_jet d 1 p hp (hgeom 1).1 i)
  rw [ratio_product,coordDeriv_eq hh]
  have h0 := term_bound d p hp ho 0 i
  have h1 := term_bound d p hp ho 1 i
  obtain ⟨h0n,h0u⟩ := single_bounds d p hp ho 0
  obtain ⟨h1n,h1u⟩ := single_bounds d p hp ho 1
  calc
    _ ≤ |offset d 0 p i*(p 3)^2/(planarDistance d 0 (boundaryPoint p)*(distance d 0 p)^3)| * singleRatio d 1 p+
      singleRatio d 0 p * |offset d 1 p i*(p 3)^2/(planarDistance d 1 (boundaryPoint p)*(distance d 1 p)^3)| := by
        have ht := abs_add
          (offset d 0 p i*(p 3)^2/(planarDistance d 0 (boundaryPoint p)*(distance d 0 p)^3)*singleRatio d 1 p)
          (singleRatio d 0 p*(offset d 1 p i*(p 3)^2/(planarDistance d 1 (boundaryPoint p)*(distance d 1 p)^3)))
        simpa [abs_mul,abs_of_nonneg h0n,abs_of_nonneg h1n] using ht
    _ ≤ 2*(p 3)^2/(rootDistance d (boundaryPoint p))^3 := by
      have hA := mul_le_mul h0 h1u h1n (by positivity : 0≤(p 3)^2/(rootDistance d (boundaryPoint p))^3)
      have hB := mul_le_mul h0u h1 (abs_nonneg _) (by norm_num : (0:ℝ)≤1)
      convert add_le_add hA hB using 1
      ring

theorem ratio_normal_bound (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d) :
    |coordDeriv (modulusRatio d) p 3|≤2*p 3/(rootDistance d (boundaryPoint p))^2 := by
  have hy : 0<p 3 := hp
  obtain ⟨hm,hgeom⟩ := geometry d p hp ho
  obtain ⟨hr,hr1⟩ := modulus_ratio_bounds d p hp ho
  have hR (j:Fin 2) : 0<distance d j p := (hgeom j).1.trans_le (hgeom j).2.1
  have hpow (j:Fin 2) : (distance d j p)^(-2:ℤ)≤1/(rootDistance d (boundaryPoint p))^2 := by
    simp only [zpow_neg,zpow_ofNat,one_div]
    exact inv_anti₀ (sq_pos_of_pos hm)
      ((sq_le_sq₀ hm.le (hR j).le).mpr ((hgeom j).2.2.1.trans (hgeom j).2.1))
  rw [coordDeriv_eq (ratio_has_y_derivative d p hp)]
  have hn (j:Fin 2) : 0≤(distance d j p)^(-2:ℤ) := by positivity
  rw [abs_mul,abs_mul,abs_neg,abs_of_pos hr,abs_of_pos hy,abs_of_nonneg (add_nonneg (hn 0) (hn 1))]
  have hsum := add_le_add (hpow 0) (hpow 1)
  have ha := mul_le_mul_of_nonneg_left hsum (mul_pos hr hy).le
  have hb := mul_le_mul_of_nonneg_right hr1 (by positivity : 0≤2*p 3/(rootDistance d (boundaryPoint p))^2)
  calc
    _ ≤ modulusRatio d p*(2*p 3/(rootDistance d (boundaryPoint p))^2) := by
      convert ha using 1
      ring
    _ ≤ _ := by simpa using hb

theorem ratio_spatial_bounds (d : Data) (p : Point) (hp : p∈halfSpace)
    (ho : boundaryPoint p∈ordinaryBoundary d)
    (hthin : p 3≤rootDistance d (boundaryPoint p)) :
    ∀i:Fin 3, |coordDeriv (modulusRatio d) p i.succ|≤2*p 3/(rootDistance d (boundaryPoint p))^2 := by
  have hy : 0<p 3 := hp
  have hm := (geometry d p hp ho).1
  have he : 2*(p 3)^2/(rootDistance d (boundaryPoint p))^3≤
      2*p 3/(rootDistance d (boundaryPoint p))^2 := by
    apply (div_le_div_iff₀ (pow_pos hm _) (sq_pos_of_pos hm)).mpr
    nlinarith [mul_nonneg (sq_nonneg (rootDistance d (boundaryPoint p))) (mul_nonneg hy.le (sub_nonneg.mpr hthin))]
  intro i
  fin_cases i
  · exact (ratio_tangential_bound d p hp ho 0).trans he
  · exact (ratio_tangential_bound d p hp ho 1).trans he
  · exact ratio_normal_bound d p hp ho

end KWTargetFermiRatioDerivativeBounds
