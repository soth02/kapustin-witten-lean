import FermiRegularizerNorthBounds
import ScalarBackgroundImport
import FermiResidualProfile
noncomputable section
namespace KWTargetFermiNorthCoreBounds
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget KWTargetScalarImport
open KWStaticKWReconstruction (gradient)
open Set

def direction (d : Data) (j : Fin 2) (p : Point) : Fin 3→ℝ :=
  ![(p 1-center d j)/distance d j p,p 2/distance d j p,p 3/distance d j p]

private theorem radius_pos (d : Data) (j : Fin 2) (p : Point) (hp : p∈halfSpace) : 0<distance d j p := by
  have hy : 0<p 3 := hp
  unfold distance
  positivity

theorem knot_coordinates (d : Data) (j : Fin 2) (p : Point) (hp : p∈halfSpace) :
    direction d j p∈hemisphere ∧ knotPoint d j (distance d j p) (p 0,direction d j p)=p := by
  have hr := radius_pos d j p hp
  have hn := ne_of_gt hr
  have hs : (distance d j p)^2=(p 1-center d j)^2+(p 2)^2+(p 3)^2 := Real.sq_sqrt (by positivity)
  constructor
  · constructor
    · dsimp [direction]
      field_simp [hn]
      exact hs.symm
    · exact div_pos hp hr
  · ext i; fin_cases i <;> simp [knotPoint,direction]
    all_goals field_simp [hn]

/-- The actual arbitrary-point form of the imported full-hemisphere estimate.
No angular lower bound or new gradient estimate is supplied. -/
theorem knot_estimate_at (d : Data) (hI0 : I0 d) (j : Fin 2) (l u : ℝ) (hlu : l≤u) :
    ∃ C:ℝ, 0≤C ∧ ∃eta:ℝ, 0<eta ∧ ∀p:Point, p∈halfSpace →
      p 0∈Icc l u → distance d j p<eta →
      |U d p-knotScalar d j p|≤C*distance d j p ∧
      ∀k:Fin 3, |p 3*(gradient (U d) k p-gradient (knotScalar d j) k p)|≤C*distance d j p := by
  obtain ⟨C,hC,eta,heta,h⟩ := hI0.knots j l u hlu
  refine ⟨C,hC,eta,heta,?_⟩
  intro p hp ht hr
  obtain ⟨hdir,he⟩ := knot_coordinates d j p hp
  have hh := h (distance d j p) (radius_pos d j p hp) hr (p 0,direction d j p) ⟨ht,hdir⟩
  rw [he] at hh
  have hy : distance d j p*direction d j p 2=p 3 := by
    simp [direction]; field_simp [ne_of_gt (radius_pos d j p hp)]
  simpa only [hy] using hh


private theorem model_gradient (d : Data) (ha : 0<d.a) (j : Fin 2) (p : Point)
    (hp : p∈halfSpace) (k : Fin 3) :
    gradient (knotScalar d j) k p =
      (![ (p 1-center d j)/(distance d j p)^2,
        p 2/(distance d j p)^2,1/p 3+p 3/(distance d j p)^2] : Fin 3→ℝ) k := by
  have hr := radius_pos d j p hp
  have hn := ne_of_gt hr
  have hy : p 3≠0 := ne_of_gt hp
  have hc : |2*center d j|≠0 := by
    fin_cases j <;> simp [KWTargetApproximation.center,abs_ne_zero] <;> positivity
  have hs : (distance d j p)^2=(p 1-center d j)^2+(p 2)^2+(p 3)^2 := Real.sq_sqrt (by positivity)
  have hcoord (axis : Fin 4) : HasDerivAt (fun t:ℝ=>Function.update p k.succ t axis)
      (if axis=k.succ then 1 else 0) (p k.succ) := by
    by_cases hh : axis=k.succ
    · subst axis; simpa using hasDerivAt_id (p k.succ)
    · simpa [Function.update_of_ne hh,hh] using hasDerivAt_const (p k.succ) (p axis)
  have hrad := ((((hcoord 1).sub_const (center d j)).pow 2).add
    ((hcoord 2).pow 2)).add ((hcoord 3).pow 2)
  have hrad' := hrad.sqrt (by
    have he : Function.update p k.succ (p k.succ)=p := Function.update_eq_self _ _
    rw [he]
    nlinarith [sq_nonneg (p 1-center d j),sq_nonneg (p 2)] :
    (Function.update p k.succ (p k.succ) 1-center d j)^2+
      (Function.update p k.succ (p k.succ) 2)^2+(Function.update p k.succ (p k.succ) 3)^2≠0)
  have hprod := ((hcoord 3).const_mul |2*center d j|).mul hrad'
  have hlog := hprod.log (by simpa [Function.update_eq_self,distance] using mul_ne_zero (mul_ne_zero hc hy) hn)
  change deriv (fun t=>knotScalar d j (Function.update p k.succ t)) (p k.succ)=_
  convert hlog.deriv using 1
  fin_cases k <;> simp [Function.update_eq_self,distance]
  all_goals simp only [←hs,Real.sqrt_sq hr.le]
  all_goals field_simp [hc,hy,hn]
  all_goals ring

theorem model_gradient_bound (d : Data) (ha : 0<d.a) (j : Fin 2) (p : Point)
    (hp : p∈halfSpace) (k : Fin 3) : |gradient (knotScalar d j) k p|≤2/p 3 := by
  have hr := radius_pos d j p hp
  have hs : (distance d j p)^2=(p 1-center d j)^2+(p 2)^2+(p 3)^2 := Real.sq_sqrt (by positivity)
  have hy : 0<p 3 := hp
  rw [model_gradient d ha j p hp k]
  have hsq : 0<(distance d j p)^2 := sq_pos_of_pos hr
  have hx : |p 1-center d j| *p 3≤(distance d j p)^2 := by
    have hh := sq_nonneg (|p 1-center d j|-p 3)
    have hab := sq_abs (p 1-center d j)
    nlinarith [sq_nonneg (p 2)]
  have hw : |p 2| *p 3≤(distance d j p)^2 := by
    have hh := sq_nonneg (|p 2|-p 3)
    have hab := sq_abs (p 2)
    nlinarith [sq_nonneg (p 1-center d j)]
  fin_cases k
  · change |(p 1-center d j)/(distance d j p)^2|≤2/p 3
    rw [abs_div,abs_of_pos hsq]
    apply (div_le_div_iff₀ hsq hy).mpr
    nlinarith
  · change |p 2/(distance d j p)^2|≤2/p 3
    rw [abs_div,abs_of_pos hsq]
    apply (div_le_div_iff₀ hsq hy).mpr
    nlinarith
  · change |1/p 3+p 3/(distance d j p)^2|≤2/p 3
    simp only [abs_of_pos (by positivity : 0<1/p 3+p 3/(distance d j p)^2)]
    have hh : p 3/(distance d j p)^2≤1/p 3 :=
      (div_le_div_iff₀ hsq hy).mpr (by nlinarith [sq_nonneg (p 1-center d j),sq_nonneg (p 2)])
    calc
      _ ≤ 1/p 3+1/p 3 := add_le_add_left hh _
      _ = _ := by ring


private theorem exp_distance_bound (d : Data) (M : ℝ) (hM : ∀p∈halfSpace, |U d p-Real.log (p 3*distanceProduct d p)|≤M)
    (p : Point) (hp : p∈halfSpace) : Real.exp (-U d p)*distanceProduct d p≤Real.exp M/p 3 := by
  have hy : 0<p 3 := hp
  have hD : 0<distanceProduct d p := mul_pos (radius_pos d 0 p hp) (radius_pos d 1 p hp)
  have hlow := (abs_le.mp (hM p hp)).1
  have he := Real.exp_le_exp.mpr (show -U d p≤M-Real.log (p 3*distanceProduct d p) by linarith)
  rw [Real.exp_sub,Real.exp_log (mul_pos hy hD)] at he
  have hh := mul_le_mul_of_nonneg_right he hD.le
  convert hh using 1
  field_simp
  ring

private theorem phi_bound (d : Data) (M : ℝ) (hM : ∀p∈halfSpace, |U d p-Real.log (p 3*distanceProduct d p)|≤M)
    (p : Point) (hp : p∈halfSpace) (k : Fin 3) : |(staticBackground d).2 p 2 k|≤Real.exp M/p 3 := by
  have hD : 0<distanceProduct d p := mul_pos (radius_pos d 0 p hp) (radius_pos d 1 p hp)
  have hy : 0<p 3 := hp
  have hE := exp_distance_bound d M hM p hp
  have hJ := KWTargetFermiRegularizerNorthBounds.regularizer_component_bound d p hp
  have hPr : |Pr d p|≤distanceProduct d p := by
    have h := hJ 1
    change |(distanceProduct d p)⁻¹*Pr d p|≤1 at h
    rw [abs_mul,abs_inv,abs_of_pos hD] at h
    simpa using (inv_mul_le_iff₀ hD).mp h
  have hPi : |Pi d p|≤distanceProduct d p := by
    have h := hJ 2
    change |(distanceProduct d p)⁻¹*Pi d p|≤1 at h
    rw [abs_mul,abs_inv,abs_of_pos hD] at h
    simpa using (inv_mul_le_iff₀ hD).mp h
  fin_cases k
  · change |(0:ℝ)|≤_; simp; positivity
  · change |-Real.exp (-U d p)*Pi d p|≤_
    rw [abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hPi (Real.exp_pos _).le).trans hE
  · change |Real.exp (-U d p)*Pr d p|≤_
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hPr (Real.exp_pos _).le).trans hE


private theorem bracket_bound (a b : KWStaticKWAlgebra.Vec) (B : ℝ)
    (ha : ∀k, |a k|≤1) (hb : ∀k, |b k|≤B) (k : Fin 3) :
    |KWStaticKWAlgebra.bracket a b k|≤2*B := by
  have hm (i j : Fin 3) : |a i*b j|≤B := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)).trans (by simpa using hb j)
  have hh (i j l m : Fin 3) : |a i*b j-a l*b m|≤2*B :=
    (abs_sub _ _).trans (by linarith [hm i j,hm l m])
  fin_cases k
  · exact hh 1 2 2 1
  · exact hh 2 0 0 2
  · exact hh 0 1 1 0

private theorem profile_height_bound (d : Data) (p : Point) (hp : p∈halfSpace) (G E : ℝ)
    (hG : 0≤G) (hE : 0≤E)
    (hg : ∀k, |gradient (U d) k p|≤G/p 3)
    (hphi : ∀k, |(staticBackground d).2 p 2 k|≤E/p 3)
    (row : Fin 7) (k : Fin 3) :
    |KWTargetFermiResidualProfile.profile d p row k|≤(4+2*G+2*E)/p 3 := by
  have hy : 0<p 3 := hp
  have hJ := KWTargetFermiRegularizerNorthBounds.regularizer_component_bound d p hp
  have hdJ := KWTargetFermiRegularizerNorthBounds.regularizer_derivative_height_bound d p hp
  have hT (l : Fin 3) : |KWTargetFermiResidual.T l|≤1 := by fin_cases l <;> norm_num [KWTargetFermiResidual.T]
  have hJT := bracket_bound _ KWTargetFermiResidual.T 1 hJ hT k
  have hJPhi := bracket_bound _ ((staticBackground d).2 p 2) (E/p 3) hJ hphi k
  have hgT (i : Fin 3) (l : Fin 3) : |gradient (U d) i p*KWTargetFermiResidual.T l|≤G/p 3 := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hT l) (abs_nonneg _)).trans (by simpa using hg i)
  have hJg := bracket_bound _ ((gradient (U d) 2 p) • KWTargetFermiResidual.T) (G/p 3) hJ (hgT 2) k
  have hgJT (i : Fin 3) : |gradient (U d) i p*KWStaticKWAlgebra.bracket (KWTargetFermiConnectionJets.regularizer d p) KWTargetFermiResidual.T k|≤2*(G/p 3) := by
    rw [abs_mul]
    have hh := mul_le_mul (hg i) hJT (abs_nonneg _) (by positivity : 0≤G/p 3)
    convert hh using 1
    ring
  have htarget : (4+2*G+2*E)/p 3=4/p 3+2*(G/p 3)+2*(E/p 3) := by ring
  rw [htarget]
  have hGe : 0≤G/p 3 := by positivity
  have hEe : 0≤E/p 3 := by positivity
  have hfour : 0≤4/p 3 := by positivity
  fin_cases row
  · change |KWTargetFermiConnectionJets.regularizerDerivative d p 0 k-gradient (U d) 1 p*KWStaticKWAlgebra.bracket (KWTargetFermiConnectionJets.regularizer d p) KWTargetFermiResidual.T k|≤_
    exact (abs_sub _ _).trans (by linarith [hdJ 0 k,hgJT 1])
  · change |KWTargetFermiConnectionJets.regularizerDerivative d p 1 k+gradient (U d) 0 p*KWStaticKWAlgebra.bracket (KWTargetFermiConnectionJets.regularizer d p) KWTargetFermiResidual.T k|≤_
    exact (abs_add _ _).trans (by linarith [hdJ 1 k,hgJT 0])
  · change |KWTargetFermiConnectionJets.regularizerDerivative d p 2 k|≤_
    exact (hdJ 2 k).trans (by linarith)
  · change |(0:ℝ)|≤_; simp; positivity
  · change |-(gradient (U d) 2 p*KWTargetFermiResidual.T k-KWStaticKWAlgebra.bracket (KWTargetFermiConnectionJets.regularizer d p) ((staticBackground d).2 p 2) k)|≤_
    rw [abs_neg]
    exact (abs_sub _ _).trans (by linarith [hgT 2 k,hJPhi])
  · change |(0:ℝ)|≤_; simp; positivity
  · change |(staticBackground d).2 p 2 k+KWStaticKWAlgebra.bracket (KWTargetFermiConnectionJets.regularizer d p) ((gradient (U d) 2 p) • KWTargetFermiResidual.T) k|≤_
    exact (abs_add _ _).trans (by linarith [hphi k,hJg])

/-- The imported knot expansion and comparison bound imply the actual seven-row
fixed profile bound on every northern cone. Constants precede the point; no
profile estimate, polynomial nonvanishing, or core membership is assumed. -/
theorem north_profile_bound (d : Data) (ha : 0<d.a) (hI0 : I0 d)
    (j : Fin 2) (l u : ℝ) (hlu : l≤u) (A : ℝ) (hA : 0<A) :
    ∃ C:ℝ, 0≤C ∧ ∃eta:ℝ, 0<eta ∧ ∀p:Point, p∈halfSpace →
      p 0∈Icc l u → distance d j p<eta → distance d j p≤A*p 3 →
      ∀row:Fin 7, ∀k:Fin 3, |KWTargetFermiResidualProfile.profile d p row k|≤C/distance d j p := by
  obtain ⟨C0,hC0,eta0,heta0,hknot⟩ := knot_estimate_at d hI0 j l u hlu
  obtain ⟨M,_hM,hM⟩ := hI0.comparison
  let G := C0+2
  let E := Real.exp M
  let L := 4+2*G+2*E
  have hG : 0≤G := by dsimp [G]; linarith
  have hE : 0≤E := (Real.exp_pos M).le
  have hL : 0≤L := by dsimp [L]; positivity
  refine ⟨L*A,mul_nonneg hL hA.le,min eta0 1,lt_min heta0 zero_lt_one,?_⟩
  intro p hp ht hr hnorth row k
  have hy : 0<p 3 := hp
  have hR := radius_pos d j p hp
  have hr0 : distance d j p<eta0 := lt_of_lt_of_le hr (min_le_left _ _)
  have hr1 : distance d j p≤1 := (lt_of_lt_of_le hr (min_le_right _ _)).le
  have hg (i : Fin 3) : |gradient (U d) i p|≤G/p 3 := by
    have hj := (hknot p hp ht hr0).2 i
    rw [abs_mul,abs_of_pos hy] at hj
    have he : |gradient (U d) i p-gradient (knotScalar d j) i p|≤C0/p 3 := by
      apply (le_div_iff₀ hy).mpr
      calc
        _ = p 3*|gradient (U d) i p-gradient (knotScalar d j) i p| := by ring
        _ ≤ C0*distance d j p := hj
        _ ≤ C0 := by nlinarith
    have hm := model_gradient_bound d ha j p hp i
    have ht := abs_add (gradient (U d) i p-gradient (knotScalar d j) i p) (gradient (knotScalar d j) i p)
    have hsum : gradient (U d) i p-gradient (knotScalar d j) i p+gradient (knotScalar d j) i p=gradient (U d) i p := by ring
    rw [hsum] at ht
    calc
      _ ≤ C0/p 3+2/p 3 := ht.trans (add_le_add he hm)
      _ = G/p 3 := by dsimp [G]; ring
  have hprof := profile_height_bound d p hp G E hG hE hg (phi_bound d M hM p hp) row k
  change |KWTargetFermiResidualProfile.profile d p row k|≤L/p 3 at hprof
  apply hprof.trans
  apply (div_le_div_iff₀ hy hR).mpr
  nlinarith

end KWTargetFermiNorthCoreBounds
