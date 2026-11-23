import FermiNorthCoreBounds
import JointApproximation
import OrdinaryScalarBound

/-! Actual static-field bounds from the explicit scalar import. The estimates
below use the full-hemisphere knot input and the actual reconstructed fields;
no bound on a replacement background is supplied. -/
noncomputable section
namespace KWA1StaticLocal
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetScalarImport KWTargetFermiNorthCoreBounds KWTargetOrdinaryBound
open KWStaticKWReconstruction Filter Set
open scoped Topology

private theorem radius_pos (d : Data) (j : Fin 2) (p : Point) (hp : p∈halfSpace) :
    0<distance d j p := by
  have hy : 0<p 3 := hp
  unfold distance
  positivity

/-- The global S2 bracket bounds both actual polynomial Higgs numerators. -/
theorem scaled_numerators (d : Data) (hS2 : S2 d) :
    ∃ E:ℝ, 0≤E ∧ ∀p:Point, p∈halfSpace →
      |p 3*(Real.exp (-U d p)*Pr d p)|≤E ∧
      |p 3*(Real.exp (-U d p)*Pi d p)|≤E := by
  obtain ⟨M,hM,hbound⟩ := hS2
  refine ⟨Real.exp M,(Real.exp_pos M).le,?_⟩
  intro p hp
  have hy : 0<p 3 := hp
  have hD : 0<distanceProduct d p := mul_pos (radius_pos d 0 p hp) (radius_pos d 1 p hp)
  have hlow := (abs_le.mp (hbound p hp)).1
  have he := Real.exp_le_exp.mpr (show -U d p≤M-Real.log (p 3*distanceProduct d p) by linarith)
  rw [Real.exp_sub,Real.exp_log (mul_pos hy hD)] at he
  have hJ := KWTargetFermiRegularizerNorthBounds.regularizer_component_bound d p hp
  have hnum (v:ℝ) (hv:|v|≤distanceProduct d p) :
      |p 3*(Real.exp (-U d p)*v)|≤Real.exp M := by
    rw [abs_mul,abs_mul,abs_of_pos hy,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ p 3*(Real.exp (-U d p)*distanceProduct d p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le) hy.le
      _ ≤ p 3*((Real.exp M/(p 3*distanceProduct d p))*distanceProduct d p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he hD.le) hy.le
      _ = Real.exp M := by field_simp; ring
  constructor
  · apply hnum
    have h := hJ 1
    change |(distanceProduct d p)⁻¹*Pr d p|≤1 at h
    rw [abs_mul,abs_inv,abs_of_pos hD] at h
    simpa using (inv_mul_le_iff₀ hD).mp h
  · apply hnum
    have h := hJ 2
    change |(distanceProduct d p)⁻¹*Pi d p|≤1 at h
    rw [abs_mul,abs_inv,abs_of_pos hD] at h
    simpa using (inv_mul_le_iff₀ hD).mp h

/-- Finite reconstruction transfers the scalar bounds to the actual pair. -/
theorem scaled_reconstruction (d : Data) (p : Point) (G E:ℝ)
    (hG:0≤G) (_hE:0≤E)
    (hg:∀k:Fin 3, |p 3*gradient (U d) k p|≤G)
    (he:|p 3*(Real.exp (-U d p)*Pr d p)|≤E ∧
      |p 3*(Real.exp (-U d p)*Pi d p)|≤E) :
    ‖p 3 • correctionValue (staticBackground d) p‖≤max G E := by
  apply norm_prod_le_iff.mpr
  constructor <;> apply (pi_norm_le_iff_of_nonneg (le_trans hG (le_max_left _ _))).mpr <;>
    intro i <;> apply (pi_norm_le_iff_of_nonneg (le_trans hG (le_max_left _ _))).mpr <;> intro k
  all_goals fin_cases i <;> fin_cases k <;>
    simp [correctionValue,staticBackground,connection,higgs,
      KWStaticKWDerivatives.reconstructedA,KWStaticKWDerivatives.reconstructedPhi,
      KWStaticKWAlgebra.staticA,KWStaticKWAlgebra.staticPhi,
      Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons,Real.norm_eq_abs,mul_zero,abs_zero,mul_neg,abs_neg]
  all_goals first
    | exact Or.inl hG
    | exact Or.inl (by simpa [abs_mul] using hg 0)
    | exact Or.inl (by simpa [abs_mul] using hg 1)
    | exact Or.inl (by simpa [abs_mul] using hg 2)
    | exact Or.inr (by simpa [abs_mul] using he.1)
    | exact Or.inr (by simpa [abs_mul] using he.2)

/-- A uniform bound at each root, including arbitrarily small angular height.
The time interval is fixed before the constants. -/
theorem knot_scaled_static_bound (d : Data) (ha : 0<d.a) (hI0:I0 d)
    (j:Fin 2) (l u:ℝ) (hlu:l≤u) :
    ∃ C:ℝ, 0≤C ∧ ∃eta:ℝ, 0<eta ∧ ∀p:Point, p∈halfSpace →
      p 0∈Icc l u → distance d j p<eta →
      ‖p 3 • correctionValue (staticBackground d) p‖≤C := by
  obtain ⟨C,hC,eta,heta,hk⟩ := knot_estimate_at d hI0 j l u hlu
  obtain ⟨E,hE,he⟩ := scaled_numerators d hI0.comparison
  refine ⟨max (C+2) E,le_trans (by linarith) (le_max_left _ _),
    min eta 1,lt_min heta zero_lt_one,?_⟩
  intro p hp ht hr
  have hy : 0<p 3 := hp
  have hrad : distance d j p≤1 := (lt_of_lt_of_le hr (min_le_right _ _)).le
  have hg (k:Fin 3) : |p 3*gradient (U d) k p|≤C+2 := by
    have he' := (hk p hp ht (lt_of_lt_of_le hr (min_le_left _ _))).2 k
    have hm := model_gradient_bound d ha j p hp k
    have hm' : |p 3*gradient (knotScalar d j) k p|≤2 := by
      rw [abs_mul,abs_of_pos hy]
      have hh := mul_le_mul_of_nonneg_left hm hy.le
      convert hh using 1; field_simp
    calc
      _ = |p 3*(gradient (U d) k p-gradient (knotScalar d j) k p)+
        p 3*gradient (knotScalar d j) k p| := by congr 1; ring
      _ ≤ |p 3*(gradient (U d) k p-gradient (knotScalar d j) k p)|+
        |p 3*gradient (knotScalar d j) k p| := abs_add _ _
      _ ≤ C*distance d j p+2 := add_le_add he' hm'
      _ ≤ C+2 := by nlinarith
  exact scaled_reconstruction d p (C+2) E (by linarith) hE hg (he p hp)

private theorem tau_bound (d:Data) (q:BoundaryPoint) (hq:q∈ordinaryBoundary d) :
    ‖ordinaryTauFrame d q‖≤1 := by
  have hb : 0<boundaryModulus d q := hq
  have hs : (boundaryModulus d q)^2=
      (Pr d (extendPoint q 0))^2+(Pi d (extendPoint q 0))^2 := Real.sq_sqrt (by positivity)
  have hn (v w:ℝ) (he:(boundaryModulus d q)^2=v^2+w^2) : |v|≤boundaryModulus d q := by
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg w]
  have hr := hn _ _ hs
  have hi := hn _ _ (show (boundaryModulus d q)^2=(Pi d (extendPoint q 0))^2+(Pr d (extendPoint q 0))^2 by linarith)
  have hdiv (v:ℝ) (hv:|v|≤boundaryModulus d q) : |(boundaryModulus d q)⁻¹*v|≤1 := by
    rw [abs_mul,abs_inv,abs_of_pos hb]
    exact (inv_mul_le_iff₀ hb).mpr (by simpa using hv)
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)).mpr
  intro k
  fin_cases i <;> fin_cases k <;>
    simp [ordinaryTauFrame,T,boundaryT1,boundaryT2,M1,M2,Pi.smul_apply,Real.norm_eq_abs,
      mul_neg,abs_neg,abs_of_pos hb]
  all_goals first
    | simpa [abs_mul,abs_inv,abs_of_pos hb] using hdiv _ hr
    | simpa [abs_mul,abs_inv,abs_of_pos hb] using hdiv _ hi

/-- The actual O1 limit, derived from I0's scalar clauses, gives a uniform
ordinary-boundary bound. The value 2 is independent of the compact set. -/
theorem ordinary_scaled_static_bound (d:Data) (hI0:I0 d)
    (K:Set BoundaryPoint) (hK:IsCompact K) (ho:K⊆ordinaryBoundary d) :
    ∃eta:ℝ, 0<eta ∧ ∀q∈K, ∀y:ℝ, 0<y → y<eta →
      ‖y • correctionValue (staticBackground d) (extendPoint q y)‖≤2 := by
  obtain ⟨beta,hb,_,hg⟩ := hI0.ordinary
  have ho1 := (KWTargetOrdinaryRates.gradient_bound_implies_ordinary_boundary
    d beta hb hI0.trace hg).1 K hK ho
  have hphi := Metric.tendstoUniformlyOn_iff.mp ho1.1 1 zero_lt_one
  have ha := Metric.tendstoUniformlyOn_iff.mp ho1.2 1 zero_lt_one
  have he : ∀ᶠ y:ℝ in 𝓝[>] 0, ∀q∈K,
      ‖y • correctionValue (staticBackground d) (extendPoint q y)‖≤2 := by
    filter_upwards [hphi,ha] with y hy hya q hq
    have hphiq := hy q hq
    have haq := hya q hq
    rw [ordinaryRead_zero] at hphiq haq
    have ha' : ‖y • (staticBackground d).1 (extendPoint q y)‖<1 := by
      simpa [dist_eq_norm,dist_comm] using haq
    have hp' : ‖y • (staticBackground d).2 (extendPoint q y)-ordinaryTauFrame d q‖<1 := by
      simpa [dist_eq_norm,norm_sub_rev] using hphiq
    apply norm_prod_le_iff.mpr
    constructor
    · exact ha'.le.trans (by norm_num)
    · calc
        _ ≤ ‖y • (staticBackground d).2 (extendPoint q y)-ordinaryTauFrame d q‖+
          ‖ordinaryTauFrame d q‖ := by
            have hn := norm_add_le (y • (staticBackground d).2 (extendPoint q y)-ordinaryTauFrame d q) (ordinaryTauFrame d q)
            simpa using hn
        _ ≤ 2 := by linarith [tau_bound d q (ho hq)]
  obtain ⟨eta,heta,hinterval⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨eta,heta,?_⟩
  intro q hq y hy hye
  exact hinterval ⟨by simpa [Metric.mem_ball,Real.dist_eq,abs_of_pos hy] using hye,hy⟩ q hq

end KWA1StaticLocal
