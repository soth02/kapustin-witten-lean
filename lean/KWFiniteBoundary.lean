import KWChargeOneCorner

noncomputable section
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWMinimumTarget KWStaticKWAlgebra
open KWA3EuclideanCoordinates KWChargeOneCorner Set
open scoped ContDiff

namespace KWFiniteBoundary

/-- Reading in the physical Fermi frame preserves the Euclidean norm on all 24 slots. -/
theorem fermi_norm (d : Data) (s : Amplitude) (j : Fin 2) (v : Correction) (p : Point) :
    ‖euclideanState (knotRead d s j v p)‖ =
    ‖euclideanState (correctionValue v (fermiExtension d s j p))‖ := by
  let t := p 0
  let q := fermiExtension d s j p
  let Q := fermiFrame d s j t
  have rotation (a h x z : ℝ) (hn : a ≠ 0) (hs : a^2=1+h^2) :
      (a⁻¹*x+h/a*z)^2+(-h/a*x+a⁻¹*z)^2 = x^2+z^2 := by
    calc
      _ = ((x+h*z)^2+(-h*x+z)^2)/a^2 := by field_simp; ring
      _ = _ := (div_eq_iff (pow_ne_zero 2 hn)).mpr (by rw [hs]; ring)
  have hA (A : Field) : ∑ i, ∑ k, (frameRead Q A q i k)^2 = ∑ i, ∑ k, (A q i k)^2 := by
    rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i k => (A q i k)^2)]
    apply Finset.sum_congr rfl
    intro k _
    have ha : 0 < alpha d s j t := by unfold alpha; positivity
    have h := rotation (alpha d s j t) (s j*deriv (d.profile j) t) (A q 0 k) (A q 2 k)
      ha.ne' (Real.sq_sqrt (by positivity))
    simp [frameRead,Q,fermiFrame,Fin.sum_univ_four]
    linarith only [h]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  simp [FieldIndex,Fintype.sum_prod_type,euclideanState_apply,Real.norm_eq_abs,sq_abs,knotRead,correctionValue]
  exact congrArg₂ (· + ·) (hA v.1) (hA v.2)

def ExplicitEstimate (d : Data) (s : Amplitude) (v : Correction) (ν : ℝ) : Prop :=
  ∀ (j : Fin 2) (l u : ℝ), l ≤ u → ∃ A : ℝ, 0 ≤ A ∧ ∃ B : ℝ, 0 ≤ B ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ R : ℝ, 0 < R → R < δ → ∀ q ∈ Icc l u ×ˢ hemisphere,
      let p := knotPoint d j R q
      ‖euclideanState ((R*q.2 2) • knotRead d s j (addCorrection (approximation d s) v) p -
        comparison d s j (q.1,R,q.2))‖ ≤ A*(R*q.2 2)^ν + B*R*(q.2 2)^2

theorem explicit_estimate (b : Fin 2 → ℝ → ℝ) (hd : ValidData (KWFixedProfiles.datum b))
    (s : Amplitude) (hg : ValidGeometry (KWFixedProfiles.datum b) s) (v : Correction) (ν : ℝ)
    (hb : KWBoundaryComparison.KnotRemainder (KWFixedProfiles.datum b) s v ν) :
    ExplicitEstimate (KWFixedProfiles.datum b) s v ν := by
  let d := KWFixedProfiles.datum b
  obtain ⟨B,hB,stat⟩ := KWBoundaryModel.static_field b
  intro j l u hlu
  obtain ⟨A,hA,δ,hδ,mixed⟩ := hb j l u hlu
  refine ⟨A,hA,B,hB,min δ (min (1/4) (min d.r1 d.Y)),lt_min hδ
    (lt_min (by norm_num) (lt_min hd.2.1 hd.2.2.2.2.1)),?_⟩
  intro R hR hr q hq
  simp only [lt_min_iff] at hr
  let p := knotPoint d j R q
  let y := R*q.2 2
  have hy : 0 < y := mul_pos hR hq.2.2
  have hrad : distance d j p = R := KWKnotJetAssembly.knot_point_radius d j R q hR hq.2
  have hs := stat j p hy (hrad.trans_lt hr.2.1)
  have hv := mixed R hR hr.1 q hq
  have delta : KWBoundaryComparison.remainderNorm d s v (fermiExtension d s j p) =
      ‖euclideanState (correctionValue v (fermiExtension d s j p))‖ := by
    unfold KWBoundaryComparison.remainderNorm
    let z := fermiExtension d s j p
    have h : correctionValue (addCorrection (approximation d s) v) z =
        correctionValue (approximation d s) z + correctionValue v z := rfl
    change ‖euclideanState (correctionValue (addCorrection (approximation d s) v) z -
      correctionValue (approximation d s) z)‖ = _
    rw [h,add_sub_cancel_left]
  change KWBoundaryComparison.remainderNorm d s v (fermiExtension d s j p) ≤ _ at hv
  rw [delta,←fermi_norm] at hv
  have errV : ‖euclideanState (y • knotRead d s j v p)‖ ≤ A*y^ν := by
    rw [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hy]
    apply (mul_le_mul_of_nonneg_left hv hy.le).trans
    apply le_of_eq
    have powers : A*R^(ν-1)*(q.2 2)^(ν-1) = A*y^(ν-1) := by
      rw [show y^(ν-1) = R^(ν-1)*(q.2 2)^(ν-1) from Real.mul_rpow hR.le hq.2.2.le, mul_assoc]
    rw [powers]
    change y*(A*y^(ν-1))=A*y^ν
    rw [Real.rpow_sub_one hy.ne']
    field_simp
  have errA : ‖euclideanState (y • knotRead d s j (approximation d s) p - comparison d s j (q.1,R,q.2))‖
      ≤ B*R*(q.2 2)^2 := by
    rw [show y • knotRead d s j (approximation d s) p - comparison d s j (q.1,R,q.2) = _
      from approximation_identity d hd s hg j q.1 R q.2 hR (lt_min hr.2.2.1 hr.2.2.2) hq.2,
      map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos hy]
    change ‖euclideanState _‖ ≤ B*(y/distance d j p) at hs
    rw [hrad] at hs
    apply (mul_le_mul_of_nonneg_left hs hy.le).trans
    change R*q.2 2*(B*(R*q.2 2/R)) ≤ _
    apply le_of_eq
    field_simp
    ring
  change ‖euclideanState (y • knotRead d s j (addCorrection (approximation d s) v) p - _)‖ ≤ _
  rw [KWA3BoundaryDecayKnot.knotRead_add,smul_add]
  rw [show y • knotRead d s j (approximation d s) p + y • knotRead d s j v p - comparison d s j (q.1,R,q.2) =
    y • knotRead d s j v p + (y • knotRead d s j (approximation d s) p - comparison d s j (q.1,R,q.2)) by abel,
    map_add]
  exact (norm_add_le _ _).trans (add_le_add errV errA)

theorem fixed_profiles (b : Fin 2 → ℝ → ℝ)
    (hb : ∀ j, ContDiff ℝ (∞ : WithTop ℕ∞) (b j) ∧ HasCompactSupport (b j)) :
    let d := KWFixedProfiles.datum b
    ∃ ν : ℝ, 0 < ν ∧ ν < 1/4 ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ r : ℝ,
      0 < r ∧ C*ρ ≤ r ∧ ∀ s : Amplitude, amplitudeSize s < ρ →
        ValidGeometry d s ∧ Unique d r s ∧ ∃ v : Correction,
          Good d ν C s v ∧ KWBentTrace.HasTrace d s v ∧ ExplicitEstimate d s v ν := by
  obtain ⟨ν,hn,hq,C,hC,ρ,hρ,r,hr,ball,solve⟩ := KWBentTrace.fixed_profiles b hb
  obtain ⟨ha,hr₁,hr₂,hsep,hY,_,tail⟩ := KWDataExist212.withScalar_valid KWReferenceCurvature.scalar
  have hd : ValidData (KWFixedProfiles.datum b) := ⟨ha,hr₁,hr₂,hsep,hY,hb,tail⟩
  refine ⟨ν,hn,hq,C,hC,ρ,hρ,r,hr,ball,?_⟩
  intro s hs
  obtain ⟨geo,uniq,v,good,mixed,tr⟩ := solve s hs
  exact ⟨geo,uniq,v,good,tr,explicit_estimate b hd s geo v ν mixed⟩

end KWFiniteBoundary
