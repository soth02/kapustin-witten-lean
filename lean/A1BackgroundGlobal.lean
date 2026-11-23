import A1BackgroundInterior
import A1CollarUniform
import A1GeometryInverse
import A1BackgroundTransport

/-! Actual height-scaled physical background control. Coordinate pullback
and evaluation remain distinct; the inverse Jacobian is retained explicitly. -/
noncomputable section
namespace KWA1BackgroundGlobal
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWStaticKWAlgebra
open KWTargetScalarImport KWTargetBentSupport KWA1PullbackJets KWAlignedAugmentedSource
open KWA1Geometry KWA1StaticBounds KWA1BackgroundInterior KWA1CollarUniform
open KWA1GeometryInverse KWA1BackgroundTransport Set
local instance : NormedAddCommGroup (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedAddCommGroup
local instance : NormedSpace ℝ (Matrix (Fin 4) (Fin 4) ℝ) := Matrix.normedSpace

def statePull (K:Matrix (Fin 4) (Fin 4) ℝ) (a:Fields×Fields) : Fields×Fields :=
  (valuePull K a.1,valuePull K a.2)

private theorem valuePull_bound (K:Matrix (Fin 4) (Fin 4) ℝ) (a:Fields) :
    ‖valuePull K a‖≤4*‖K‖*‖a‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  calc
    _ ≤ ∑j:Fin 4,‖K j i*a j k‖ := norm_sum_le _ _
    _ ≤ ∑_j:Fin 4,‖K‖*‖a‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul]
      have hK : ‖K j i‖≤‖K‖ := (norm_le_pi_norm (K j) i).trans (norm_le_pi_norm K j)
      have ha : ‖a j k‖≤‖a‖ := (norm_le_pi_norm (a j) k).trans (norm_le_pi_norm a j)
      exact mul_le_mul hK ha (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp; ring

/-- Finite pointwise covector control in the frozen Pi/product norm. -/
theorem statePull_bound (K:Matrix (Fin 4) (Fin 4) ℝ) (a:Fields×Fields) :
    ‖statePull K a‖≤4*‖K‖*‖a‖ := by
  apply norm_prod_le_iff.mpr
  constructor
  · exact (valuePull_bound K a.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le a) (by positivity))
  · exact (valuePull_bound K a.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le a) (by positivity))

private theorem statePull_one (a:Fields×Fields) : statePull 1 a=a := by
  apply Prod.ext <;> ext i k <;> simp [statePull,valuePull,Matrix.one_apply]

private theorem statePull_sub (K:Matrix (Fin 4) (Fin 4) ℝ) (a b:Fields×Fields) :
    statePull K (a-b)=statePull K a-statePull K b := by
  apply Prod.ext <;> ext i k <;>
    simp [statePull,valuePull,Prod.fst_sub,Prod.snd_sub,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

private theorem statePull_matrix_sub (K L:Matrix (Fin 4) (Fin 4) ℝ) (a:Fields×Fields) :
    statePull (K-L) a=statePull K a-statePull L a := by
  apply Prod.ext <;> ext i k <;>
    simp [statePull,valuePull,Matrix.sub_apply,sub_mul,Finset.sum_sub_distrib]

private theorem statePull_smul (K:Matrix (Fin 4) (Fin 4) ℝ) (a:Fields×Fields) (y:ℝ) :
    statePull K (y • a)=y • statePull K a := by
  apply Prod.ext <;> ext i k <;>
    simp [statePull,valuePull,Pi.smul_apply,Finset.mul_sum,mul_left_comm]

/-- Both the small raw-collar error and the inverse-Jacobian error are
retained. This is not a coordinate-invariance assertion for field norms. -/
theorem scaled_recovery_bound (K:Matrix (Fin 4) (Fin 4) ℝ)
    (a b:Fields×Fields) (y:ℝ) :
    ‖y • (statePull K a-b)‖≤
      4*‖K‖*‖y • (a-b)‖+4*‖K-1‖*‖y • b‖ := by
  have he : statePull K a-b=statePull K (a-b)+statePull (K-1) b := by
    rw [statePull_sub,statePull_matrix_sub,statePull_one]
    abel
  rw [he,smul_add,←statePull_smul,←statePull_smul]
  exact (norm_add_le _ _).trans (add_le_add (statePull_bound _ _) (statePull_bound _ _))

/-- Global physical-background estimate for the literal approximation and
height-preserving alignment. The boundary collar, the complete positive-height
transition, and the exactly static exterior cover the actual half-space.
The supplied scalar clauses remain the explicit I0 hypothesis. -/
theorem global_background_difference (d:Data) (hd:ValidData d) (hI:I0 d) :
    ∃C:ℝ, 0≤C ∧ ∃rho:ℝ, 0<rho ∧ ∀s:Amplitude,
      amplitudeSize s<rho → ∀p:Point, p∈halfSpace →
      ‖p 3 • (correctionValue (approximation d s) (alignment d s p)-
        correctionValue (staticBackground d) p)‖≤C*amplitudeSize s := by
  obtain ⟨CL,hCL,rL,hrL,hLow⟩ := low_collar_bound d hd hI
  obtain ⟨CI,hCI,rI,hrI,hInterior⟩ := positive_height_background_difference d hd hI.smooth
  obtain ⟨CK,hCK,rK,hrK,hMatrix⟩ := uniform_matrix_bounds d hd
  obtain ⟨rg,hrg,hGeometry⟩ := KWTargetSmallBendGeometry.small_bend_geometry d hd
  obtain ⟨B,hB,hStatic⟩ := capped_static_bound_at d hd hI (window d) (window_compact d hd)
  let CB := 4*(1+CK)*CL+4*CK*B
  have hCB : 0≤CB := by dsimp [CB]; positivity
  let r := min rL (min rI (min rK (min rg 1)))
  have hr : 0<r := lt_min hrL (lt_min hrI (lt_min hrK (lt_min hrg zero_lt_one)))
  refine ⟨max CB CI,le_trans hCB (le_max_left _ _),r,hr,?_⟩
  intro s hs p hp
  have hlim : amplitudeSize s<rL ∧ amplitudeSize s<rI ∧
      amplitudeSize s<rK ∧ amplitudeSize s<rg ∧ amplitudeSize s<1 := by
    simpa only [r,lt_min_iff] using hs
  have hg := (hGeometry s hlim.2.2.2.1).1
  have ham : 0≤amplitudeSize s := by unfold amplitudeSize; positivity
  by_cases hout : boundaryPoint p∉window d ∨ 4*d.Y≤p 3
  · rw [physical_background_outside d hd s hg p hout,sub_self,smul_zero,norm_zero]
    exact mul_nonneg (le_trans hCB (le_max_left _ _)) ham
  · have hw : boundaryPoint p∈window d := by
      by_contra h
      exact hout (Or.inl h)
    have hcap : p 3<4*d.Y := lt_of_not_ge (fun h=>hout (Or.inr h))
    by_cases hlow : p 3≤d.Y
    · let K := jacobian (Function.invFun (alignment d s)) (alignment d s p)
      have hKm : ‖K-1‖≤CK*amplitudeSize s := (hMatrix s hlim.2.2.1 p hp).2.1
      have hKn : ‖K‖≤1+CK := by
        calc
          _ ≤ ‖K-1‖+‖(1:Matrix (Fin 4) (Fin 4) ℝ)‖ := by
            have he : K=(K-1)+1 := by abel
            conv_lhs => rw [he]
            exact norm_add_le _ _
          _ ≤ CK*amplitudeSize s+1 := add_le_add hKm (by simp)
          _ ≤ 1+CK := by nlinarith [hlim.2.2.2.2]
      have hraw := hLow s hlim.1 p hw hp hlow
      have hstat : ‖p 3 • correctionValue (staticBackground d) p‖≤B := by
        simpa [norm_smul,Real.norm_of_nonneg hp.le] using hStatic p hw hp hcap.le
      have hrecovery : correctionValue (approximation d s) (alignment d s p)=
          statePull K (correctionValue (collar d s) p) :=
        low_physical_recovery d hd s hg p hlow
      rw [hrecovery]
      calc
        _ ≤ 4*‖K‖*‖p 3 • (correctionValue (collar d s) p-
            correctionValue (staticBackground d) p)‖+
            4*‖K-1‖*‖p 3 • correctionValue (staticBackground d) p‖ :=
          scaled_recovery_bound K _ _ (p 3)
        _ ≤ 4*(1+CK)*(CL*amplitudeSize s)+4*(CK*amplitudeSize s)*B := by
          gcongr
        _ = CB*amplitudeSize s := by dsimp [CB]; ring
        _ ≤ max CB CI*amplitudeSize s :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) ham
    · have hk : p∈supportWindow d := by
        refine ⟨(boundaryPoint p,p 3),⟨hw,hp.le,hcap.le⟩,?_⟩
        ext i
        fin_cases i <;> rfl
      exact (hInterior s hlim.2.1 p hk (le_of_not_ge hlow)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ham)

end KWA1BackgroundGlobal
