import A1BackgroundTransport
import FermiRegularizerNorthBounds

/-! Literal low-collar comparison, with the actual static field left visible. -/
noncomputable section
namespace KWA1CollarComparison
open KWTargetPerturbation KWTargetApproximation KWStaticKWAlgebra
open KWStaticKWReconstruction
open KWTargetFermiConnectionJets KWTargetFermiRegularizerNorthBounds

theorem norm_extend (v:Fin 3→ℝ) : ‖extendCovector v‖≤‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr
  intro i
  fin_cases i <;> simp only [extendCovector,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three]
  · exact norm_le_pi_norm v 0
  · exact norm_le_pi_norm v 1
  · exact norm_le_pi_norm v 2
  · simp

theorem normalized_generators (d:Data) (p:Point) (hp:p∈halfSpace) :
    ‖(distanceProduct d p)⁻¹ • M1 d p‖≤1 ∧
    ‖(distanceProduct d p)⁻¹ • M2 d p‖≤1 := by
  have h (k:Fin 3): ‖((distanceProduct d p)⁻¹ • M1 d p) k‖≤1 :=
    regularizer_component_bound d p hp k
  refine ⟨(pi_norm_le_iff_of_nonneg (by norm_num)).mpr h,?_⟩
  apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
  intro k
  fin_cases k
  · simp [M2]
  · simpa [M1,M2,Pi.smul_apply,smul_eq_mul] using h 2
  · simpa [M1,M2,Pi.smul_apply,smul_eq_mul] using h 1

theorem connection_difference (d:Data) (s:Amplitude) (p:Point) (i:Fin 4) :
    (collar d s).1 p i-(staticBackground d).1 p i=
      extendCovector (omega d s (boundaryPoint p) 1 0) i •
        ((distanceProduct d p)⁻¹ • M2 d p)+
      extendCovector (omega d s (boundaryPoint p) 2 1) i • T+
      extendCovector (omega d s (boundaryPoint p) 0 2) i •
        ((distanceProduct d p)⁻¹ • M1 d p) := by
  ext k
  simp [collar,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

theorem higgs_difference (d:Data) (s:Amplitude) (p:Point) (i:Fin 4) :
    (collar d s).2 p i-(staticBackground d).2 p i=
      ∑a:Fin 3,extendCovector (fun j=>theta d s (boundaryPoint p) a j-
        theta d 0 (boundaryPoint p) a j) i • (staticBackground d).2 p a.castSucc := by
  fin_cases i <;> ext k <;> fin_cases k <;>
    simp [collar,staticBackground,higgs,KWStaticKWDerivatives.reconstructedPhi,
      staticPhi,M1,M2,T,extendCovector,theta_zero,Fin.sum_univ_succ] <;> ring

theorem connection_norm_bound (d:Data) (s:Amplitude) (p:Point) (hp:p∈halfSpace) :
    ‖(collar d s).1 p-(staticBackground d).1 p‖≤
      3*‖omega d s (boundaryPoint p)‖ := by
  obtain ⟨h1,h2⟩:=normalized_generators d p hp
  have hw (a b:Fin 3) (i:Fin 4):
      ‖extendCovector (omega d s (boundaryPoint p) a b) i‖≤‖omega d s (boundaryPoint p)‖ :=
    (norm_le_pi_norm _ i).trans ((norm_extend _).trans
      ((norm_le_pi_norm _ b).trans (norm_le_pi_norm _ a)))
  have hT:‖T‖≤1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro k; fin_cases k <;> norm_num [T]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖(collar d s).1 p i-(staticBackground d).1 p i‖≤_
  rw [connection_difference]
  have ha:=norm_smul_le (extendCovector (omega d s (boundaryPoint p) 1 0) i)
    ((distanceProduct d p)⁻¹ • M2 d p)
  have hb:=norm_smul_le (extendCovector (omega d s (boundaryPoint p) 2 1) i) T
  have hc:=norm_smul_le (extendCovector (omega d s (boundaryPoint p) 0 2) i)
    ((distanceProduct d p)⁻¹ • M1 d p)
  have ha':=ha.trans (mul_le_mul (hw 1 0 i) h2 (norm_nonneg _) (norm_nonneg _))
  have hb':=hb.trans (mul_le_mul (hw 2 1 i) hT (norm_nonneg _) (norm_nonneg _))
  have hc':=hc.trans (mul_le_mul (hw 0 2 i) h1 (norm_nonneg _) (norm_nonneg _))
  calc
    _≤_ := norm_add_le _ _
    _≤_ := add_le_add (norm_add_le _ _) le_rfl
    _≤3*‖omega d s (boundaryPoint p)‖ := by linarith

theorem higgs_norm_bound (d:Data) (s:Amplitude) (p:Point) :
    ‖(collar d s).2 p-(staticBackground d).2 p‖≤
      3*‖theta d s (boundaryPoint p)-theta d 0 (boundaryPoint p)‖*
        ‖(staticBackground d).2 p‖ := by
  let q:=boundaryPoint p
  let R:=‖theta d s q-theta d 0 q‖
  have hR:0≤R:=norm_nonneg _
  have ht (a:Fin 3) (i:Fin 4):
      ‖extendCovector (fun j=>theta d s q a j-theta d 0 q a j) i‖≤R :=
    (norm_le_pi_norm _ i).trans ((norm_extend _).trans (norm_le_pi_norm (theta d s q-theta d 0 q) a))
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  change ‖(collar d s).2 p i-(staticBackground d).2 p i‖≤_
  rw [higgs_difference]
  calc
    _≤∑a:Fin 3,‖extendCovector (fun j=>theta d s q a j-theta d 0 q a j) i •
        (staticBackground d).2 p a.castSucc‖ := norm_sum_le _ _
    _≤∑_:Fin 3,R*‖(staticBackground d).2 p‖ := by
      apply Finset.sum_le_sum
      intro a _
      exact (norm_smul_le _ _).trans
        (mul_le_mul (ht a i) (norm_le_pi_norm _ a.castSucc) (norm_nonneg _) hR)
    _=_ := by simp [R,q]; ring

/-- The singular static values occur only through their height-scaled norm. -/
theorem scaled_collar_bound (d:Data) (s:Amplitude) (p:Point) (hp:p∈halfSpace) :
    ‖p 3 • (correctionValue (collar d s) p-correctionValue (staticBackground d) p)‖≤
      3*(p 3)*‖omega d s (boundaryPoint p)‖+
      3*‖theta d s (boundaryPoint p)-theta d 0 (boundaryPoint p)‖*
        ‖p 3 • correctionValue (staticBackground d) p‖ := by
  have hy:0≤p 3:=hp.le
  have hA:=connection_norm_bound d s p hp
  have hP:=higgs_norm_bound d s p
  have hnorm:‖p 3‖=p 3:=Real.norm_of_nonneg hy
  apply norm_prod_le_iff.mpr
  constructor
  · change ‖p 3 • ((collar d s).1 p-(staticBackground d).1 p)‖≤_
    rw [norm_smul,hnorm]
    calc
      _≤p 3*(3*‖omega d s (boundaryPoint p)‖):=mul_le_mul_of_nonneg_left hA hy
      _≤_ := by nlinarith [norm_nonneg (theta d s (boundaryPoint p)-theta d 0 (boundaryPoint p)),
        norm_nonneg (p 3 • correctionValue (staticBackground d) p)]
  · change ‖p 3 • ((collar d s).2 p-(staticBackground d).2 p)‖≤_
    rw [norm_smul,hnorm]
    have hb:‖p 3 • (staticBackground d).2 p‖≤‖p 3 • correctionValue (staticBackground d) p‖ :=
      norm_snd_le (p 3 • correctionValue (staticBackground d) p)
    rw [norm_smul,hnorm] at hb
    calc
      _≤p 3*(3*‖theta d s (boundaryPoint p)-theta d 0 (boundaryPoint p)‖*
          ‖(staticBackground d).2 p‖):=mul_le_mul_of_nonneg_left hP hy
      _≤_ := by nlinarith [norm_nonneg (theta d s (boundaryPoint p)-theta d 0 (boundaryPoint p)),
        norm_nonneg (omega d s (boundaryPoint p))]

end KWA1CollarComparison
