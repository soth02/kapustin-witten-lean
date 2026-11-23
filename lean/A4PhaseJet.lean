import A4PhaseGauge

noncomputable section
set_option maxHeartbeats 0
namespace KWA4PhaseJet
open KWSU2Coordinates KWA4Quaternion KWA4QuaternionCurve KWA4PhaseGauge

def rotation (c s : ℝ) (v : Vec) : Vec :=
  ![v 0,c*v 1-s*v 2,s*v 1+c*v 2]

theorem rotation_dot (c s : ℝ) (h : c^2+s^2=1) (v w : Vec) :
    dot (rotation c s v) (rotation c s w)=dot v w := by
  simp [rotation,dot]
  linear_combination (v 1*w 1+v 2*w 2)*h

theorem rotation_bracket (c s : ℝ) (h : c^2+s^2=1) (v w : Vec) :
    bracket (rotation c s v) (rotation c s w)=rotation c s (bracket v w) := by
  ext i
  fin_cases i <;> simp [rotation,bracket]
  · linear_combination (v 1*w 2-v 2*w 1)*h
  all_goals ring

theorem bodyRate_rotation (c s : ℝ) (h : c^2+s^2=1) (a da : ℝ) (v dv : Vec) :
    bodyRate a (rotation c s v) da (rotation c s dv)=rotation c s (bodyRate a v da dv) := by
  unfold bodyRate
  rw [rotation_bracket c s h]
  ext i
  fin_cases i <;> simp [rotation] <;> ring

/-- Right logarithmic derivative of the inverse spin, at a genuine tangent
jet. This detects the inhomogeneous gauge sign independently of norms. -/
theorem inverse_spin_jet (a da : ℝ) (w dw : Vec) (ht : a*da+dot w dw=0) :
    -(spin da (-dw)*(spin a (-w)).conjTranspose)=matrix (bodyRate a w da dw) := by
  rw [spin_conjTranspose,neg_neg]
  have hc : ((a*da+dot w dw : ℝ) : ℂ)=0 := by exact_mod_cast ht
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin,matrix,bodyRate,dot,bracket,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.vecHead,Matrix.vecTail,Pi.smul_apply] at * <;>
    ring_nf at * <;> simp [Complex.I_sq] at * <;>
    solve | ring | linear_combination hc | linear_combination -hc

theorem gauge_vector_identity (a da xi : ℝ) (w dw : Vec)
    (hu : a^2+dot w w=1) :
    action a (-w) ((-xi) • axis)+bodyRate a w da (dw+xi • bracket axis w)=
      bodyRate a w da dw-xi • axis := by
  ext i
  fin_cases i <;> simp [action,bodyRate,axis,dot,bracket,Matrix.vecHead,Matrix.vecTail,Pi.smul_apply] at *
  all_goals solve | ring | linear_combination -xi*hu

/-- Single-valued phase gauge law at an exact first jet. The unit-circle
coordinates c,s and their phase rate xi replace every half-angle choice. -/
theorem phase_free_gauge_jet (c s a da xi : ℝ) (v dv : Vec)
    (hcircle : c^2+s^2=1) (hu : a^2+dot v v=1) (ht : a*da+dot v dv=0) :
    let w := rotation c s v
    let dw := rotation c s dv+xi • bracket axis w
    let k := spin a (-w)
    k*matrix ((-xi) • axis)*k.conjTranspose-spin da (-dw)*k.conjTranspose =
      matrix (rotation c s (bodyRate a v da dv)-xi • axis) := by
  dsimp only
  have hunit : a^2+dot (rotation c s v) (rotation c s v)=1 := by
    rw [rotation_dot c s hcircle]; exact hu
  have htan : a*da+dot (rotation c s v)
      (rotation c s dv+xi • bracket axis (rotation c s v))=0 := by
    have he : dot (rotation c s v)
        (rotation c s dv+xi • bracket axis (rotation c s v))=
        dot (rotation c s v) (rotation c s dv) := by
      simp [dot,axis,bracket]; ring
    rw [he,rotation_dot c s hcircle]; exact ht
  rw [spin_conjugation,sub_eq_add_neg,inverse_spin_jet _ _ _ _ htan,←matrix_add]
  rw [gauge_vector_identity _ _ _ _ _ hunit,bodyRate_rotation c s hcircle]

end KWA4PhaseJet
