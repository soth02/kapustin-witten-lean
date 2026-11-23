import Calculus531
set_option autoImplicit false
namespace KWGT231Repair531
open KWGT231BarB KWGT231Repair529

theorem slice_regular {h : (Fin 4 → ℝ) → ℝ} {p : Fin 4 → ℝ} {R : ℝ}
    (j : Fin 3) (hR : 0 < R)
    (hreg : ContDiffOn ℝ 2 h {q | KWHGradGT313.sdist2 p q < (3*R/2)^2}) :
    ContDiffOn ℝ 2 (fun y => h (slicePoint p j y)) (HalfBall R) ∧
    ContDiffOn ℝ 2 (fun y => h (slicePoint p j (reflect y))) (HalfBall R) := by
  constructor
  · apply hreg.comp (slice_contDiff p j).contDiffOn
    intro x hx
    change KWHGradGT313.sdist2 p (slicePoint p j x) < _
    rw [sdist2_slice]
    have hb : x 0^2+x 1^2+x 2^2 < R^2 := hx.1
    nlinarith [sq_pos_of_pos hR]
  · apply hreg.comp ((slice_contDiff p j).comp reflect_contDiff).contDiffOn
    intro x hx
    change KWHGradGT313.sdist2 p (slicePoint p j (reflect x)) < _
    rw [sdist2_slice, reflect_sq]
    have hb : x 0^2+x 1^2+x 2^2 < R^2 := hx.1
    nlinarith [sq_pos_of_pos hR]

theorem claplace_phi {h : (Fin 4 → ℝ) → ℝ} {p : Fin 4 → ℝ} {R : ℝ}
    (j : Fin 3) (hR : 0 < R)
    (hreg : ContDiffOn ℝ 2 h {q | KWHGradGT313.sdist2 p q < (3*R/2)^2})
    {x : Fin 3 → ℝ} (hx : x ∈ HalfBall R) :
    claplace (phi h p j) x =
      (KWHGradGT313.lap h (slicePoint p j x) -
       KWHGradGT313.lap h (slicePoint p j (reflect x)))/2 := by
  obtain ⟨hs, hr⟩ := slice_regular j hR hreg
  have he : phi h p j = (fun y => (1/2 : ℝ) *
      (h (slicePoint p j y) + (-1) * h (slicePoint p j (reflect y)))) := by
    funext y; unfold phi; ring
  rw [he, claplace_smul]
  rw [show (fun y => h (slicePoint p j y) + (-1) * h (slicePoint p j (reflect y))) =
    (fun y => h (slicePoint p j y)) + (fun y => (-1) * h (slicePoint p j (reflect y))) from rfl]
  rw [claplace_add hs (contDiffOn_const.mul hr) hx, claplace_smul,
    claplace_slice, claplace_slice_reflect]
  ring

theorem comparison_laplacian {h : (Fin 4 → ℝ) → ℝ} {p : Fin 4 → ℝ}
    {R : ℝ} (M0 M2 e : ℝ) (j : Fin 3) (hR : 0 < R)
    (hreg : ContDiffOn ℝ 2 h {q | KWHGradGT313.sdist2 p q < (3*R/2)^2})
    {x : Fin 3 → ℝ} (hx : x ∈ HalfBall R) :
    claplace (fun y => psi R M0 M2 y + e * phi h p j y) x =
      -M2 + e * ((KWHGradGT313.lap h (slicePoint p j x) -
       KWHGradGT313.lap h (slicePoint p j (reflect x)))/2) := by
  obtain ⟨hs, hr⟩ := slice_regular j hR hreg
  have hf : ContDiffOn ℝ 2 (phi h p j) (HalfBall R) := (hs.sub hr).div_const 2
  change claplace (psi R M0 M2 + (fun y => e * phi h p j y)) x = _
  rw [claplace_add (psi_contDiff R M0 M2).contDiffOn (contDiffOn_const.mul hf) hx,
    claplace_psi, claplace_smul, claplace_phi j hR hreg hx]

theorem comparison_sign {h : (Fin 4 → ℝ) → ℝ} {p : Fin 4 → ℝ}
    {R : ℝ} (M0 M2 : ℝ) (j : Fin 3) (hR : 0 < R)
    (hreg : ContDiffOn ℝ 2 h {q | KWHGradGT313.sdist2 p q < (3*R/2)^2})
    (hlap : ∀ q, KWHGradGT313.sdist2 p q ≤ R^2 → |KWHGradGT313.lap h q| ≤ M2)
    (e : ℝ) (he : e = 1 ∨ e = -1) {x : Fin 3 → ℝ} (hx : x ∈ HalfBall R) :
    claplace (fun y => psi R M0 M2 y + e * phi h p j y) x ≤ 0 := by
  rw [comparison_laplacian M0 M2 e j hR hreg hx]
  have hp := abs_le.mp (hlap (slicePoint p j x) (by
    rw [sdist2_slice]; exact hx.1.le))
  have hm := abs_le.mp (hlap (slicePoint p j (reflect x)) (by
    rw [sdist2_slice, reflect_sq]; exact hx.1.le))
  rcases he with rfl | rfl <;> nlinarith

theorem laplacianSign : KWGT231Repair529.LaplacianSign := by
  intro h p R M0 M2 hR hreg _hamp hlap j e he x hx
  exact comparison_sign M0 M2 j hR hreg hlap e he hx

theorem gt231_of_minPrinciple (hMP : KWGT231BarB.HalfBallMinPrinciple) :
    KWHGradGT313.GT231 :=
  KWGT231Repair529.gt231_of_minPrinciple_laplacianSign hMP laplacianSign
end KWGT231Repair531
