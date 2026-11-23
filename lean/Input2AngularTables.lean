import Input2LiteralCompletion1653
import Input2B4ShiftEntries601

set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix InnerProductSpace
namespace Input2AngularForm

abbrev F := EuclideanSpace ℂ (Fin 4)
abbrev M := Matrix (Fin 4) (Fin 4) ℝ

noncomputable def tabA (_k _b r _s : ℝ) : M :=
  (!![0, 0, -r, 0;
      0, 0, 0, -r;
      r, 0, 0, 0;
      0, r, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ)

noncomputable def tabV (k b r s : ℝ) : M :=
  (!![-k-1, s*r, (k-1)*b/r-r/b, s*r^2/b;
      s*r, -k, s*r^2/b, k*b/r;
      (k-2)*b/r-r/b, s*r^2/b, k, -s*r;
      s*r^2/b, (k-1)*b/r, -s*r, k-1] : Matrix (Fin 4) (Fin 4) ℝ)

noncomputable def tabS (_k _b r _s : ℝ) : M :=
  (!![r, 0, 0, 0;
      0, r, 0, 0;
      0, 0, r, 0;
      0, 0, 0, r] : Matrix (Fin 4) (Fin 4) ℝ)

noncomputable def tabW (_k b r _s : ℝ) : M :=
  (!![-r/(2*b), 0, -1/2, 0;
      0, -r/(2*b), 0, -1/2;
      1/2, 0, -r/(2*b), 0;
      0, 1/2, 0, -r/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ)

noncomputable def tabQ (k b r s : ℝ) : M :=
  (!![(k-2)*b-r^2/(2*b), s*r^3/b, r*(k+1/2), -s*r^2;
      s*r^3/b, (k-1)*b+r^2/(2*b), -s*r^2, r*(k-1/2);
      r*(k+1/2), -s*r^2, -(k-1)*b+3*r^2/(2*b), -s*r^3/b;
      -s*r^2, r*(k-1/2), -s*r^3/b, -k*b+r^2/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ)

private noncomputable def shifted (a00 a01 a02 a03 a11 a12 a13 a22 a23 a33 c : ℝ) : M :=
  !![a00+c, a01, a02, a03;
      a01, a11+c, a12, a13;
      a02, a12, a22+c, a23;
      a03, a13, a23, a33+c]

set_option maxHeartbeats 700000 in
private theorem shift_generic (a00 a01 a02 a03 a11 a12 a13 a22 a23 a33 : ℝ) (i j : Fin 4) :
    shifted a00 a01 a02 a03 a11 a12 a13 a22 a23 a33 (3/4) i j = shifted a00 a01 a02 a03 a11 a12 a13 a22 a23 a33 (3/16) i j + (if i=j then 9/16 else 0) := by
  fin_cases i <;> fin_cases j <;> norm_num [shifted, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three] <;> ring

noncomputable def tabP (k b r s : ℝ) : M :=
  shifted (-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)) (-s*r) (-(2*b^2*k-b^2-2)/(2*b*r)) (-s*r^2/b) (-(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)) (-s*(b^2+1)/b) (-b*(2*k-1)/(2*r)) (-(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)) (-s*r*(b^2+2)/b^2) ((4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)) (3/4)

noncomputable def tabQp (k b r s : ℝ) : M :=
  (!![k-3/2+1/(2*b^2), -s*r*(2*b^2+1)/b^2, -(b/r)*(k+1/2), 2*s*b;
      -s*r*(2*b^2+1)/b^2, k-3/2-1/(2*b^2), 2*s*b, -(b/r)*(k-1/2);
      -(b/r)*(k+1/2), 2*s*b, -k-1/2-3/(2*b^2), s*r*(2*b^2+1)/b^2;
      2*s*b, -(b/r)*(k-1/2), s*r*(2*b^2+1)/b^2, -k-1/2-1/(2*b^2)] : Matrix (Fin 4) (Fin 4) ℝ)

noncomputable def tabB (k b r s : ℝ) : M :=
  shifted (-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)) (-s*r) (-(2*b^2*k-b^2-2)/(2*b*r)) (-s*r^2/b) (-(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)) (-s*(b^2+1)/b) (-b*(2*k-1)/(2*r)) (-(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)) (-s*r*(b^2+2)/b^2) ((4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)) (3/16)

noncomputable def act (M : M) (z : F) : F :=
  (WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun i => ∑ j : Fin 4, (M i j : ℂ) * z j)

theorem completion (k b r s : ℝ) (hb : 0<b) (hr : 0<r)
    (hr2 : r^2=1-b^2) (hs : s^2=2) (x y : F) :
    ‖act (tabA k b r s) y + act (tabV k b r s) x‖^2 =
      ‖act (tabS k b r s) y + act (tabW k b r s) x‖^2 +
      (⟪x,act (tabP k b r s) x⟫_ℂ).re +
      2*(⟪y,act (tabQ k b r s) x⟫_ℂ).re + (⟪x,act (tabQp k b r s) x⟫_ℂ).re :=
  Input2LiteralCompletion1653.literal_completion k b r s hb hr hr2 hs _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl x y

theorem shift_entry (k b r s : ℝ) (i j : Fin 4) :
    tabP k b r s i j = tabB k b r s i j + (if i = j then 9/16 else 0) :=
  shift_generic _ _ _ _ _ _ _ _ _ _ i j

end Input2AngularForm
