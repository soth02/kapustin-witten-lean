import OrdinaryLeadingCancellation
import Mathlib.Tactic.Abel

/-! Insert the actual full connection jet in the unrestricted slot of the
leading cancellation. The remainder then needs no derivative of a or B. -/
noncomputable section
namespace KWSharedConnectionJetExpansion
open KWStaticKWAlgebra KWTargetFermiResidual KWOrdinaryLeadingCancellation

def connectionIncrement (C : Structure) (B a : Fields) (i j : Fin 4) : Vec :=
  bracket (B i) (a j)+bracket (a i) (B j)+bracket (a i) (a j)-
    ∑k : Fin 4,C i j k • a k

def higgsIncrement (n b : Fields) (i j : Fin 4) : Vec :=
  bracket (n i) (b j)+bracket (b i) (n j)+bracket (b i) (b j)

def exteriorIncrement (C : Structure) (B n a b : Fields) (db : Jets)
    (i j : Fin 4) : Vec :=
  db i j-db j i+bracket (B i) (b j)-bracket (B j) (b i)+
    bracket (a i) (n j)-bracket (a j) (n i)+
    bracket (a i) (b j)-bracket (a j) (b i)-∑k : Fin 4,C i j k • b k

def rowIncrement (C : Structure) (B n a b : Fields) (db : Jets)
    (i j : Fin 4) : Vec :=
  connectionIncrement C B a i j-higgsIncrement n b i j+
    hodge (exteriorIncrement C B n a b db) i j

def divergenceIncrement (div : Fin 4 → ℝ) (B n a b : Fields) (db : Jets) : Vec :=
  -(∑i : Fin 4, (db i i+bracket (B i) (b i)+bracket (a i) (n i)+
      bracket (a i) (b i)+div i • b i))

def sourceIncrement (C : Structure) (div : Fin 4 → ℝ)
    (B n a b : Fields) (db : Jets) : Fin 7 → Vec :=
  ![rowIncrement C B n a b db 0 1,rowIncrement C B n a b db 0 2,
    rowIncrement C B n a b db 0 3,rowIncrement C B n a b db 1 2,
    rowIncrement C B n a b db 1 3,rowIncrement C B n a b db 2 3,
    divergenceIncrement div B n a b db]

private theorem bracket_add_left (a b c : Vec) :
    bracket (a+b) c=bracket a c+bracket b c := by
  ext k
  fin_cases k <;> simp [bracket] <;> ring

private theorem bracket_add_right (a b c : Vec) :
    bracket a (b+c)=bracket a b+bracket a c := by
  ext k
  fin_cases k <;> simp [bracket] <;> ring

private theorem hodge_add (F G : Jets) :
    hodge (F+G)=hodge F+hodge G := by
  ext i j k
  fin_cases i <;> fin_cases j <;> simp [hodge] <;> ring

private theorem curvature_increment (C : Structure) (B a : Fields) (dA : Jets)
    (i j : Fin 4) :
    frameCurvature C (B+a) dA i j=
      frameCurvature C B dA i j+connectionIncrement C B a i j := by
  simp only [frameCurvature,curvature,connectionIncrement,Pi.add_apply,
    bracket_add_left,bracket_add_right,smul_add,Finset.sum_add_distrib]
  abel

private theorem exterior_increment (C : Structure) (B n a b : Fields) (dn db : Jets) :
    frameExterior C (B+a) (n+b) (dn+db)=
      frameExterior C B n dn+exteriorIncrement C B n a b db := by
  ext i j k
  simp only [frameExterior,KWStaticKWAlgebra.exterior,exteriorIncrement,Pi.add_apply,
    bracket_add_left,bracket_add_right,smul_add,Finset.sum_add_distrib,Pi.sub_apply,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  abel

private theorem row_increment (C : Structure) (B n a b : Fields) (dA dn db : Jets)
    (i j : Fin 4) :
    frameKWRow C (B+a) (n+b) dA (dn+db) i j=
      frameKWRow C B n dA dn i j+rowIncrement C B n a b db i j := by
  simp only [frameKWRow,rowIncrement,higgsIncrement,curvature_increment,
    exterior_increment,hodge_add,Pi.add_apply,bracket_add_left,bracket_add_right]
  abel

private theorem divergence_increment (div : Fin 4 → ℝ) (B n a b : Fields)
    (dn db : Jets) :
    frameCodivergence div (B+a) (n+b) (dn+db)=
      frameCodivergence div B n dn+divergenceIncrement div B n a b db := by
  ext k
  simp [frameCodivergence,codivergence,divergenceIncrement,Pi.add_apply,
    bracket_add_left,bracket_add_right,smul_add,Fin.sum_univ_succ,
    Matrix.vecHead,Matrix.vecTail,Fin.sum_univ_zero,add_zero]
  abel

theorem shared_jet_expansion (C : Structure) (div : Fin 4 → ℝ)
    (B n a b : Fields) (dA dn db : Jets) :
    frameSource C div (B+a) (n+b) dA (dn+db)=
      frameSource C div B n dA dn+sourceIncrement C div B n a b db := by
  ext row k
  fin_cases row <;> simp [frameSource,sourceIncrement,row_increment,divergence_increment]

/-- The supplied jet dA may now be the actual full connection derivative.
No differentiation of the auxiliary leading connection is required. -/
theorem leading_shared_jet (k : Fin 3 → Vec) (xi : Vec) (c s y : ℝ)
    (hc : c^2+s^2=1) (hy : y≠0) (a b : Fields) (dA db : Jets) :
    frameSource (frameStructure k) (divergences k)
      (leadingA k xi c s+a) (leadingPhi c s y+b) dA
      (leadingDPhi xi c s y+db)=
      frameSource (frameStructure k) (divergences k) (leadingA k xi c s) 0 dA 0+
      sourceIncrement (frameStructure k) (divergences k)
        (leadingA k xi c s) (leadingPhi c s y) a b db := by
  rw [shared_jet_expansion,leading_poles_cancel k xi c s y hc hy]

end KWSharedConnectionJetExpansion
