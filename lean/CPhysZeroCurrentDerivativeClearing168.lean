import CPhysZeroRationalCoefficientBridge163
import CPhysCurrentCoefficientDerivative146
set_option autoImplicit false
open scoped Matrix
noncomputable section
namespace CPhysZeroCurrentDerivativeClearing168
open KWCPhys363

noncomputable def rho (t : ℝ) := 1 + t ^ 2
noncomputable def beta (t : ℝ) := 1 - t ^ 2
noncomputable def kap (t : ℝ) := 3 * t ^ 4 + 10 * t ^ 2 + 3
noncomputable def kapp (t : ℝ) := 12 * t ^ 3 + 20 * t
noncomputable def H (t : ℝ) := 2 * t / rho t
noncomputable def Vxy : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf
noncomputable def VT : Mat24 := kr Kmat2 adT
noncomputable def Pf (t : ℝ) : Mat24 := (2*t) • Y - beta t • (X*Y)
noncomputable def Ppf (t : ℝ) : Mat24 := 2 • Y + (2*t) • (X*Y)
noncomputable def Ff (t : ℝ) : Mat24 := kap t • G - (6 * beta t ^ 2) • L
noncomputable def Fpf (t : ℝ) : Mat24 := kapp t • G + (24*t*beta t) • L
noncomputable def Jf (t : ℝ) : Mat24 := (2*t) • (1 : Mat24) - beta t • X
noncomputable def Jpf (t : ℝ) : Mat24 := 2 • (1 : Mat24) + (2*t) • X
noncomputable def Tf (t : ℝ) : Mat24 := beta t ^ 2 • Vxy + (rho t ^ 2 + 12*t^2) • VT
noncomputable def Tpf (t : ℝ) : Mat24 := (-4*t*beta t) • Vxy + (4*t*rho t+24*t) • VT
noncomputable def numerator (t : ℝ) : Mat24 :=
  (2*t) • (Pf t * Ff t) + (3*beta t) • (Jf t * Tf t) -
    (t*beta t*kap t) • (1 : Mat24)
noncomputable def numeratorp (t : ℝ) : Mat24 :=
  2 • (Pf t * Ff t) + (2*t) • (Ppf t * Ff t + Pf t * Fpf t) -
    (6*t) • (Jf t * Tf t) + (3*beta t) • (Jpf t * Tf t + Jf t * Tpf t) -
    (beta t*kap t - 2*t^2*kap t + t*beta t*kapp t) • (1 : Mat24)
noncomputable def den (t : ℝ) := 2*t*rho t*kap t
noncomputable def denp (t : ℝ) := (2+6*t^2)*kap t + 2*t*rho t*kapp t
noncomputable def current (h : ℝ) : Mat24 := s h • (X * CPhysOutputHermitianSymmetries134.R h)

theorem entry_mul_hasDerivAt (A B : ℝ → Mat24) (Ap Bp : Mat24) (t : ℝ)
    (dA : ∀ i j, HasDerivAt (fun u => A u i j) (Ap i j) t)
    (dB : ∀ i j, HasDerivAt (fun u => B u i j) (Bp i j) t) (i j : Fin 24) :
    HasDerivAt (fun u => (A u * B u) i j) ((Ap * B t + A t * Bp) i j) t := by
  simpa only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib] using
    (HasDerivAt.sum (u := Finset.univ) (fun k _ => (dA i k).mul (dB k j)))

theorem scalar_derivatives (t : ℝ) :
    HasDerivAt rho (2*t) t ∧ HasDerivAt beta (-2*t) t ∧
    HasDerivAt kap (kapp t) t ∧ HasDerivAt den (denp t) t := by
  have dr : HasDerivAt rho (2*t) t := by
    convert ((hasDerivAt_id t).pow 2).const_add 1 using 1 <;> simp [rho] <;> ring
  have db : HasDerivAt beta (-2*t) t := by
    convert ((hasDerivAt_id t).pow 2).const_sub 1 using 1 <;> simp [beta] <;> ring
  have dk : HasDerivAt kap (kapp t) t := by
    convert ((((hasDerivAt_id t).pow 4).const_mul 3).add
      (((hasDerivAt_id t).pow 2).const_mul 10)).add_const 3 using 1 <;>
      simp [kap, kapp] <;> ring
  refine ⟨dr, db, dk, ?_⟩
  convert (((hasDerivAt_id t).const_mul 2).mul dr).mul dk using 1 <;>
    simp only [den, denp, rho, id_eq] <;> ring

theorem numerator_hasDerivAt (t : ℝ) (i j : Fin 24) :
    HasDerivAt (fun u => numerator u i j) (numeratorp t i j) t := by
  obtain ⟨dr, db, dk, _⟩ := scalar_derivatives t
  have dt := (hasDerivAt_id t).const_mul 2
  have dP : ∀ i j, HasDerivAt (fun u => Pf u i j) (Ppf t i j) t := by
    intro i j
    convert (dt.mul_const (Y i j)).sub (db.mul_const ((X*Y) i j)) using 1 <;>
      simp only [Pf, Ppf, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        two_smul, Pi.add_apply, smul_eq_mul, id_eq] <;> ring
  have dF : ∀ i j, HasDerivAt (fun u => Ff u i j) (Fpf t i j) t := by
    intro i j
    convert (dk.mul_const (G i j)).sub (((db.pow 2).const_mul 6).mul_const (L i j)) using 1 <;>
      simp only [Ff, Fpf, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply,
        smul_eq_mul, id_eq] <;> ring
  have dJ : ∀ i j, HasDerivAt (fun u => Jf u i j) (Jpf t i j) t := by
    intro i j
    convert (dt.mul_const ((1 : Mat24) i j)).sub (db.mul_const (X i j)) using 1 <;>
      simp only [Jf, Jpf, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        two_smul, Pi.add_apply, smul_eq_mul, id_eq] <;> ring
  have dT : ∀ i j, HasDerivAt (fun u => Tf u i j) (Tpf t i j) t := by
    intro i j
    convert ((db.pow 2).mul_const (Vxy i j)).add
      (((dr.pow 2).add (((hasDerivAt_id t).pow 2).const_mul 12)).mul_const (VT i j)) using 1 <;>
      simp only [Tf, Tpf, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, id_eq] <;> ring
  have dPF := entry_mul_hasDerivAt Pf Ff (Ppf t) (Fpf t) t dP dF i j
  have dJT := entry_mul_hasDerivAt Jf Tf (Jpf t) (Tpf t) t dJ dT i j
  have dshift := (((hasDerivAt_id t).mul db).mul dk).mul_const ((1 : Mat24) i j)
  convert ((dt.mul dPF).add ((db.const_mul 3).mul dJT)).sub dshift using 1 <;>
    simp only [numerator, numeratorp, Matrix.smul_apply, Matrix.add_apply,
      Matrix.sub_apply, two_smul, Pi.add_apply, smul_eq_mul, id_eq] <;> ring

theorem W_hasDerivAt (t : ℝ) (i j : Fin 24) :
    HasDerivAt (fun u => (X * numerator u) i j) ((X * numeratorp t) i j) t := by
  simpa only [Matrix.mul_apply] using
    (HasDerivAt.sum (u := Finset.univ) (fun k _ =>
      (numerator_hasDerivAt t k j).const_mul (X i k)))

theorem real_current_differentiable (h : ℝ) (h0 : 0 < h) (h1 : h < 1) (i j : Fin 24) :
    DifferentiableAt ℝ (fun u => current u i j) h := by
  have hd := CPhysCurrentCoefficientDerivative146.literal_current_entry_hasDerivAt 0 h h0 h1 i j
  dsimp only at hd
  have he := Complex.reCLM.differentiableAt.comp h hd.differentiableAt
  simpa [Function.comp_def, Complex.reCLM_apply, current,
    CPhysOutputHermitianSymmetries134.R, CPhysOutputHermitianSymmetries134.B,
    CPhysOutputHermitianSymmetries134.F, CPhysOutputHermitianSymmetries134.Pm,
    Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using he

theorem clearing (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (8*t^2*beta t*kap t^2) • (fun i j => deriv (fun u => current u i j) (H t)) =
      den t • (X * numeratorp t) - denp t • (X * numerator t) := by
  have hc := CPhysHalfAngleChart144.half_angle_chart t ht0 ht1
  dsimp only at hc
  have dh := (CPhysHalfAngleChart144.half_angle_hasDerivAt t ht0 ht1).1
  have dh' : HasDerivAt H (2*beta t/rho t^2) t := dh
  have dd := (scalar_derivatives t).2.2.2
  have hv : den t • current (H t) = X * numerator t :=
    (CPhysZeroRationalCoefficientBridge163.literal_R_K_half_angle t ht0 ht1).2
  ext i j
  have dK := (real_current_differentiable (H t) hc.1 hc.2.1 i j).hasDerivAt
  have dprod := dd.mul (dK.comp t dh')
  have dprod' : HasDerivAt (fun u => (X * numerator u) i j)
      (denp t * current (H t) i j + den t *
        (deriv (fun u => current u i j) (H t) * (2*beta t/rho t^2))) t := by
    apply dprod.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Set.Ioo (0 : ℝ) 1 from ⟨ht0, ht1⟩)] with u hu
    exact (congrArg (fun A : Mat24 => A i j)
      (CPhysZeroRationalCoefficientBridge163.literal_R_K_half_angle u hu.1 hu.2).2).symm
  have du := dprod'.unique (W_hasDerivAt t i j)
  have hv' := congrArg (fun A : Mat24 => A i j) hv
  change den t * current (H t) i j = (X * numerator t) i j at hv'
  have hr : rho t ≠ 0 := by unfold rho; positivity
  have scale : den t ^ 2 * (2*beta t/rho t^2) = 8*t^2*beta t*kap t^2 := by
    unfold den
    field_simp
    <;> ring
  change (8*t^2*beta t*kap t^2) * deriv (fun u => current u i j) (H t) =
    den t * (X * numeratorp t) i j - denp t * (X * numerator t) i j
  rw [← scale, ← hv']
  linear_combination den t * du

theorem literal_K_derivative_half_angle
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    let ρ : ℝ := 1 + t ^ 2;
    let β : ℝ := 1 - t ^ 2;
    let k : ℝ := 3 * t ^ 4 + 10 * t ^ 2 + 3;
    let kp : ℝ := 12 * t ^ 3 + 20 * t;
    let h : ℝ := 2 * t / ρ;
    let Vxy : Mat24 := kr Kmat0 adXf + kr Kmat1 adYf;
    let VT : Mat24 := kr Kmat2 adT;
    let P : Mat24 := (2 * t) • Y - β • (X * Y);
    let Pp : Mat24 := 2 • Y + (2 * t) • (X * Y);
    let F : Mat24 := k • G - (6 * β ^ 2) • L;
    let Fp : Mat24 := kp • G + (24 * t * β) • L;
    let J : Mat24 := (2 * t) • (1 : Mat24) - β • X;
    let Jp : Mat24 := 2 • (1 : Mat24) + (2 * t) • X;
    let T : Mat24 := β ^ 2 • Vxy + (ρ ^ 2 + 12 * t ^ 2) • VT;
    let Tp : Mat24 := (-4 * t * β) • Vxy + (4 * t * ρ + 24 * t) • VT;
    let Rt : Mat24 := (2 * t) • (P * F) + (3 * β) • (J * T) -
      (t * β * k) • (1 : Mat24);
    let Rtp : Mat24 := 2 • (P * F) + (2 * t) • (Pp * F + P * Fp) -
      (6 * t) • (J * T) + (3 * β) • (Jp * T + J * Tp) -
      (β * k - 2 * t ^ 2 * k + t * β * kp) • (1 : Mat24);
    let Wt : Mat24 := X * Rt;
    let Wtp : Mat24 := X * Rtp;
    let d : ℝ := 2 * t * ρ * k;
    let dp : ℝ := (2 + 6 * t ^ 2) * k + 2 * t * ρ * kp;
    let Kp : Mat24 := fun i j => deriv (fun u : ℝ =>
      (s u • (X * CPhysOutputHermitianSymmetries134.R u)) i j) h;
    (8 * t ^ 2 * β * k ^ 2) • Kp =
      @Sub.sub Mat24 inferInstance (d • Wtp) (dp • Wt) := by
  exact clearing t ht0 ht1

end CPhysZeroCurrentDerivativeClearing168
