import Input3EulerCorrection
open GmOffDiagSym159 Input3CollarBlocks Input3EulerColumns Input3EulerCorrection
set_option autoImplicit false
noncomputable section
namespace Input3EulerBounds

theorem d_bound (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) : |d p q a|≤4 := by
  rcases ha with rfl|rfl <;> cases p <;> cases q <;> norm_num [d,sig]

private theorem d_zero (p q : Bool) (a : ℕ) (t : ℝ) :
    d p q a*(t^a*(if p=false ∧ q=true then -1 else 0))=0 := by
  cases p <;> cases q <;> simp [d,sig]

noncomputable def D := 44+4*Input3LowOuter.C*Real.exp 1
theorem Dpos : 0<D := by dsimp [D]; have := Input3LowOuter.Cpos; positivity

theorem value (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) (x z L : ℝ)
    (hz : 0<z) (hzx : 2*z≤x) (hx4 : x≤4) (hl : 1≤L) :
    |F p q a x z L|≤11*P x z L ∧ |d p q a*F p q a x z L|≤D*(L*x)*P x z L := by
  let U := L*x
  let t := z/x
  let W := P x z L
  have hx : 0<x := by linarith
  have hL : 0<L := by linarith
  have hu : 0<U := mul_pos hL hx
  have ht : 0≤t := (div_pos hz hx).le
  have hw : 0≤W := by change 0≤t*(1+U)^2*Real.exp (-U/4); positivity
  have hC := Input3LowOuter.Cpos
  have hb : |F p q a x z L|≤11*W := by
    apply (Input3UniformCollarBlocks.scalar p q a ha x z L hz hzx hx4 hl).trans
    change 11*t*(1+U)^2*Real.exp (-U/2)≤11*(t*(1+U)^2*Real.exp (-U/4))
    have he : Real.exp (-U/2) ≤ Real.exp (-U/4) := Real.exp_le_exp.2 (by linarith)
    nlinarith only [mul_le_mul_of_nonneg_left he (by positivity : 0≤11*t*(1+U)^2)]
  refine ⟨hb,?_⟩
  by_cases hu1 : U≤1
  · let k : ℝ := t^a*(if p=false ∧ q=true then -1 else 0)
    have herr : |F p q a x z L-k|≤Input3LowOuter.C*t*U :=
      Input3LowOuter.residual p q a ha x z L hz (by linarith) hu1 hl
    have heq : d p q a*F p q a x z L=d p q a*(F p q a x z L-k) := by
      rw [mul_sub,d_zero,sub_zero]
    have htW : t≤Real.exp 1*W := by
      have he : 1≤Real.exp 1*Real.exp (-U/4) := by rw [←Real.exp_add]; apply Real.one_le_exp_iff.2; linarith
      have hs : 1≤(1+U)^2 := by nlinarith [sq_nonneg U]
      change t≤Real.exp 1*(t*(1+U)^2*Real.exp (-U/4))
      calc
        t ≤ t*((1+U)^2*(Real.exp 1*Real.exp (-U/4))) := by
          apply le_mul_of_one_le_right ht
          simpa using mul_le_mul hs he (by norm_num : (0:ℝ)≤1) (by positivity)
        _ = _ := by ring
    rw [heq,abs_mul]
    refine (mul_le_mul (d_bound p q a ha) herr (abs_nonneg _) (by norm_num : (0:ℝ)≤4)).trans ?_
    change _ ≤ D*U*W
    dsimp only [D]
    nlinarith only [mul_le_mul_of_nonneg_right htW (mul_nonneg hC.le hu.le),mul_nonneg hu.le hw]
  · have hq := mul_le_mul (d_bound p q a ha) hb (abs_nonneg _) (by norm_num : (0:ℝ)≤4)
    rw [abs_mul]
    change _ ≤ D*U*W
    dsimp only [D]
    have hW := mul_le_mul_of_nonneg_right (le_of_not_ge hu1) hw
    nlinarith only [hq,hW,mul_nonneg (mul_nonneg hC.le (Real.exp_pos 1).le) (mul_nonneg hu.le hw)]

theorem scaled :
    ∃ C : ℝ, 0<C ∧ ∀ (p q : Bool) (a : ℕ), (a=1 ∨ a=2) → ∀ x z L : ℝ,
      0<z → 2*z≤x → x≤4 → 1≤L →
      |F1 p q a x z L|≤C*(L*x)*P x z L ∧ |F2 p q a x z L|≤C*(L*x)*(1+L*x)*P x z L := by
  obtain ⟨A,hA,H⟩ := q_bounds
  let E := D+22+A
  let C := 6*E+22+7*A
  have hE : 0<E := by dsimp [E]; have := Dpos; positivity
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro p q a ha x z L hz hzx hx4 hL
  let U := L*x
  let v := L*z
  let W := P x z L
  have hx : 0<x := by linarith
  have hl : 0<L := by linarith
  have hu : 0≤U := (mul_pos hl hx).le
  have hv : 0≤v := (mul_pos hl hz).le
  have hvu : v≤U := mul_le_mul_of_nonneg_left (by linarith) hl.le
  have hw : 0≤W := by dsimp [W,P]; positivity
  have huw := mul_nonneg hu hw
  have hcor (p q : Bool) {Q : ℝ} (hq : |Q|≤A*Real.exp (-7*L)) : |Q*B p q a x z L|≤A*U*W :=
    correction A x z L p q a ha hz hzx hx4 hL hq hA.le
  have h1 := (H a ha L hL).1
  have h2 := (H a ha L hL).2
  have Vb (p q : Bool) := value p q a ha x z L hz hzx hx4 hL
  have hfirst (p q : Bool) : |F1 p q a x z L|≤E*U*W := by
    dsimp only [F1]
    apply (abs_sub _ _).trans
    refine (add_le_add (abs_add_le _ _) (hcor p q h1)).trans ?_
    refine (add_le_add_right (add_le_add (abs_add_le _ _) (le_refl _)) _).trans ?_
    rw [abs_mul (d p q a),abs_mul (L*x),abs_mul (L*z),abs_of_nonneg hu,abs_of_nonneg hv]
    have hxy := (Vb p q).2
    rw [abs_mul] at hxy
    change _ ≤ E*U*W
    dsimp only [E]
    have hx1 := mul_le_mul_of_nonneg_left (Vb (!p) q).1 hu
    have hz1 := mul_le_mul hvu (Vb p (!q)).1 (abs_nonneg _) hu
    change |d p q a| * |F p q a x z L| ≤ D*U*W at hxy
    change U * |F (!p) q a x z L| ≤ U*(11*W) at hx1
    change v * |F p (!q) a x z L| ≤ U*(11*W) at hz1
    change _+U*|F (!p) q a x z L|+v*|F p (!q) a x z L|+A*U*W≤_
    nlinarith only [hxy,hx1,hz1]
  have hCE : E≤C := by dsimp [C]; linarith
  refine ⟨(hfirst p q).trans (by change E*U*W ≤ C*U*W; gcongr),?_⟩
  have hb1 : |q1 a L*B1 p q a x z L|≤4*A*U*W+2*A*U^2*W := by
    rw [B1,mul_add,mul_add]
    have h (c : ℝ) (b : Bool) (b' : Bool) :
        |q1 a L*(c*B b b' a x z L)|≤|c| *(A*U*W) := by
      rw [show q1 a L*(c*B b b' a x z L)=c*(q1 a L*B b b' a x z L) by ring,abs_mul]
      exact mul_le_mul_of_nonneg_left (hcor b b' h1) (abs_nonneg _)
    refine (abs_add_le _ _).trans ((add_le_add_right (abs_add_le _ _) _).trans ?_)
    have hh := mul_le_mul_of_nonneg_right (d_bound p q a ha) (by positivity : 0≤A*U*W)
    have hh' := mul_le_mul_of_nonneg_right hvu (by positivity : 0≤A*U*W)
    have H1 := h (d p q a) p q
    have H2 := h U (!p) q
    have H3 := h v p (!q)
    rw [abs_of_nonneg hu] at H2
    rw [abs_of_nonneg hv] at H3
    nlinarith only [H1,H2,H3,hh,hh']
  have addbound (b b' : Bool) : |F b b' a x z L+F1 b b' a x z L|≤11*W+E*U*W :=
    (abs_add_le _ _).trans (add_le_add (Vb b b').1 (hfirst b b'))
  have h0 := mul_le_mul (d_bound p q a ha) (hfirst p q) (abs_nonneg _) (by norm_num : (0:ℝ)≤4)
  have hu1 := mul_le_mul_of_nonneg_left (addbound (!p) q) hu
  have hv1 := mul_le_mul hvu (addbound p (!q)) (abs_nonneg _) hu
  have H2 := hcor p q h2
  unfold F2
  refine (abs_sub _ _).trans ((add_le_add_right (abs_sub _ _) _).trans ?_)
  refine (add_le_add_right (add_le_add_right (abs_add_le _ _) _) _).trans ?_
  refine (add_le_add_right (add_le_add_right (add_le_add_right (abs_add_le _ _) _) _) _).trans ?_
  rw [abs_mul (d p q a),abs_mul (L*x),abs_of_nonneg hu,abs_mul (L*z),abs_of_nonneg hv]
  change _ ≤ C*U*(1+U)*W
  dsimp only [C]
  nlinarith only [h0,hu1,hv1,H2,hb1,mul_nonneg hE.le (mul_nonneg (sq_nonneg U) hw),
    mul_nonneg hA.le (mul_nonneg hu hw),mul_nonneg hA.le (mul_nonneg (sq_nonneg U) hw),
    mul_nonneg hu hw,mul_nonneg (sq_nonneg U) hw,mul_nonneg hE.le (mul_nonneg hu hw)]

end Input3EulerBounds
