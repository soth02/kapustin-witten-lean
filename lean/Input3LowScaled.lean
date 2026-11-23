import Input3ScaledValueBlocks
import Input3RadialCenter
open GmOffDiagSym159 Input3CollarBlocks Input3EulerColumns Input3EulerCorrection
set_option autoImplicit false
noncomputable section
namespace Input3LowScaled

private theorem correction (A x z L : ℝ) (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2)
    (hz : 0<z) (hzx : z≤x) (hl : 1≤L) (hsmall : L*x≤1) {Q : ℝ}
    (hQ : |Q|≤A*Real.exp (-7*L)) (hA : 0≤A) : |Q*B p q a x z L|≤A*(L*x)*2 := by
  let u := L*x
  let v := L*z
  have hL : 0<L := by linarith
  have hu : 0<u := mul_pos hL (hz.trans_le hzx)
  have hv : 0<v := mul_pos hL hz
  have hvu : v≤u := mul_le_mul_of_nonneg_left hzx hL.le
  have hv1 : v≤1 := hvu.trans hsmall
  have hp : v^a≤u := by
    rcases ha with rfl|rfl
    · simpa using hvu
    · nlinarith only [hvu,mul_le_mul_of_nonneg_left hv1 hv.le]
  have hr := Input3UniformNearSymbol.reg p a hu
  have hr' := Input3UniformCollarColumns.regular_order q a ha v hv
  have he : Real.exp (-7*L)*Real.exp u*Real.exp v≤1 := by
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_one_iff]; change u≤1 at hsmall; linarith
  rw [B,abs_mul,abs_mul]
  apply (mul_le_mul hQ (mul_le_mul hr hr' (abs_nonneg _) (Real.exp_pos _).le) (by positivity) (by positivity)).trans
  calc
    _ = A*(v^a*(Real.exp (-7*L)*Real.exp u*Real.exp v)) := by ring
    _ ≤ A*(u*1) := mul_le_mul_of_nonneg_left (mul_le_mul hp he (by positivity) hu.le) hA
    _ ≤ _ := by change _ ≤ A*u*2; nlinarith only [mul_nonneg hA hu.le]

private theorem value (p q : Bool) (a : ℕ) (ha : a=1 ∨ a=2) (x z L : ℝ)
    (hz : 0<z) (hzx : z≤x) (hx4 : x≤4) (hL : 1≤L) (hu : L*x≤1) :
    |F p q a x z L|≤11*2 ∧ |d p q a*F p q a x z L|≤4*Input3LowOuter.C*(L*x)*2 := by
  have hx := hz.trans_le hzx
  have hU : 0<L*x := mul_pos (lt_of_lt_of_le zero_lt_one hL) hx
  have ht : z/x≤1 := (div_le_one hx).mpr hzx
  have hC := Input3LowOuter.Cpos
  constructor
  · apply (Input3UniformNearSymbol.scalar p q a ha hz hzx hx4 hL).trans
    have he : Real.exp (-(x-z)*L)≤1 := Real.exp_le_one_iff.2 (by nlinarith only [mul_nonneg (sub_nonneg.mpr hzx) (lt_of_lt_of_le zero_lt_one hL).le])
    linarith
  · let c := (z/x)^a*(if p=false ∧ q=true then -1 else 0)
    have hc : d p q a*c=0 := by cases p <;> cases q <;> simp [d,sig,c]
    have h := Input3LowOuter.residual p q a ha x z L hz hzx hu hL
    change |F p q a x z L-c|≤_ at h
    rw [show d p q a*F p q a x z L=d p q a*(F p q a x z L-c) by rw [mul_sub,hc,sub_zero],abs_mul]
    apply (mul_le_mul (Input3EulerBounds.d_bound p q a ha) h (abs_nonneg _) (by norm_num : (0:ℝ)≤4)).trans
    nlinarith only [mul_le_mul_of_nonneg_right ht (mul_nonneg hC.le hU.le),mul_nonneg hC.le hU.le]

theorem scaled :
    ∃ C : ℝ, 0<C ∧ ∀ (p q : Bool) (a : ℕ), (a=1 ∨ a=2) → ∀ x z L : ℝ,
      0<z → z≤x → x≤4 → 1≤L → L*x≤1 →
      |F1 p q a x z L|≤C*(L*x)*2 ∧ |F2 p q a x z L|≤C*(L*x)*(1+L*x)*2 := by
  obtain ⟨A,hA,H⟩ := q_bounds
  let E := 4*Input3LowOuter.C+22+A
  let C := 6*E+22+7*A
  have hE : 0<E := by dsimp [E]; have := Input3LowOuter.Cpos; positivity
  have hC : 0<C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro p q a ha x z L hz hzx hx4 hL hlow
  let U := L*x
  let v := L*z
  let W : ℝ := 2
  have hx : 0<x := by linarith
  have hl : 0<L := by linarith
  have hu : 0≤U := (mul_pos hl hx).le
  have hv : 0≤v := (mul_pos hl hz).le
  have hvu : v≤U := mul_le_mul_of_nonneg_left (by linarith) hl.le
  have hw : 0≤W := by norm_num [W]
  have huw := mul_nonneg hu hw
  have hcor (p q : Bool) {Q : ℝ} (hq : |Q|≤A*Real.exp (-7*L)) : |Q*B p q a x z L|≤A*U*W :=
    correction A x z L p q a ha hz hzx hL hlow hq hA.le
  have h1 := (H a ha L hL).1
  have h2 := (H a ha L hL).2
  have Vb (p q : Bool) := value p q a ha x z L hz hzx hx4 hL hlow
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
    change |d p q a| * |F p q a x z L| ≤ 4*Input3LowOuter.C*U*W at hxy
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
    have hh := mul_le_mul_of_nonneg_right (Input3EulerBounds.d_bound p q a ha) (by positivity : 0≤A*U*W)
    have hh' := mul_le_mul_of_nonneg_right hvu (by positivity : 0≤A*U*W)
    have H1 := h (d p q a) p q
    have H2 := h U (!p) q
    have H3 := h v p (!q)
    rw [abs_of_nonneg hu] at H2
    rw [abs_of_nonneg hv] at H3
    nlinarith only [H1,H2,H3,hh,hh']
  have addbound (b b' : Bool) : |F b b' a x z L+F1 b b' a x z L|≤11*W+E*U*W :=
    (abs_add_le _ _).trans (add_le_add (Vb b b').1 (hfirst b b'))
  have h0 := mul_le_mul (Input3EulerBounds.d_bound p q a ha) (hfirst p q) (abs_nonneg _) (by norm_num : (0:ℝ)≤4)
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

end Input3LowScaled
