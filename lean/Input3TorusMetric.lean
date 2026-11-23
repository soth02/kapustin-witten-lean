import Input3WrappedBridge

open Set KWTargetPerturbation Input3PhysicalKernel
set_option autoImplicit false
noncomputable section
namespace Input3Shell

theorem wrap_le_abs (x : ℝ) : |wrap x| ≤ |x| := by
  have h := toIocMod_mem_Ioc (by norm_num : (0:ℝ)<6) (-3) x
  have h3 : |wrap x| ≤ 3 := abs_le.mpr ⟨h.1.le,by change toIocMod _ (-3) x ≤ 3; linarith [h.2]⟩
  by_cases hx : |x| < 3
  · have e : wrap x = x := (toIocMod_eq_self _).mpr ⟨(abs_lt.mp hx).1,by linarith [(abs_lt.mp hx).2]⟩
    rw [e]
  · exact h3.trans (le_of_not_gt hx)

theorem wrap_min {x z : ℝ} (m : ℤ) (hm : x = z + m • (6:ℝ)) : |wrap x| ≤ |z| := by
  unfold wrap
  rw [hm,toIocMod_add_zsmul]
  exact wrap_le_abs z

theorem wrap_add (x y : ℝ) : |wrap (x+y)| ≤ |wrap x|+|wrap y| := by
  let k := toIocDiv (by norm_num : (0:ℝ)<6) (-3)
  have h (z : ℝ) : wrap z + k z • (6:ℝ) = z := toIocMod_add_toIocDiv_zsmul .. 
  apply le_trans _ (abs_add_le (wrap x) (wrap y))
  apply wrap_min (k x+k y)
  rw [add_smul]
  linarith [h x,h y]

theorem wrap_neg (x : ℝ) : |wrap (-x)| = |wrap x| := by
  have e (y : ℝ) : |wrap (-y)| ≤ |wrap y| := by
    have h := toIocMod_add_toIocDiv_zsmul (by norm_num : (0:ℝ)<6) (-3) y
    have hm : -y = -(wrap y) + (-toIocDiv (by norm_num : (0:ℝ)<6) (-3) y) • (6:ℝ) := by
      rw [neg_smul]; change wrap y + _ = y at h; linarith
    simpa only [abs_neg] using (wrap_min _ hm)
  exact le_antisymm (e x) (by simpa only [neg_neg] using e (-x))

def radii (p q : Point) : Fin 4 → ℝ :=
  Fin.snoc (fun j : Fin 3 => |wrap (p j.castSucc-q j.castSucc)|) |p 3-q 3|

theorem radius_eq (p q : Point) : rT p q = Real.sqrt (∑ i : Fin 4, radii p q i ^ 2) := by
  simp only [rT,radii,Fin.sum_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,sq_abs,wrap]

theorem radius_symm (p q : Point) : rT p q = rT q p := by
  have e (j : Fin 3) : |wrap (p j.castSucc-q j.castSucc)| = |wrap (q j.castSucc-p j.castSucc)| := by
    rw [← wrap_neg,neg_sub]
  change Real.sqrt ((∑ j : Fin 3, |wrap (p j.castSucc-q j.castSucc)|^2)+(p 3-q 3)^2) = _
  simp_rw [e]
  rw [show (p 3-q 3)^2 = (q 3-p 3)^2 by ring]
  rfl

theorem radius_triangle (p m q : Point) : rT p q ≤ rT p m + rT m q := by
  let a := radii p m
  let b := radii m q
  let c := radii p q
  have nn (s t : Point) (i : Fin 4) : 0 ≤ radii s t i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [radii,Fin.snoc_last] using abs_nonneg (s 3-t 3)
    · simpa only [radii,Fin.snoc_castSucc] using abs_nonneg (wrap (s j.castSucc-t j.castSucc))
  have tri (i : Fin 4) : c i ≤ a i+b i := by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change |p 3-q 3| ≤ |p 3-m 3|+|m 3-q 3|
      exact abs_sub_le .. 
    · simp only [a,b,c,radii,Fin.snoc_castSucc]
      simpa only [sub_add_sub_cancel] using wrap_add (p j.castSucc-m j.castSucc) (m j.castSucc-q j.castSucc)
  let A := ∑ i, a i ^ 2
  let B := ∑ i, b i ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hcross : (∑ i, a i*b i) ≤ Real.sqrt A * Real.sqrt B := by
    apply (sq_le_sq₀ (Finset.sum_nonneg (fun i _ => mul_nonneg (nn _ _ i) (nn _ _ i))) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ a b
  rw [radius_eq,radius_eq,radius_eq]
  change Real.sqrt (∑ i, c i ^ 2) ≤ Real.sqrt A + Real.sqrt B
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ ∑ i, (a i+b i)^2 := Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (nn p q i) (tri i) 2)
    _ = A+B+2*∑ i, a i*b i := by
      dsimp only [A,B]
      simp only [add_sq,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
      ring
    _ ≤ _ := by nlinarith [Real.sq_sqrt hA,Real.sq_sqrt hB]

end Input3Shell
