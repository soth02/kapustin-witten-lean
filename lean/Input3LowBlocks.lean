import Input3LowOuter
open GmOffDiagSym159 GmAffineEntrySumNorm1301 Input3CollarBlocks Input3CollarMatrix
set_option autoImplicit false
noncomputable section
namespace Input3LowBlocks

private theorem negbound {x M : ℝ} (hx : |x|≤M) : abs (-x)≤M := by simpa only [abs_neg] using hx

private theorem sub_mm (n : Fin 3 → ℤ) (a : ℕ) (u v w t c : ℝ) :
    blk n a u v w t-(c:ℂ) • Ec (-(a:ℤ)) = blk n a u v w (t-c) := by
  simp only [blk,Complex.ofReal_sub,sub_smul]
  abel

private theorem add_pp (n : Fin 3 → ℤ) (a : ℕ) (u v w t c : ℝ) :
    blk n a u v w t+(c:ℂ) • Ec (a:ℤ) = blk n a (u+c) v w t := by
  simp only [blk,Complex.ofReal_add,add_smul]
  abel

theorem lower (n : Fin 3 → ℤ) (hn : n≠0) (a : ℕ) (ha : a=1 ∨ a=2) (y s : ℝ)
    (hs : 0<s) (hsy : s≤y) (hU : lam n*y≤1) :
    N (kPlusBlk n a y s-(((s/y)^a:ℝ):ℂ) • Ec (-(a:ℤ))) ≤
      Input3LowOuter.C*(s/y)*(lam n*y)*Psize a := by
  have H (p q) := Input3LowOuter.residual p q a ha y s (lam n) hs hsy hU (GmLatticeValues213.lattice_radius n hn)
  unfold kPlusBlk
  rw [sub_mm]
  apply b_bound n hn
  · convert H true false using 2
    dsimp [R,V]; ring
  · convert negbound (H true true) using 2
    dsimp [R,V]; ring
  · convert H false false using 2
    dsimp [R,V]; ring
  · convert negbound (H false true) using 2
    dsimp [R,V]; ring

theorem upper (n : Fin 3 → ℤ) (hn : n≠0) (a : ℕ) (ha : a=1 ∨ a=2) (y s : ℝ)
    (hy : 0<y) (hys : y≤s) (hU : lam n*s≤1) :
    N (kMinusBlk n a y s+(((y/s)^a:ℝ):ℂ) • Ec (a:ℤ)) ≤
      Input3LowOuter.C*(y/s)*(lam n*s)*Psize a := by
  have H (p q) := Input3LowOuter.residual p q a ha s y (lam n) hy hys hU (GmLatticeValues213.lattice_radius n hn)
  unfold kMinusBlk
  rw [add_pp]
  apply b_bound n hn
  · convert H false true using 2
    dsimp [R,V]; ring
  · convert negbound (H true true) using 2
    dsimp [R,V]; ring
  · convert H false false using 2
    dsimp [R,V]; ring
  · convert negbound (H true false) using 2
    dsimp [R,V]; ring

theorem value (y s : ℝ) (hy : 0<y) (hs : 0<s) (n : Input3SeparatedKernel.Lattice)
    (hU : lam n*max y s≤1) :
    let X := fun m => if s≤y then kPlus m y s else kMinus m y s
    N (X n-X 0) ≤ (Input3LowOuter.C*(Psize 1+Psize 2))*(min y s/max y s)*(lam n*max y s) := by
  intro X
  by_cases hn : n=0
  · subst n; simp [lam,xi,N]
  · by_cases h : s≤y
    · rw [max_eq_left h] at hU
      have hsum := add_le_add (lower n hn 1 (Or.inl rfl) y s hs h hU) (lower n hn 2 (Or.inr rfl) y s hs h hU)
      simp only [X,h,if_true,kPlus,if_neg hn,if_pos rfl,min_eq_right h,max_eq_left h]
      rw [show kPlusBlk n 1 y s+kPlusBlk n 2 y s-(((s/y:ℝ):ℂ) • Ec (-1)+(((s/y)^2:ℝ):ℂ) • Ec (-2)) =
         (kPlusBlk n 1 y s-((s/y:ℝ):ℂ) • Ec (-1))+(kPlusBlk n 2 y s-(((s/y)^2:ℝ):ℂ) • Ec (-2)) by abel]
      apply (N_add _ _).trans
      simpa only [pow_one,Nat.cast_one,Nat.cast_ofNat] using hsum.trans_eq (by ring)
    · have hys := le_of_not_ge h
      rw [max_eq_right hys] at hU
      have hsum := add_le_add (upper n hn 1 (Or.inl rfl) y s hy hys hU) (upper n hn 2 (Or.inr rfl) y s hy hys hU)
      simp only [X,h,if_false,kMinus,if_neg hn,if_pos rfl,min_eq_left hys,max_eq_right hys,sub_neg_eq_add]
      rw [show kMinusBlk n 1 y s+kMinusBlk n 2 y s+(((y/s:ℝ):ℂ) • Ec 1+(((y/s)^2:ℝ):ℂ) • Ec 2) =
         (kMinusBlk n 1 y s+((y/s:ℝ):ℂ) • Ec 1)+(kMinusBlk n 2 y s+(((y/s)^2:ℝ):ℂ) • Ec 2) by abel]
      apply (N_add _ _).trans
      simpa only [pow_one,Nat.cast_one,Nat.cast_ofNat] using hsum.trans_eq (by ring)

end Input3LowBlocks
