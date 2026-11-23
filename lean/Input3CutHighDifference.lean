import Input3CutoffStencil
import Input3HorizontalSymbolJets

open scoped BigOperators
open Set Input3SeparatedKernel Input3HorizontalKernel Input3HorizontalScale Input3FrequencyCutoff
open Input3ComparableLattice Input3ComparableSymbol Input3HorizontalJets GmOffDiagOverlap159
set_option autoImplicit false
noncomputable section
namespace Input3HorizontalKernel

theorem high_diff : ∃ C : ℝ, 0<C ∧ ∀ (L : ℕ), 32≤L → ∀ (j : Fin 3) (i : Fin 5)
    (y s : ℝ), 0<y → y≤4 → 0<s → s≤4 → max y s ≤ 2*min y s → 2 ≤ max y s*L →
    ∀ (p q : Fin 24) (n : Lattice), ‖(diff j)^[6] (high L j i y s p q) n‖ ≤
      C*factor i (max y s) (scale L n)*(scale L n)⁻¹^6 := by
  obtain ⟨B,hB,H⟩ := high_six
  obtain ⟨K,hK,V⟩ := Input3CutoffStencil.cutoff_in_scale
  let C := 64*K*B
  refine ⟨C,by dsimp only [C]; have : 0<K := lt_of_lt_of_le zero_lt_one hK
               positivity,?_⟩
  intro L hL j i y s hy hy4 hs hs4 hcomp hscale p q n
  have hL' : (32:ℝ) ≤ L := by exact_mod_cast hL
  let M := max y s
  let D := scale L n
  let f := fun t : ℝ => curve i y s n j t p q
  let G := high L j i y s p q
  have hM : 0 < M := hy.trans_le (le_max_left ..)
  have hD : 0 < D := by dsimp [D,scale]; positivity
  have hF : 0 < factor i M D := by unfold factor; split <;> positivity
  have hC : 0<C := by dsimp only [C]; nlinarith only [mul_le_mul_of_nonneg_right hK hB.le,hB]
  change ‖(diff j)^[6] G n‖ ≤ C*factor i M D*D⁻¹^6
  by_cases hn : ∃ k : Fin 3, (L:ℝ)-6 < |(n k:ℝ)|
  · have hj := H hL' i y s hy hy4 hs hs4 hcomp hscale n j hn
    have hreg (t : ℝ) (ht : t ∈ Icc (0:ℝ) 6) : ContDiffAt ℝ 6 f t := (hj t ht p q).1
    have hentry (t : ℝ) (ht : t ∈ Icc (0:ℝ) 6) (m : ℕ) (hm : m≤6) :
        ‖iteratedDeriv m f t‖ ≤ (B*factor i M D)*D⁻¹^m := (hj t ht p q).2 m hm
    have hlarge : ∃ l, 12 < |(n l:ℝ)| := by obtain ⟨l,hl⟩ := hn; exact ⟨l,by linarith⟩
    have samp (k : ℕ) (hk : k ≤ 6) : coeff i y s (n+k • ej j) p q = f k :=
      congrArg (fun A => A p q) (Input3ComparableLattice.sample i y s n j k
        (GmLatticeGuard244.sample_ne_zero244 n hlarge j k hk)).symm
    have raw (hz : ∀ k : ℕ, k≤6 → cutoff L j (n+k • ej j)=0) :
        ‖(diff j)^[6] G n‖ ≤ C*factor i M D*D⁻¹^6 := by
      apply (transport G n j f (show 0≤B*factor i M D*D⁻¹^6 by positivity) ?_ hreg
        (fun t ht => hentry t ht 6 le_rfl)).trans
      · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by
          dsimp [C]; nlinarith only [mul_le_mul_of_nonneg_right hK hB.le,hB]) hF.le) (by positivity)
      · intro k hk
        simp only [G,high,hz k hk,sub_zero,one_smul,samp k hk]
    by_cases hout : ∃ l : Fin 3, 4*(L:ℝ) < |(n l:ℝ)|
    · exact raw (fun k hk => Input3CutoffStencil.outer hL' n j k hk hout)
    push_neg at hout
    by_cases hp : ∀ l : Fin 3, l≠j → |(n l:ℝ)| ≤ L
    · let a := fun u : ℝ => 1-scaled L ((n j:ℝ)+u)
      have hc := V hL' n j hout
      have hder := Input3FourierProduct.six_product a f (fun t _ => (hc t).1) hreg
        (le_trans zero_le_one hK) (inv_nonneg.mpr hD.le) (fun t _ => (hc t).2) hentry
      apply transport G n j (fun t => a t • f t) (by positivity)
      · intro k hk
        simp only [G,high,Input3CutoffStencil.sampled L n j k hp,a,samp k hk]
      · exact fun t ht => ((hc t).1).smul (hreg t ht)
      · intro t ht; exact (hder t ht).trans_eq (by dsimp [C]; ring)
    · exact raw (fun k _ => Input3CutoffStencil.disconnected L n j k hp)
  · push_neg at hn
    have h0 (k : ℕ) (hk : k ≤ 6) : G (n+k • ej j) = 0 := by
      simp only [G,high,Input3CutoffStencil.inner hL' n j k hk hn,sub_self,zero_smul]
    rw [GmLatticeSegmentTransport244.iterate_diff_segment244 j G (fun _ => (0:ℂ)) n 1 (fun k hk => h0 k hk)]
    have he (a : ℕ) : (fun g : ℝ → ℂ => fun t => g (t+1)-g t)^[a] (fun _ => (0:ℂ)) = fun _ => 0 := by
      induction a with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply',ih]; simp
    rw [he,norm_zero]; positivity

end Input3HorizontalKernel
