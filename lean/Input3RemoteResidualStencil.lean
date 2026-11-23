import Input3RemoteWindowJets
import Input3RemoteLatticeJets
open Set GmOffDiagSym159 GmOffDiagOverlap159 GmActualSegment224 Input3SeparatedKernel Input3LatticeShells
open Input3HorizontalScale Input3HorizontalJets Input3ContinuousWindow Input3ComparableLattice
open scoped BigOperators
set_option autoImplicit false
noncomputable section
namespace Input3RemoteFloor

theorem residual_stencil : ∃ C : ℝ, 0<C ∧ ∀ {T : ℕ}, 32≤T → ∀ (i : Fin 5) {y s : ℝ},
    0<y → y≤4 → 0<s → s≤4 → ∀ (j : Fin 3) (p q : Fin 24) (n : Lattice),
    let f := fun v : Lattice => window T v • ((coeff i y s v-coeff i y s 0) p q)
    ‖(diff j)^[6] f n‖≤C*y*(scale 32 n)⁻¹^5 := by
  obtain ⟨A,hA,H⟩ := lattice_six
  obtain ⟨K,hK,V⟩ := mask_jets_scale
  let U := 8^7*A
  let L := 64*K*U
  let B := 64*1024*A*128^5
  have hu : 0<U := by dsimp [U];positivity
  have hl : 0<L := by dsimp [L];positivity
  have hb : 0<B := by dsimp [B];positivity
  refine ⟨max L B,hl.trans_le (le_max_left ..),?_⟩
  intro T hT i y s hy hy4 hs hs4 j p q n f
  let D := scale 32 n
  have hD : 0<D := by dsimp [D,scale];positivity
  let g := fun u => (curve i y s n j u-coeff i y s 0) p q
  have hT' : (32:ℝ)≤T := by exact_mod_cast hT
  by_cases inside : ∀ k, |(n k:ℝ)|≤4*(T:ℝ)
  · by_cases large : ∃ k : Fin 3, (32:ℝ)-6 < |(n k:ℝ)|
    · have hV := V hT n inside j
      have htD : D≤scale T n := by dsimp [D,scale];linarith
      have hcut t m (hm : m≤6) : |iteratedDeriv m (maskCurve T n j) t|≤K*D⁻¹^m :=
        ((hV t).2 m hm).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (inv_nonneg.mpr (hD.le.trans htD)) (inv_anti₀ hD htD) m) hK.le)
      have hg (t : ℝ) (ht : t∈Icc (0:ℝ) 6) : ContDiffAt ℝ 6 g t ∧
          ∀ m : ℕ, m≤6 → ‖iteratedDeriv m g t‖≤(U*y*D)*D⁻¹^m := by
        let r := radius (freq n j t)
        have ⟨lo,dx,up⟩ := high_geometry (by norm_num : (32:ℝ)≤32) n j ht large
        change (32:ℝ)/2 ≤r at lo;change D≤8*r at dx;change r≤8*D at up
        have hr : 1≤r := by linarith
        have hr0 := lt_of_lt_of_le zero_lt_one hr
        have h := H i y s hy hy4 hs hs4 n j t hr p q
        refine ⟨h.1,?_⟩
        intro m hm
        have hrD : r⁻¹≤8*D⁻¹ := by rw [←one_div,←div_eq_mul_inv];exact (div_le_div_iff₀ hr0 hD).mpr (by linarith)
        have hp := pow_le_pow_left₀ (inv_nonneg.mpr hr0.le) hrD m
        rw [mul_pow] at hp
        have hp' := hp.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤8) hm) (by positivity))
        apply (h.2 m hm).trans
        change A*(y*r)*r⁻¹^m≤_
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left up hy.le) hA.le)
          hp' (pow_nonneg (inv_nonneg.mpr hr0.le) _) (by positivity)).trans_eq (by dsimp [U];ring)
      have hp := Input3FourierProduct.six_product (maskCurve T n j) g (fun t _ => (hV t).1)
        (fun t ht => (hg t ht).1) hK.le (inv_nonneg.mpr hD.le) (fun t _ => hcut t) (fun t ht => (hg t ht).2)
      have tr : ‖(diff j)^[6] f n‖≤64*K*(U*y*D)*D⁻¹^6 := by
        apply transport f n j (fun u => maskCurve T n j u • g u) (by positivity)
        · intro k hk
          obtain ⟨l,hl'⟩ := large
          have ne := GmLatticeGuard244.sample_ne_zero244 n (show ∃ l : Fin 3, (12:ℝ) < |(n l:ℝ)| from ⟨l,by linarith⟩) j k hk
          simp only [f,g,mask_sample,Input3ComparableLattice.sample _ _ _ _ _ _ ne]
        · exact fun t ht => ((hV t).1).smul (hg t ht).1
        · exact hp
      have eq : 64*K*(U*y*D)*D⁻¹^6=L*y*D⁻¹^5 := by dsimp [L];field_simp;ring
      exact tr.trans (eq.le.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left ..) hy.le) (by positivity)))
    · push_neg at large
      have h128 : D≤128 := by dsimp only [D,scale];rw [shell_real,Fin.sum_univ_three];linarith [large 0,large 1,large 2]
      have samp (k : ℕ) (hk : k≤6) : ‖f (n+k • ej j)‖ ≤ 1024*A*y := by
        let v := n+k • ej j
        by_cases hv : v=0
        · change ‖window T v • ((coeff i y s v-coeff i y s 0) p q)‖≤_;rw [hv,sub_self];simp;positivity
        have eq : freq n j k=xi v := by
          simpa only [v,freq,shift,mul_comm (Real.pi/3) (k:ℝ)] using GmLatticeGuard244.xi_shift244 n j k
        have hr : 1≤radius (freq n j k) := by rw [eq];exact GmLatticeValues213.lattice_radius v hv
        have h := (H i y s hy hy4 hs hs4 n j k hr p q).2 0 (by decide)
        have up := radius_upper 32 (by norm_num) n j (t:=k) ⟨Nat.cast_nonneg _,by exact_mod_cast hk⟩
        simp only [iteratedDeriv_zero,pow_zero,mul_one,Input3ComparableLattice.sample _ _ _ _ _ _ hv] at h
        have hv' := window_mem T v
        change ‖window T v • ((coeff i y s v-coeff i y s 0) p q)‖≤_
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hv'.1]
        apply (mul_le_of_le_one_left (norm_nonneg _) hv'.2).trans (h.trans ?_)
        change radius (freq n j k)≤8*D at up
        nlinarith only [mul_le_mul_of_nonneg_left (show radius (freq n j k)≤1024 by linarith) (mul_nonneg hA.le hy.le)]
      have tr := stencil_bound f n j 6 samp
      have hi := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤(128:ℝ)⁻¹) (inv_anti₀ hD h128) 5
      have hb' : (2:ℝ)^6*(1024*A*y) ≤ B*y*D⁻¹^5 := by
        have hh := mul_le_mul_of_nonneg_left hi (show 0≤B*y by positivity)
        calc
          _ = B*y*(128:ℝ)⁻¹^5 := by dsimp [B];ring
          _ ≤ _ := hh
      exact tr.trans (hb'.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) hy.le) (by positivity)))
  · push_neg at inside
    have h := stencil_bound f n j 6 (A:=0) (by intro k hk;dsimp only [f];rw [mask_out hT n j inside k hk,zero_smul,norm_zero])
    apply h.trans;rw [mul_zero];change 0≤max L B*y*D⁻¹^5;positivity

end Input3RemoteFloor
