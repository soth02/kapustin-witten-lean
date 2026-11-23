import Input2L4CoeffA612
import Input2L4CoeffB01612
import Input2L4CoeffB23612
import Input2L4Id604
set_option autoImplicit false
open scoped Matrix InnerProductSpace BigOperators
namespace Input2LiteralCompletion1653
theorem literal_completion
    (k b r s : ℝ) (hb : 0 < b) (hr0 : 0 < r)
    (hr : r ^ 2 = 1 - b ^ 2) (hs : s ^ 2 = 2)
    (A V S W Q P Qp : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : A = (!![0, 0, -r, 0;
      0, 0, 0, -r;
      r, 0, 0, 0;
      0, r, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ))
    (hV : V = (!![-k-1, s*r, (k-1)*b/r-r/b, s*r^2/b;
      s*r, -k, s*r^2/b, k*b/r;
      (k-2)*b/r-r/b, s*r^2/b, k, -s*r;
      s*r^2/b, (k-1)*b/r, -s*r, k-1] : Matrix (Fin 4) (Fin 4) ℝ))
    (hS : S = (!![r, 0, 0, 0;
      0, r, 0, 0;
      0, 0, r, 0;
      0, 0, 0, r] : Matrix (Fin 4) (Fin 4) ℝ))
    (hW : W = (!![-r/(2*b), 0, -1/2, 0;
      0, -r/(2*b), 0, -1/2;
      1/2, 0, -r/(2*b), 0;
      0, 1/2, 0, -r/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    (hQ : Q = (!![(k-2)*b-r^2/(2*b), s*r^3/b, r*(k+1/2), -s*r^2;
      s*r^3/b, (k-1)*b+r^2/(2*b), -s*r^2, r*(k-1/2);
      r*(k+1/2), -s*r^2, -(k-1)*b+3*r^2/(2*b), -s*r^3/b;
      -s*r^2, r*(k-1/2), -s*r^3/b, -k*b+r^2/(2*b)] : Matrix (Fin 4) (Fin 4) ℝ))
    (hP : P = (!![-(12*b^4*k-5*b^4-4*b^2*k^2+4*b^2*k-3*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r, -(2*b^2*k-b^2-2)/(2*b*r), -s*r^2/b;
      -s*r, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+13*b^2-8)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*(b^2+1)/b, -b*(2*k-1)/(2*r);
      -(2*b^2*k-b^2-2)/(2*b*r), -s*(b^2+1)/b, -(4*b^4*k-9*b^4-4*b^2*k^2+4*b^2*k+21*b^2-16)/(4*b^2*r^2)+1/(4*b^2)+3/4, -s*r*(b^2+2)/b^2;
      -s*r^2/b, -b*(2*k-1)/(2*r), -s*r*(b^2+2)/b^2, (4*b^4*k+5*b^4+4*b^2*k^2-4*b^2*k-13*b^2+8)/(4*b^2*r^2)+1/(4*b^2)+3/4] : Matrix (Fin 4) (Fin 4) ℝ))
    (hQp : Qp = (!![k-3/2+1/(2*b^2), -s*r*(2*b^2+1)/b^2, -(b/r)*(k+1/2), 2*s*b;
      -s*r*(2*b^2+1)/b^2, k-3/2-1/(2*b^2), 2*s*b, -(b/r)*(k-1/2);
      -(b/r)*(k+1/2), 2*s*b, -k-1/2-3/(2*b^2), s*r*(2*b^2+1)/b^2;
      2*s*b, -(b/r)*(k-1/2), s*r*(2*b^2+1)/b^2, -k-1/2-1/(2*b^2)] : Matrix (Fin 4) (Fin 4) ℝ))
    (x y : EuclideanSpace ℂ (Fin 4)) :
    ‖((WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun i => ∑ j : Fin 4, ((A i j : ℝ) : ℂ) * y j) :
          EuclideanSpace ℂ (Fin 4)) +
        ((WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun i => ∑ j : Fin 4, ((V i j : ℝ) : ℂ) * x j) :
          EuclideanSpace ℂ (Fin 4))‖ ^ 2 =
      ‖((WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun i => ∑ j : Fin 4, ((S i j : ℝ) : ℂ) * y j) :
            EuclideanSpace ℂ (Fin 4)) +
          ((WithLp.equiv 2 (Fin 4 → ℂ)).symm (fun i => ∑ j : Fin 4, ((W i j : ℝ) : ℂ) * x j) :
            EuclideanSpace ℂ (Fin 4))‖ ^ 2 +
        (⟪x, (WithLp.equiv 2 (Fin 4 → ℂ)).symm
          (fun i => ∑ j : Fin 4, ((P i j : ℝ) : ℂ) * x j)⟫_ℂ).re +
        2 * (⟪y, (WithLp.equiv 2 (Fin 4 → ℂ)).symm
          (fun i => ∑ j : Fin 4, ((Q i j : ℝ) : ℂ) * x j)⟫_ℂ).re +
        (⟪x, (WithLp.equiv 2 (Fin 4 → ℂ)).symm
          (fun i => ∑ j : Fin 4, ((Qp i j : ℝ) : ℂ) * x j)⟫_ℂ).re := by
  obtain ⟨h1, h2⟩ := Input2L4CoeffA612.l4_coeff_a k b r s hb hr0 hr hs
    A V S W Q hA hV hS hW hQ
  have h3 : Vᵀ * V = Wᵀ * W + P + Qp := by
    apply Matrix.ext
    intro i j
    fin_cases i
    · exact Input2L4CoeffB01612.l4_coeff_b01 k b r s hb hr0 hr hs V W P Qp
        hV hW hP hQp 0 j (Or.inl rfl)
    · exact Input2L4CoeffB01612.l4_coeff_b01 k b r s hb hr0 hr hs V W P Qp
        hV hW hP hQp 1 j (Or.inr rfl)
    · exact Input2L4CoeffB23612.l4_coeff_b23 k b r s hb hr0 hr hs V W P Qp
        hV hW hP hQp 2 j (Or.inl rfl)
    · exact Input2L4CoeffB23612.l4_coeff_b23 k b r s hb hr0 hr hs V W P Qp
        hV hW hP hQp 3 j (Or.inr rfl)
  exact Input2L4Id604.l4_hid A V S W P Q Qp h1 h2 h3 x y

end Input2LiteralCompletion1653
