import A3WeightInverse
import A3RegularityConsumer

/-! Choose the target's positive weight from one base INV0, then invoke
the actual nonlinear/regularity consumer. Uniqueness is not concluded. -/
noncomputable section
namespace KWA3BaseInverseConsumer
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRegularityImports
open KWA3InverseInterface KWA3WeightInverse KWA3RegularityConsumer

def selectedWeight (beta C:ℝ) : ℝ :=
  min (1/8) (min ((beta-3/2)/2) (1/(4*(C+1))))

theorem selected_weight_bounds (beta C:ℝ) (hb:3/2<beta) (hC:0<C) :
    0<selectedWeight beta C ∧ selectedWeight beta C<1/4 ∧
      3/2+selectedWeight beta C<beta ∧ C*|selectedWeight beta C|≤1/2 := by
  have hd:0<4*(C+1):=by linarith
  have hpos:0<selectedWeight beta C :=
    lt_min (by norm_num) (lt_min (by linarith) (div_pos (by norm_num) hd))
  have h1:selectedWeight beta C≤1/8:=min_le_left _ _
  have h2:selectedWeight beta C≤(beta-3/2)/2:=
    (min_le_right _ _).trans (min_le_left _ _)
  have h3:selectedWeight beta C≤1/(4*(C+1)):=
    (min_le_right _ _).trans (min_le_right _ _)
  have hm:selectedWeight beta C*(4*(C+1))≤1:=(le_div_iff₀ hd).mp h3
  refine ⟨hpos,by linarith,by linarith,?_⟩
  rw [abs_of_pos hpos]
  nlinarith

/-- One unweighted INV input suffices for the exact existing Good consumer.
The positive weight and C,rho are chosen before amplitudes. REG remains
visible per amplitude, and no target uniqueness conjunct is asserted. -/
theorem conditional_good_from_base (d:Data) (hd:ValidData d) (beta C0:ℝ)
    (hI:KWPackagedScalarImport.I0 d beta) (hb:3/2<beta) (hb2:beta<2)
    (hINV0:INV d hI.base.smooth 0 C0) :
    ∃nu:ℝ,0<nu ∧ nu<1/4 ∧ 3/2+nu<beta ∧
      ∃C:ℝ,0≤C ∧ ∃rho:ℝ,0<rho ∧ ∀s:Amplitude,amplitudeSize s≤rho →
        REG_int d nu s → REG_bd d nu s → ∃v:Correction,Good d nu C s v := by
  obtain ⟨hn,hquarter,hgap,hsmall⟩:=selected_weight_bounds beta C0 hb hINV0.1
  have hinv:=INV_from_zero d hI.base.smooth (selectedWeight beta C0) C0 hINV0 hsmall
  refine ⟨selectedWeight beta C0,hn,hquarter,hgap,?_⟩
  exact conditional_good d hd beta (selectedWeight beta C0) (2*C0) hI hn.le
    (by linarith) hb2 hgap hinv

end KWA3BaseInverseConsumer
