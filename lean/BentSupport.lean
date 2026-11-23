import TwoStrandApproximation

/-! An amplitude-independent compact spatial window for the actual bend map.
The window is derived from the supplied compact profiles and cutoff plateaus. -/
noncomputable section
namespace KWTargetBentSupport
open KWTargetApproximation Set


def timeSupport (d : Data) : Set ℝ := tsupport (d.profile 0) ∪ tsupport (d.profile 1)
def window (d : Data) : Set BoundaryPoint :=
  (fun z : ℝ×ℝ×ℝ => ![z.1,z.2.1,z.2.2]) ''
    (timeSupport d ×ˢ (Icc (-d.a-d.r2) (d.a+d.r2) ×ˢ Icc (-d.r2) d.r2))

private theorem fermi_identity (d : Data) (s : Amplitude) (j : Fin 2) (q : BoundaryPoint)
    (hf : d.profile j (q 0)=0) (hdf : deriv (d.profile j) (q 0)=0) :
    fermiMap d s j q=q := by
  ext i
  fin_cases i <;> simp [fermiMap,gamma,normal,alpha,hf,hdf,basis,Pi.single_apply,
    Pi.smul_apply,Pi.add_apply,Matrix.vecHead,Matrix.vecTail]

private theorem profile_off_time (d : Data) (j : Fin 2) (t : ℝ) (ht : t∉timeSupport d) :
    d.profile j t=0 ∧ deriv (d.profile j) t=0 := by
  have hn : t∉tsupport (d.profile j) := by
    fin_cases j
    · exact fun h=>ht (Or.inl h)
    · exact fun h=>ht (Or.inr h)
  refine ⟨(not_mem_tsupport_iff_eventuallyEq.mp hn).self_of_nhds,?_⟩
  change (fderiv ℝ (d.profile j) t) 1=0
  rw [fderiv_of_not_mem_tsupport ℝ hn]
  rfl

theorem window_compact (d : Data) (hv : ValidData d) : IsCompact (window d) := by
  rcases hv with ⟨ha,hr1,hr12,hr2,hY,hprof,hcut,heta,hchi,hetaProps,hchiProps⟩
  have ht : IsCompact (timeSupport d) := (hprof 0).2.union (hprof 1).2
  exact (ht.prod (isCompact_Icc.prod isCompact_Icc)).image (by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd.fst
    · exact continuous_snd.snd)

theorem displacement_zero_outside (d : Data) (hv : ValidData d)
    (s : Amplitude) (q : BoundaryPoint) (hq : q∉window d) : psi d s q-q=0 := by
  rcases hv with ⟨ha,hr1,hr12,hr2,hY,hprof,hcut,heta,hchi,hetaProps,hchiProps⟩
  have hr : 0<d.r2 := hr1.trans hr12
  have hz : ∀ j : Fin 2, d.planarCutoff j (q 1,q 2) • (fermiMap d s j q-q)=0 := by
    intro j
    by_cases ht : q 0∈timeSupport d
    · have hc : d.planarCutoff j (q 1,q 2)=0 := by
        by_contra hn
        have hd : (q 1-KWTargetApproximation.center d j)^2+(q 2)^2<d.r2^2 := by
          by_contra hh
          exact hn ((hcut j).2 (q 1,q 2) |>.2.2.2 (le_of_not_gt hh))
        have hx : -d.r2<q 1-KWTargetApproximation.center d j ∧
            q 1-KWTargetApproximation.center d j<d.r2 := by
          constructor <;> nlinarith [sq_nonneg (q 2)]
        have hw : -d.r2<q 2 ∧ q 2<d.r2 := by
          constructor <;> nlinarith [sq_nonneg (q 1-KWTargetApproximation.center d j)]
        have hcx : -d.a≤KWTargetApproximation.center d j ∧ KWTargetApproximation.center d j≤d.a := by
          fin_cases j <;> simp [KWTargetApproximation.center] <;> linarith
        apply hq
        refine ⟨(q 0,q 1,q 2),⟨ht,⟨by dsimp; constructor <;> linarith,hw.1.le,hw.2.le⟩⟩,?_⟩
        ext i
        fin_cases i <;> rfl
      simp [hc]
    · obtain ⟨hf,hdf⟩ := profile_off_time d j (q 0) ht
      simp [fermi_identity d s j q hf hdf]
  simp [psi,hz]

theorem uniform_compact_support (d : Data) (hv : ValidData d) :
    ∃ K : Set BoundaryPoint, IsCompact K ∧ ∀ s q, q∉K → psi d s q-q=0 :=
  ⟨window d,window_compact d hv,displacement_zero_outside d hv⟩

end KWTargetBentSupport
