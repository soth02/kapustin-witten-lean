import KWBoundaryField

noncomputable section
open KWTargetApproximation KWTargetPerturbation KWTargetBoundary KWKnotEquation
open scoped ContDiff

namespace KWBoundaryCorner

/-- Ambient radius and three direction cosines. The physical points restrict the
second factor to the upper hemisphere. -/
abbrev Chart := ℝ × (Fin 3 → ℝ)

private def phaseX (d : Data) (j : Fin 2) (v : Chart) : ℝ :=
  center d j - center d (Fin.rev j) + v.1 * v.2 0
private def phaseW (v : Chart) : ℝ := v.1 * v.2 1
private def square (d : Data) (j : Fin 2) (v : Chart) : ℝ := (phaseX d j v)^2 + (phaseW v)^2

/-- Real and imaginary components of the normalized transverse Higgs coefficient. -/
def transverseModel (d : Data) (j : Fin 2) (v : Chart) : ℝ × ℝ :=
  ((v.2 0 * phaseX d j v - v.2 1 * phaseW v) / Real.sqrt (square d j v),
   (v.2 1 * phaseX d j v + v.2 0 * phaseW v) / Real.sqrt (square d j v))

private theorem smooth_at (d : Data) (j : Fin 2) (v : Chart) (hv : 0 < square d j v) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (transverseModel d j) v := by
  have hc (i : Fin 3) : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun w : Chart => w.2 i) v :=
    ((contDiff_apply ℝ ℝ i).comp contDiff_snd).contDiffAt
  have hx : ContDiffAt ℝ (∞ : WithTop ℕ∞) (phaseX d j) v :=
    contDiffAt_const.add (contDiffAt_fst.mul (hc 0))
  have hw : ContDiffAt ℝ (∞ : WithTop ℕ∞) phaseW v := contDiffAt_fst.mul (hc 1)
  have hsq : ContDiffAt ℝ (∞ : WithTop ℕ∞) (square d j) v := (hx.pow 2).add (hw.pow 2)
  have hroot := hsq.sqrt hv.ne'
  exact (((hc 0).mul hx |>.sub ((hc 1).mul hw)).div hroot (Real.sqrt_pos.mpr hv).ne').prodMk
    (((hc 1).mul hx |>.add ((hc 0).mul hw)).div hroot (Real.sqrt_pos.mpr hv).ne')

/-- Smooth in an open ambient neighborhood of each point at radius zero, even
over the equator. Restricting the chart gives a smooth extension to the corner. -/
theorem smooth_at_front (d : Data) (ha : 0 < d.a) (j : Fin 2) (n : Fin 3 → ℝ) :
    ContDiffAt ℝ (∞ : WithTop ℕ∞) (transverseModel d j) (0,n) := by
  apply smooth_at
  have hc := KWKnotJetOtherFactor.center_nonzero d j ha
  simp [square,phaseX,phaseW,KWKnotJetOtherFactor.opposite_center]
  exact sq_pos_of_ne_zero (by intro h; apply hc; linarith)

/-- On every positive ray this extension is literally the two off-diagonal
components of the height-scaled x-Higgs field of the exact local model. -/
theorem agrees (d : Data) (ha : 0 < d.a) (j : Fin 2) (t R : ℝ) (n : Fin 3 → ℝ)
    (hr : 0 < R) (hs : R < d.a/4) (hn : n ∈ hemisphere) :
    let p := knotPoint d j R (t,n)
    transverseModel d j (R,n) =
      (p 3*(KWBoundaryModel.model d j).2 p 1 1, p 3*(KWBoundaryModel.model d j).2 p 1 2) := by
  let p := knotPoint d j R (t,n)
  let v : Chart := (R,n)
  let z := KWScalarCoordinateBridge.spatialPoint p
  have hR : distance d j p = R := KWKnotJetAssembly.knot_point_radius d j R (t,n) hr hn
  have hy : 0 < p 3 := mul_pos hr hn.2
  have hp : z ∈ region d j := KWKnotJetGeometry.small_radius_region d ha j p hy (hR.trans_lt hs)
  have hsq : square d j v = KWTargetOrdinaryScalar.planarSquare (center d (Fin.rev j)) z := by
    change (center d j-center d (Fin.rev j)+R*n 0)^2+(R*n 1)^2 =
      (center d j+R*n 0-center d (Fin.rev j))^2+(R*n 1)^2
    ring
  have hH : 0 < Real.sqrt (square d j v) := Real.sqrt_pos.mpr (hsq.symm ▸ hp.2)
  have href := reference_eq_literal d j z hp.1 hp.2
  change reference d j z = Real.log (Real.sqrt (KWTargetOrdinaryScalar.planarSquare (center d (Fin.rev j)) z)) +
    Real.log (p 3 * distance d j p) at href
  rw [←hsq,hR,← Real.log_mul hH.ne' (mul_pos hy hr).ne'] at href
  have hex : Real.exp (-reference d j z) = (Real.sqrt (square d j v)*(p 3*R))⁻¹ := by
    rw [href,Real.exp_neg,Real.exp_log (mul_pos hH (mul_pos hy hr))]
  have hpoly : Pr d p = R*(n 0*phaseX d j v-n 1*phaseW v) ∧
      KWTargetApproximation.Pi d p = R*(n 1*phaseX d j v+n 0*phaseW v) := by
    fin_cases j <;> simp [Pr,KWTargetApproximation.Pi,KWScalarCoordinateBridge.polyRe,
      KWScalarCoordinateBridge.polyIm,KWComplexRootPotential.polynomial,KWComplexRootPotential.factor,
      roots,p,knotPoint,v,phaseX,phaseW,center,Fin.rev,Complex.mul_re,Complex.mul_im] <;>
      constructor <;> ring
  change (_,_) = (p 3*(Real.exp (-reference d j z)*Pr d p),p 3*(Real.exp (-reference d j z)*KWTargetApproximation.Pi d p))
  rw [hex,hpoly.1,hpoly.2]
  apply Prod.ext <;> dsimp only [transverseModel] <;> field_simp [hH.ne',hy.ne',hr.ne'] <;> ring

/-- First-order remainder for the two actual scaled transverse Higgs components
relative to the smooth extension. The same constant works at every angle. -/
theorem static_transverse (b : Fin 2 → ℝ → ℝ) :
    let d := KWFixedProfiles.datum b
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : Fin 2) (t R : ℝ) (n : Fin 3 → ℝ),
      0 < R → R < 1/4 → n ∈ hemisphere →
      let p := knotPoint d j R (t,n)
      ‖(p 3 * (staticBackground d).2 p 1 1, p 3 * (staticBackground d).2 p 1 2) -
        transverseModel d j (R,n)‖ ≤ C*R := by
  let d := KWFixedProfiles.datum b
  obtain ⟨C,hC,bound⟩ := KWBoundaryModel.static_field b
  refine ⟨C,hC,?_⟩
  intro j t R n hR hsmall hn
  let p := knotPoint d j R (t,n)
  have hd : d.a = 4 := rfl
  have hr := KWKnotJetAssembly.knot_point_radius d j R (t,n) hR hn
  have hy : 0 < p 3 := mul_pos hR hn.2
  have hyr : p 3 ≤ R := hr ▸ KWKnotJetGeometry.height_le_distance d j p hy
  have hh := bound j p hy (by change distance d j (knotPoint d j R (t,n)) < _; rwa [hr])
  change ‖KWA3EuclideanCoordinates.euclideanState (correctionValue _ p)‖ ≤ C*(p 3/distance d j p) at hh
  have hrp : distance d j p = R := hr
  rw [hrp] at hh
  have coeff (k : Fin 3) :
      |p 3*(staticBackground d).2 p 1 k - p 3*(KWBoundaryModel.model d j).2 p 1 k| ≤ C*R := by
    have hcoord := (PiLp.norm_apply_le (KWA3EuclideanCoordinates.euclideanState
      (correctionValue (subtractCorrection (staticBackground d) (KWBoundaryModel.model d j)) p))
      (false,1,k)).trans hh
    rw [← mul_sub,abs_mul,abs_of_pos hy]
    change p 3 * |_ - _| ≤ _
    calc
      _ ≤ p 3*(C*(p 3/R)) := mul_le_mul_of_nonneg_left hcoord hy.le
      _ ≤ p 3*C := mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC ((div_le_one hR).mpr hyr)) hy.le
      _ ≤ C*R := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hyr hC
  dsimp only
  rw [agrees d (by rw [hd]; norm_num) j t R n hR (by rw [hd]; linarith) hn]
  exact max_le (coeff 1) (coeff 2)

/-- The leading transverse trace of the straight solution holds along moving rays,
including sequences whose limiting direction lies on the equator. -/
theorem static_trace (b : Fin 2 → ℝ → ℝ) (j : Fin 2) (t R : ℕ → ℝ)
    (n : ℕ → Fin 3 → ℝ) (n₀ : Fin 3 → ℝ)
    (hr : Filter.Tendsto R Filter.atTop (nhds 0)) (hpos : ∀ k, 0 < R k)
    (hn : Filter.Tendsto n Filter.atTop (nhds n₀)) (hhem : ∀ k, n k ∈ hemisphere) :
    let d := KWFixedProfiles.datum b
    Filter.Tendsto (fun k =>
      let p := knotPoint d j (R k) (t k,n k)
      (p 3 * (staticBackground d).2 p 1 1, p 3 * (staticBackground d).2 p 1 2))
      Filter.atTop (nhds (transverseModel d j (0,n₀))) := by
  let d := KWFixedProfiles.datum b
  let field := fun k : ℕ =>
    let p := knotPoint d j (R k) (t k,n k)
    (p 3 * (staticBackground d).2 p 1 1, p 3 * (staticBackground d).2 p 1 2)
  let trace := fun k => transverseModel d j (R k,n k)
  have hd : d.a = 4 := rfl
  have ht : Filter.Tendsto trace Filter.atTop (nhds (transverseModel d j (0,n₀))) :=
    (smooth_at_front d (by rw [hd]; norm_num) j n₀).continuousAt.tendsto.comp (hr.prodMk_nhds hn)
  obtain ⟨C,_,bound⟩ := static_transverse b
  have hu : Filter.Tendsto (fun k => C*R k) Filter.atTop (nhds 0) := by
    simpa using hr.const_mul C
  have he : Filter.Tendsto (fun k => field k-trace k) Filter.atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => norm_nonneg _)) _ hu
    filter_upwards [hr.eventually_lt_const (by norm_num : (0:ℝ) < 1/4)] with k hk
    exact bound j (t k) (R k) (n k) (hpos k) hk (hhem k)
  simpa [sub_add_cancel] using he.add ht

end KWBoundaryCorner
