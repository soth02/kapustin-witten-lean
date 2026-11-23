import KnotValueOrdinary
import KnotEquation

/-! The flat-face trace on a punctured knot half-ball is derived from the
ordinary value estimate. No angular lower bound or boundary extension of U
is imposed, and the central omitted point is handled by the pole comparison. -/
set_option autoImplicit false
noncomputable section
namespace KWKnotValueBoundary
open KWTargetPerturbation KWTargetApproximation KWTargetBoundary KWMinimumTarget
open KWTargetOrdinaryBound KWKnotValue KWKnotValueGeometry KWKnotValueOrdinary
open KWKnotBarrierDomain Filter Set
open scoped Topology

theorem boundary_map_continuous : Continuous (fun p : KWCoordinateLaplacian.Point =>
    boundaryPoint (spatialPoint p)) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [boundaryPoint,spatialPoint] <;> fun_prop

theorem planar_continuous (d : Data) (j : Fin 2) :
    Continuous (fun p : KWCoordinateLaplacian.Point =>
      planarDistance d j (boundaryPoint (spatialPoint p))) := by
  change Continuous (fun p : KWCoordinateLaplacian.Point =>
    Real.sqrt ((p.1-center d j)^2+p.2.1^2))
  fun_prop

theorem own_positive_on_bottom (d : Data) (j : Fin 2) (q : KWCoordinateLaplacian.Point)
    (hy : q.2.2 = 0) (hne : q ≠ origin (center d j)) :
    0 < planarDistance d j (boundaryPoint (spatialPoint q)) := by
  apply Real.sqrt_pos.mpr
  change 0 < (q.1-center d j)^2+q.2.1^2
  by_contra hn
  have hx : q.1 = center d j := by nlinarith [sq_nonneg (q.1-center d j),sq_nonneg q.2.1]
  have hw : q.2.1 = 0 := by nlinarith [sq_nonneg (q.1-center d j),sq_nonneg q.2.1]
  apply hne
  exact Prod.ext hx (Prod.ext hw hy)

theorem bottom_trace (d : Data) (ha : 0 < d.a) (hs : ScalarData d)
    (j : Fin 2) (r : ℝ) (hr : 0 < r) (hra : r ≤ d.a/4)
    (q : KWCoordinateLaplacian.Point) (hq : q ∈ frontier (halfBall (center d j) r))
    (hy : q.2.2 = 0) (hne : q ≠ origin (center d j)) :
    Tendsto (reducedSpatial d j) (𝓝[halfBall (center d j) r] q) (𝓝 0) := by
  let Ω := halfBall (center d j) r
  let b := fun p : KWCoordinateLaplacian.Point => boundaryPoint (spatialPoint p)
  let distRoot := fun p : KWCoordinateLaplacian.Point => rootDistance d (b p)
  have hqR : distance d j (spatialPoint q) ≤ d.a/4 := by
    have hf := (frontier_facts (center d j) r q hq).2.1
    have he := radius_square (center d j) q
    have hn : 0 ≤ radius (center d j) q := Real.sqrt_nonneg _
    change radius (center d j) q ≤ _
    have hh : radius (center d j) q ≤ r := by nlinarith
    exact hh.trans hra
  have hown := own_positive_on_bottom d j q hy hne
  have hother := ha.trans_le (other_factor_lower d ha j (spatialPoint q) hqR)
  have hdist : 0 < distRoot q := by
    dsimp [distRoot,b]
    rw [root_distance_near d ha j (spatialPoint q) hqR]
    exact hown
  have hdistcont : Continuous distRoot :=
    (KWA3ScalarCompactJets.root_distance_continuous d).comp boundary_map_continuous
  have ht : Tendsto (fun p : KWCoordinateLaplacian.Point => p.2.2/distRoot p)
      (𝓝[Ω] q) (𝓝 0) := by
    have hh := (continuous_snd.snd.continuousAt.div hdistcont.continuousAt hdist.ne').tendsto
    simpa only [Pi.div_apply,hy,zero_div] using hh.mono_left (nhdsWithin_le_nhds : 𝓝[Ω] q ≤ 𝓝 q)
  obtain ⟨cv,hcv,_hcv4,C,hC,hvalue⟩ := KWScalarCollarValue.thin_value_clause d hs
    (3/2:ℝ) (by norm_num) (by norm_num)
  have hthin : ∀ᶠ p in 𝓝[Ω] q, p.2.2/distRoot p < cv :=
    ht.eventually (eventually_lt_nhds hcv)
  have hdpos : ∀ᶠ p in 𝓝[Ω] q, 0 < distRoot p :=
    (hdistcont.continuousAt.eventually (eventually_gt_nhds hdist)).filter_mono nhdsWithin_le_nhds
  have hpow : Tendsto (fun p : KWCoordinateLaplacian.Point => C*(p.2.2/distRoot p)^(3/2:ℝ))
      (𝓝[Ω] q) (𝓝 0) := by
    have hh := (tendsto_const_nhds (x := C)).mul
      ((Real.continuousAt_rpow_const 0 (3/2) (Or.inr (by norm_num))).tendsto.comp ht)
    simpa using hh
  have hV : Tendsto (fun p : KWCoordinateLaplacian.Point => ordinaryRemainder d (b p) p.2.2)
      (𝓝[Ω] q) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro eps heps
    have he := hpow.eventually (eventually_lt_nhds heps)
    filter_upwards [he,hthin,hdpos,eventually_mem_nhdsWithin] with p hep hp hd hpΩ
    have hval := hvalue (b p) p.2.2 hpΩ.1 ((div_lt_iff₀ hd).mp hp)
    simpa [Real.dist_eq] using hval.trans_lt hep
  have hRcont : Continuous (fun p : KWCoordinateLaplacian.Point => distance d j (spatialPoint p)) :=
    radius_continuous (center d j)
  have hReq : distance d j (spatialPoint q) = planarDistance d j (b q) := by
    have he := distance_decomposition d j (spatialPoint q)
    have hnonneg : 0 ≤ distance d j (spatialPoint q) := Real.sqrt_nonneg _
    change _ = _^2+q.2.2^2 at he
    rw [hy] at he
    nlinarith
  have hquot : ContinuousAt (fun p : KWCoordinateLaplacian.Point =>
      distance d j (spatialPoint p)/planarDistance d j (b p)) q :=
    hRcont.continuousAt.div (planar_continuous d j).continuousAt hown.ne'
  have hquotval : distance d j (spatialPoint q)/planarDistance d j (b q) = 1 := by
    rw [hReq,div_self hown.ne']
  have hlog : Tendsto (fun p : KWCoordinateLaplacian.Point =>
      Real.log (distance d j (spatialPoint p)/planarDistance d j (b p))) (𝓝[Ω] q) (𝓝 0) := by
    have hh := (hquot.log (by rw [hquotval]; norm_num)).tendsto
    simpa only [hquotval,Real.log_one] using hh.mono_left (nhdsWithin_le_nhds : 𝓝[Ω] q ≤ 𝓝 q)
  have heq : reducedSpatial d j =ᶠ[𝓝[Ω] q]
      (fun p => ordinaryRemainder d (b p) p.2.2-
        Real.log (distance d j (spatialPoint p)/planarDistance d j (b p))) := by
    have hone : ∀ᶠ p in 𝓝[Ω] q, 0 < planarDistance d j (b p) :=
      ((planar_continuous d j).continuousAt.eventually (eventually_gt_nhds hown)).filter_mono nhdsWithin_le_nhds
    have hothe : ∀ᶠ p in 𝓝[Ω] q, 0 < planarDistance d (Fin.rev j) (b p) :=
      ((planar_continuous d (Fin.rev j)).continuousAt.eventually (eventually_gt_nhds hother)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hone,hothe,eventually_mem_nhdsWithin] with p hp ho hpΩ
    exact ordinary_identity d j (spatialPoint p) hpΩ.1 hp ho
  have hdifference : Tendsto (fun p => ordinaryRemainder d (b p) p.2.2-
      Real.log (distance d j (spatialPoint p)/planarDistance d j (b p)))
      (𝓝[Ω] q) (𝓝 0) := by simpa using hV.sub hlog
  exact hdifference.congr' heq.symm

end KWKnotValueBoundary
