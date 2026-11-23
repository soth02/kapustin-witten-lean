import Patch677
set_option autoImplicit false
noncomputable section
namespace KWHBar677
open KWCoordinateLaplacian KWTargetApproximation KWMinimumTarget KWScalarEnd124
open Filter Set
open scoped Topology

/-- Only S3 is used; the coefficient is allowed to vary independently of S2. -/
theorem planar_of_s3 (d : Data) (hs : S3 d) (ha : 0 < d.a) (C : ℝ) (hC : 2*d.a ≤ C)
    (q : Point) (hy : q.2.2 = 0) (hr : 4*d.a < rad q.1 q.2.1 q.2.2) :
    ∀ᶠ p in 𝓝 q, 0 < p.2.2 →
      d.scalar p - (u2 p.1 p.2.1 p.2.2 +
        (C / rad p.1 p.2.1 p.2.2 - 3*d.a^2/rad p.1 p.2.1 p.2.2^2)) < 0 ∧
      (u2 p.1 p.2.1 p.2.2 -
        (C / rad p.1 p.2.1 p.2.2 - 3*d.a^2/rad p.1 p.2.1 p.2.2^2)) - d.scalar p < 0 := by
  have hr0 : 0 < rad q.1 q.2.1 q.2.2 := by linarith
  have hrs := rad_sq q.1 q.2.1 q.2.2
  have hy2 : q.2.2^2 = 0 := by rw [hy]; norm_num
  rw [hy2, add_zero] at hrs
  have ht : 0 < q.1^2+q.2.1^2 := by nlinarith
  have hat : d.a^2 < q.1^2+q.2.1^2 := by nlinarith
  have hb0 := (boundaryModulus_bounds d ![0,q.1,q.2.1] hat).1
  have hb : 0 < boundaryModulus d ![0,q.1,q.2.1] := by dsimp at hb0; linarith
  have hd := scalar_difference_limit d hs q hy hb ht
  have hg : ContinuousAt (fun p : Point =>
      C / rad p.1 p.2.1 p.2.2 - 3*d.a^2/rad p.1 p.2.1 p.2.2^2) q := by
    exact (continuousAt_const.div rad_continuous.continuousAt hr0.ne').sub
      (continuousAt_const.div (rad_continuous.continuousAt.pow 2) (pow_ne_zero 2 hr0.ne'))
  have hlim := hd.abs.sub (hg.tendsto.mono_left nhdsWithin_le_nhds)
  have hneg : |Real.log (boundaryModulus d ![0,q.1,q.2.1]) - Real.log (q.1^2+q.2.1^2)| -
      (C / rad q.1 q.2.1 q.2.2 - 3*d.a^2/rad q.1 q.2.1 q.2.2^2) < 0 := by
    have hbound := planar_log_bound d q ha hy hr
    have hmargin := planar_margin d.a C _ ha hC hr
    linarith
  have he := eventually_nhdsWithin_iff.mp (hlim.eventually (eventually_lt_nhds hneg))
  filter_upwards [he] with p hp
  intro hyp
  have h := hp hyp
  have hlo := neg_abs_le (d.scalar p-u2 p.1 p.2.1 p.2.2)
  have hhi := le_abs_self (d.scalar p-u2 p.1 p.2.1 p.2.2)
  constructor <;> linarith

theorem l3planar : L3planar := by
  intro d M hs ha hM _hS2 q hy hr
  have hl : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hc : 2*d.a ≤ 4*d.a*(M+Real.log 4+1) := by nlinarith
  exact (planar_of_s3 d hs.2.2.2 ha _ hc q hy hr).mono (fun _ h hy _ => h hy)

/-- C2's predeclared smaller constant still gives the same planar conclusion. -/
theorem planar_no_plus_one (d : Data) (hs : S3 d) (ha : 0 < d.a) (M : ℝ) (hM : 0 ≤ M)
    (q : Point) (hy : q.2.2 = 0) (hr : 4*d.a < rad q.1 q.2.1 q.2.2) :
    ∀ᶠ p in 𝓝 q, 0 < p.2.2 →
      d.scalar p - (u2 p.1 p.2.1 p.2.2 +
        (4*d.a*(M+Real.log 4) / rad p.1 p.2.1 p.2.2 - 3*d.a^2/rad p.1 p.2.1 p.2.2^2)) < 0 ∧
      (u2 p.1 p.2.1 p.2.2 -
        (4*d.a*(M+Real.log 4) / rad p.1 p.2.1 p.2.2 - 3*d.a^2/rad p.1 p.2.1 p.2.2^2)) - d.scalar p < 0 := by
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 4)
  norm_num at hl
  exact planar_of_s3 d hs ha _ (by nlinarith) q hy hr

theorem l3_of_sphere (hs : L3sphere) : KWHBarRoute659.L3 :=
  L3_of_planar_sphere l3planar hs

end KWHBar677
