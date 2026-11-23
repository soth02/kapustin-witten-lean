import Bridge347
import HGradAmp338

/-! Job kernel-root-hgrad-gin-r2-repair-lean-347: discharge of `LAP337 d` (GInReg337.lean:95-99)
from 299 Steps 1-3, 7, modulo one narrower named identity Prop `DELTA347 d` (the second-order
split `lap h = lap U - lap u2` and the model equation FT3 for `u2`). S1 <-> lap bridge: Bridge347.
FT1, FT2/FT5, FT6, the exp inequality and the Step 7 assembly are kernel-checked here.
Interface: `GInCl` (337) is `KWHGradAmp338.GIn` literally, and AMP is imported from 338. -/

set_option autoImplicit false

noncomputable section

namespace KWHGradGIn347
open KWTargetPerturbation KWTargetApproximation KWMinimumTarget KWRootL1eAdapter247
open KWRootL1fGap254 KWRootTailDecaySat266 KWRootTailDecayHGrad289 KWHGradGT313 KWHGradGIn337

/-! Interface with the accepted sibling 338 (cross-branch obligation). -/

theorem gincl_iff_gin338 (d : Data) : GInCl d ↔ KWHGradAmp338.GIn d := Iff.rfl

theorem amp_iff_amp338 (d : Data) : AMP d ↔ KWHGradAmp338.AMP d := Iff.rfl

/-! The exp inequality of 299 Step 7. -/

theorem abs_exp_sub_one_le (t : ℝ) : |Real.exp t - 1| ≤ |t| * Real.exp |t| := by
  have h1 := Real.add_one_le_exp t
  have h2 := Real.add_one_le_exp (-t)
  have hpos := Real.exp_pos t
  have h3 : Real.exp t - 1 ≤ t * Real.exp t := by
    have : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  rcases le_or_lt 0 t with ht | ht
  · rw [abs_of_nonneg ht, abs_of_nonneg (by linarith)]; exact h3
  · have hle : Real.exp t ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 ht.le
    rw [abs_of_neg ht, abs_of_nonpos (by linarith)]
    have : 1 ≤ Real.exp (-t) := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)
    nlinarith

theorem abs_one_sub_exp_le (h : ℝ) : |1 - Real.exp (-2 * h)| ≤ 2 * |h| * Real.exp (2 * |h|) := by
  have := abs_exp_sub_one_le (-2 * h)
  rw [abs_sub_comm] at this
  have e : |(-2 * h)| = 2 * |h| := by rw [abs_mul]; norm_num
  rwa [e] at this

/-! FT1: the potential at the two roots. -/

theorem potential_roots (d : Data) (q : Point) :
    KWPolynomialKWReconstruction.potential (roots d) (KWScalarCoordinateBridge.spatialPoint q) =
      ((q 1 - d.a) ^ 2 + q 2 ^ 2) * ((q 1 + d.a) ^ 2 + q 2 ^ 2) := by
  simp [KWPolynomialKWReconstruction.potential, KWPhysicalJetGeometry.planarPotential, roots,
    KWScalarCoordinateBridge.spatialPoint]

/-! Step 7 core: FT2, FT5 (in the form `f ≥ y r^2`), FT6 (`f ≥ y |z|^2`). -/

theorem step7_abstract (s f P E y a h A r : ℝ) (hy : 0 < y) (hs0 : 0 ≤ s) (hfs : y * s ≤ f)
    (hfr : y * r ^ 2 ≤ f) (hr : 0 < r) (hSP : |s ^ 2 - P| ≤ 3 * a ^ 2 * r ^ 2) (hE0 : 0 < E)
    (hE1 : |1 - E| ≤ 2 * |h| * Real.exp (2 * |h|)) (hE2 : E ≤ Real.exp (2 * |h|)) (hh : |h| ≤ A) :
    y ^ 2 * |(s ^ 2 - P * E) / f ^ 2| ≤ Real.exp (2 * A) * (2 * |h| + 3 * (a ^ 2 / r ^ 2)) := by
  have hr0 : 0 < r ^ 2 := pow_pos hr 2
  have hys : 0 ≤ y * s := mul_nonneg hy.le hs0
  have hyr : 0 ≤ y * r ^ 2 := mul_nonneg hy.le hr0.le
  have hf0 : 0 < f := lt_of_lt_of_le (mul_pos hy hr0) hfr
  have hf2 : 0 < f ^ 2 := pow_pos hf0 2
  have hnum : |s ^ 2 - P * E| ≤ s ^ 2 * |1 - E| + E * |s ^ 2 - P| := by
    have e : s ^ 2 - P * E = s ^ 2 * (1 - E) + E * (s ^ 2 - P) := by ring
    rw [e]
    calc _ ≤ |s ^ 2 * (1 - E)| + |E * (s ^ 2 - P)| := abs_add _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg s), abs_of_pos hE0]
  have hT : 3 * (a ^ 2 / r ^ 2) * r ^ 2 = 3 * a ^ 2 := by field_simp
  have hT0 : 0 ≤ 3 * (a ^ 2 / r ^ 2) := mul_nonneg (by norm_num) (div_nonneg (sq_nonneg a) hr0.le)
  have hA1 : y ^ 2 * s ^ 2 ≤ f ^ 2 := by
    calc y ^ 2 * s ^ 2 = (y * s) * (y * s) := by ring
      _ ≤ f * f := mul_self_le_mul_self hys hfs
      _ = f ^ 2 := by ring
  have hA2 : y ^ 2 * r ^ 2 * r ^ 2 ≤ f ^ 2 := by
    calc y ^ 2 * r ^ 2 * r ^ 2 = (y * r ^ 2) * (y * r ^ 2) := by ring
      _ ≤ f * f := mul_self_le_mul_self hyr hfr
      _ = f ^ 2 := by ring
  have hB1 : y ^ 2 * (s ^ 2 * |1 - E|) ≤ f ^ 2 * |1 - E| := by
    calc y ^ 2 * (s ^ 2 * |1 - E|) = (y ^ 2 * s ^ 2) * |1 - E| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hA1 (abs_nonneg _)
  have hET : 0 ≤ E * (3 * (a ^ 2 / r ^ 2)) := mul_nonneg hE0.le hT0
  have hB2 : y ^ 2 * (E * |s ^ 2 - P|) ≤ f ^ 2 * (E * (3 * (a ^ 2 / r ^ 2))) := by
    calc y ^ 2 * (E * |s ^ 2 - P|) ≤ y ^ 2 * (E * (3 * a ^ 2 * r ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSP hE0.le) (sq_nonneg y)
      _ = E * (3 * (a ^ 2 / r ^ 2) * r ^ 2) * (y ^ 2 * r ^ 2) := by rw [hT]; ring
      _ = (E * (3 * (a ^ 2 / r ^ 2))) * (y ^ 2 * r ^ 2 * r ^ 2) := by ring
      _ ≤ (E * (3 * (a ^ 2 / r ^ 2))) * f ^ 2 := mul_le_mul_of_nonneg_left hA2 hET
      _ = _ := by ring
  have h3 : y ^ 2 * |s ^ 2 - P * E| ≤ y ^ 2 * (s ^ 2 * |1 - E| + E * |s ^ 2 - P|) :=
    mul_le_mul_of_nonneg_left hnum (sq_nonneg y)
  have hkey : y ^ 2 * |s ^ 2 - P * E| ≤ f ^ 2 * (|1 - E| + E * (3 * (a ^ 2 / r ^ 2))) := by
    linarith
  have hmono : Real.exp (2 * |h|) ≤ Real.exp (2 * A) := Real.exp_le_exp.2 (by linarith)
  have hexp : |1 - E| + E * (3 * (a ^ 2 / r ^ 2)) ≤ Real.exp (2 * A) * (2 * |h| + 3 * (a ^ 2 / r ^ 2)) := by
    have k1 : 2 * |h| * Real.exp (2 * |h|) ≤ 2 * |h| * Real.exp (2 * A) :=
      mul_le_mul_of_nonneg_left hmono (mul_nonneg (by norm_num) (abs_nonneg h))
    have k2 : E * (3 * (a ^ 2 / r ^ 2)) ≤ Real.exp (2 * A) * (3 * (a ^ 2 / r ^ 2)) :=
      mul_le_mul_of_nonneg_right (le_trans hE2 hmono) hT0
    linarith
  rw [abs_div, abs_of_pos hf2, mul_div_assoc', div_le_iff₀ hf2]
  calc y ^ 2 * |s ^ 2 - P * E| ≤ f ^ 2 * (|1 - E| + E * (3 * (a ^ 2 / r ^ 2))) := hkey
    _ ≤ f ^ 2 * (Real.exp (2 * A) * (2 * |h| + 3 * (a ^ 2 / r ^ 2))) :=
        mul_le_mul_of_nonneg_left hexp hf2.le
    _ = _ := by ring

theorem ft2_bound (x w a r : ℝ) (hx : x ^ 2 ≤ r ^ 2) (hw : w ^ 2 ≤ r ^ 2) (har : a ^ 2 ≤ r ^ 2) :
    |(x ^ 2 + w ^ 2) ^ 2 - ((x - a) ^ 2 + w ^ 2) * ((x + a) ^ 2 + w ^ 2)| ≤ 3 * a ^ 2 * r ^ 2 := by
  have e : (x ^ 2 + w ^ 2) ^ 2 - ((x - a) ^ 2 + w ^ 2) * ((x + a) ^ 2 + w ^ 2) =
      2 * a ^ 2 * (x ^ 2 - w ^ 2) - a ^ 4 := by ring
  rw [e, abs_le]
  have ha2 : 0 ≤ a ^ 2 := sq_nonneg a
  have h1 := mul_le_mul_of_nonneg_left hw ha2
  have h2 := mul_le_mul_of_nonneg_left har ha2
  have h4 := mul_le_mul_of_nonneg_left hx ha2
  have h3 : 0 ≤ a ^ 2 * x ^ 2 := mul_nonneg ha2 (sq_nonneg x)
  have h5 : 0 ≤ a ^ 2 * w ^ 2 := mul_nonneg ha2 (sq_nonneg w)
  have h6 : 0 ≤ a ^ 2 * a ^ 2 := mul_nonneg ha2 ha2
  constructor <;> nlinarith

theorem step7_core (x w y a h A r : ℝ) (hy : 0 < y) (hr : 0 < r) (hr2 : r ^ 2 = x ^ 2 + w ^ 2 + y ^ 2)
    (har : a ^ 2 ≤ r ^ 2) (hh : |h| ≤ A) :
    y ^ 2 * |((x ^ 2 + w ^ 2) ^ 2 - ((x - a) ^ 2 + w ^ 2) * ((x + a) ^ 2 + w ^ 2) * Real.exp (-2 * h)) /
        (y * (x ^ 2 + w ^ 2) + 4 * y ^ 3 / 3) ^ 2| ≤
      Real.exp (2 * A) * (2 * |h| + 3 * (a ^ 2 / r ^ 2)) := by
  have hy3 : 0 < y ^ 3 := pow_pos hy 3
  have hs0 : 0 ≤ x ^ 2 + w ^ 2 := add_nonneg (sq_nonneg x) (sq_nonneg w)
  have hx : x ^ 2 ≤ r ^ 2 := by rw [hr2]; linarith [sq_nonneg w, sq_nonneg y]
  have hw : w ^ 2 ≤ r ^ 2 := by rw [hr2]; linarith [sq_nonneg x, sq_nonneg y]
  have hE2 : Real.exp (-2 * h) ≤ Real.exp (2 * |h|) := Real.exp_le_exp.2 (by linarith [neg_abs_le h])
  refine step7_abstract (x ^ 2 + w ^ 2) (y * (x ^ 2 + w ^ 2) + 4 * y ^ 3 / 3)
    (((x - a) ^ 2 + w ^ 2) * ((x + a) ^ 2 + w ^ 2)) (Real.exp (-2 * h)) y a h A r hy hs0
    (by linarith) (by rw [hr2]; nlinarith) hr (ft2_bound x w a r hx hw har) (Real.exp_pos _)
    (abs_one_sub_exp_le h) hE2 hh

/-- The one further named identity Prop: 299 Step 2 (FT3, the model equation for `u2`) and the
second-order split of `lap` over `hdiff = U - u2` (299 Step 3), every binder guarded. -/
def DELTA347 (d : Data) : Prop :=
  ValidData d → ScalarData d → ScalarEnd d → ∀ q : Point, 0 < q 3 →
    lap (hdiff d) q = lap (U d) q - lap u2pt q ∧
    lap u2pt q = -((q 1 ^ 2 + q 2 ^ 2) ^ 2 * Real.exp (-2 * u2pt q))

theorem u2pt_eq (q : Point) :
    u2pt q = Real.log (q 3 * (q 1 ^ 2 + q 2 ^ 2) + 4 * q 3 ^ 3 / 3) := rfl

/-- 299 Step 3 (FT4): the difference equation in closed form. -/
theorem lap_hdiff_formula (d : Data) (hSD : ScalarData d) (q : Point) (hy : 0 < q 3)
    (hsplit : lap (hdiff d) q = lap (U d) q - lap u2pt q)
    (hFT3 : lap u2pt q = -((q 1 ^ 2 + q 2 ^ 2) ^ 2 * Real.exp (-2 * u2pt q))) :
    lap (hdiff d) q =
      ((q 1 ^ 2 + q 2 ^ 2) ^ 2 - ((q 1 - d.a) ^ 2 + q 2 ^ 2) * ((q 1 + d.a) ^ 2 + q 2 ^ 2) *
        Real.exp (-2 * hdiff d q)) / (q 3 * (q 1 ^ 2 + q 2 ^ 2) + 4 * q 3 ^ 3 / 3) ^ 2 := by
  have hf : 0 < q 3 * (q 1 ^ 2 + q 2 ^ 2) + 4 * q 3 ^ 3 / 3 := by positivity
  have hU := lap_U_S1 d hSD q hy
  rw [potential_roots] at hU
  have hUq : U d q = hdiff d q + u2pt q := by unfold hdiff; ring
  have he2 : Real.exp (-2 * u2pt q) = 1 / (q 3 * (q 1 ^ 2 + q 2 ^ 2) + 4 * q 3 ^ 3 / 3) ^ 2 := by
    rw [u2pt_eq, show -2 * Real.log (q 3 * (q 1 ^ 2 + q 2 ^ 2) + 4 * q 3 ^ 3 / 3) =
      -(Real.log (q 3 * (q 1 ^ 2 + q 2 ^ 2) + 4 * q 3 ^ 3 / 3) +
        Real.log (q 3 * (q 1 ^ 2 + q 2 ^ 2) + 4 * q 3 ^ 3 / 3)) by ring,
      Real.exp_neg, Real.exp_add, Real.exp_log hf]
    field_simp
    ring
  have heU : Real.exp (-2 * U d q) = Real.exp (-2 * hdiff d q) * Real.exp (-2 * u2pt q) := by
    rw [hUq, ← Real.exp_add]; ring_nf
  rw [hsplit, hU, hFT3, heU, he2]
  field_simp
  ring

/-- 299 Step 7 in Lean: `LAP337 d` from `DELTA347 d` under the consumer's guards. -/
theorem lap337_of_delta (d : Data) (hV : ValidData d) (hSE : ScalarEnd d) (hD : DELTA347 d) :
    LAP337 d := by
  intro hSD R₀ A h4 hA hpt
  have ha : 0 < d.a := hV.1
  have hR0 : 0 < R₀ := by linarith
  refine ⟨Real.exp (2 * A) * (8 * A + 48), fun p hy hr q hq => ?_⟩
  obtain ⟨hq3, hrq⟩ := ball_geom p q hy hq
  have hqy : 0 < q 3 := by linarith
  have hrp : 0 < radp p := by linarith
  have hrqR : R₀ ≤ radp q := by linarith
  have hrq0 : 0 < radp q := by linarith
  obtain ⟨hsplit, hFT3⟩ := hD hV hSD hSE q hqy
  have hform := lap_hdiff_formula d hSD q hqy hsplit hFT3
  have hrq2 : radp q ^ 2 = q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by
    unfold radp KWScalarEnd124.rad
    rw [Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))]
  have har : d.a ^ 2 ≤ radp q ^ 2 := by
    have := mul_self_le_mul_self ha.le (by linarith : d.a ≤ radp q); nlinarith
  have hhq := hpt q hqy hrqR
  have hAR : A * R₀ / radp q ≤ A := by
    rw [div_le_iff₀ hrq0]; nlinarith
  have hcore := step7_core (q 1) (q 2) (q 3) d.a (hdiff d q) A (radp q) hqy hrq0 hrq2 har
    (le_trans hhq hAR)
  rw [← hform] at hcore
  -- transport from q to p
  have hp3 : p 3 ^ 2 ≤ 4 * q 3 ^ 2 := by
    have := mul_self_le_mul_self (by linarith : (0:ℝ) ≤ p 3 / 2) hq3; nlinarith
  have hh2 : |hdiff d q| ≤ 2 * A * (R₀ / radp p) := by
    have : A * R₀ / radp q ≤ A * R₀ / (radp p / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg hA hR0.le) (half_pos hrp) hrq
    calc _ ≤ A * R₀ / radp q := hhq
      _ ≤ A * R₀ / (radp p / 2) := this
      _ = _ := by ring
  have ha2 : d.a ^ 2 / radp q ^ 2 ≤ 4 * (d.a ^ 2 / radp p ^ 2) := by
    have hsq : (radp p / 2) ^ 2 ≤ radp q ^ 2 := by
      calc (radp p / 2) ^ 2 = (radp p / 2) * (radp p / 2) := by ring
        _ ≤ radp q * radp q := mul_self_le_mul_self (half_pos hrp).le hrq
        _ = radp q ^ 2 := by ring
    have : d.a ^ 2 / radp q ^ 2 ≤ d.a ^ 2 / (radp p / 2) ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (half_pos hrp) 2) hsq
    calc _ ≤ _ := this
      _ = _ := by ring
  have hrate : rate d (2 * R₀) p = 2 * (R₀ / radp p) + d.a ^ 2 / radp p ^ 2 := by
    unfold rate radp; ring
  rw [hrate]
  have hE : 0 < Real.exp (2 * A) := Real.exp_pos _
  have hL0 : 0 ≤ |lap (hdiff d) q| := abs_nonneg _
  have hu : 0 ≤ R₀ / radp p := div_nonneg hR0.le hrp.le
  have hv : 0 ≤ d.a ^ 2 / radp p ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
  have step1 : p 3 ^ 2 * |lap (hdiff d) q| ≤ 4 * (q 3 ^ 2 * |lap (hdiff d) q|) := by
    have := mul_le_mul_of_nonneg_right hp3 hL0; linarith
  have k1 : 2 * |hdiff d q| ≤ 2 * (2 * A * (R₀ / radp p)) := by linarith
  have k2 : 3 * (d.a ^ 2 / radp q ^ 2) ≤ 3 * (4 * (d.a ^ 2 / radp p ^ 2)) := by linarith
  have step2 : q 3 ^ 2 * |lap (hdiff d) q| ≤ Real.exp (2 * A) *
      (2 * (2 * A * (R₀ / radp p)) + 3 * (4 * (d.a ^ 2 / radp p ^ 2))) :=
    le_trans hcore (mul_le_mul_of_nonneg_left (by linarith) hE.le)
  have k3 := mul_nonneg hE.le (mul_nonneg hA hv)
  have k4 := mul_nonneg hE.le hu
  have e : Real.exp (2 * A) * (8 * A + 48) * (2 * (R₀ / radp p) + d.a ^ 2 / radp p ^ 2) =
      4 * (Real.exp (2 * A) * (2 * (2 * A * (R₀ / radp p)) + 3 * (4 * (d.a ^ 2 / radp p ^ 2)))) +
      (8 * (Real.exp (2 * A) * (A * (d.a ^ 2 / radp p ^ 2))) + 96 * (Real.exp (2 * A) * (R₀ / radp p))) := by
    ring
  rw [e]; linarith

/-- Card (b): `GIn d` (337 form, with ScalarEnd in the binder list) from `DELTA347 d`. -/
theorem gin_of_delta (d : Data) (hD : DELTA347 d) : GIn d := fun hV hSD hSE =>
  gin_of_lap d (lap337_of_delta d hV hSE hD) hV hSD hSE

/-- Card (b) at the 338 interface: `KWHGradAmp338.GIn d` literally. -/
theorem gin338_of_delta (d : Data) (hV : ValidData d) (hSD : ScalarData d) (hSE : ScalarEnd d)
    (hD : DELTA347 d) : KWHGradAmp338.GIn d :=
  (gincl_iff_gin338 d).1 (gin_of_delta d hD hV hSD hSE)

/-- Card (c) export: `HGRAD d` from the guards, `GT231` and `DELTA347 d`; AMP imported from 338
`amp_of_scalarEnd` (not re-proved, not a binder). -/
theorem hgrad_of_scalarEnd_delta (d : Data) (hV : ValidData d) (hSD : ScalarData d)
    (hSE : ScalarEnd d) (hGT : GT231) (hD : DELTA347 d) : HGRAD d :=
  hgrad_of_lap d hV hSD hSE hGT (lap337_of_delta d hV hSE hD)
    ((amp_iff_amp338 d).2 (KWHGradAmp338.amp_of_scalarEnd d hV hSD hSE))

/-- Consumer: `tailDecay_of_hgrad_core` (HGrad289.lean:183). -/
theorem tailDecay_of_scalarEnd_delta (d : Data) (hV : ValidData d) (hSD : ScalarData d)
    (hSE : ScalarEnd d) (hGT : GT231) (hD : DELTA347 d) : TailDecay d :=
  tailDecay_of_hgrad_core d (hgrad_of_scalarEnd_delta d hV hSD hSE hGT hD)

end KWHGradGIn347
