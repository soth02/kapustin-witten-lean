import B557Sound
import DZBg0P
set_option autoImplicit false
open scoped Matrix BigOperators
namespace CPhysZeroLowerCoefficientCheck602
noncomputable def sumP : {n : ℕ} → (Fin n → List ℤ) → List ℤ
  | 0, _ => []
  | n+1, f => B557.padd (f 0) (sumP (fun i : Fin n => f i.succ))
theorem sumP_eval {n : ℕ} (f : Fin n → List ℤ) (t : ℝ) :
    B557.pev (sumP f) t = ∑ i, B557.pev (f i) t := by
  induction n with
  | zero => simp [sumP]
  | succ n ih => simp only [sumP, B557.pev_padd, Fin.sum_univ_succ, ih]
noncomputable def bp : List ℤ := [1, 0, -1]
noncomputable def rp : List ℤ := [1, 0, 1]
noncomputable def kp : List ℤ := [3, 0, 10, 0, 3]
noncomputable def tp : List ℤ := [0, 1]
noncomputable def d : List ℤ := [0, 6, 0, 26, 0, 26, 0, 6]
noncomputable def dp : List ℤ := [6, 0, 78, 0, 130, 0, 42]
noncomputable def nr : Fin 24 → Fin 4 → List ℤ := ![![[0, -6, 0, -14, 0, 14, 0, 6, 0], [0, 0, -24, 0, -80, 0, -24, 0, 0], [-12, 0, 48, 0, -72, 0, 48, 0, -12], [0, 24, 0, -72, 0, 72, 0, -24, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 12, 0, -36, 0, 36, 0, -12, 0], [-6, 0, 24, 0, -36, 0, 24, 0, -6], [6, 0, 48, 0, 20, 0, 48, 0, 6], [0, -18, 0, -42, 0, 42, 0, 18, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 6, 0, 14, 0, -14, 0, -6, 0], [0, -24, 0, 72, 0, -72, 0, 24, 0], [-12, 0, 48, 0, -72, 0, 48, 0, -12]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[6, 0, -24, 0, 36, 0, -24, 0, 6], [0, 12, 0, -36, 0, 36, 0, -12, 0], [0, -18, 0, -42, 0, 42, 0, 18, 0], [-6, 0, -72, 0, -100, 0, -72, 0, -6]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[-6, 0, 24, 0, -36, 0, 24, 0, -6], [0, -12, 0, 36, 0, -36, 0, 12, 0], [0, 18, 0, 42, 0, -42, 0, -18, 0], [6, 0, 72, 0, 100, 0, 72, 0, 6]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 12, 0, -36, 0, 36, 0, -12, 0], [-6, 0, 24, 0, -36, 0, 24, 0, -6], [6, 0, 48, 0, 20, 0, 48, 0, 6], [0, -18, 0, -42, 0, 42, 0, 18, 0]]]
noncomputable def nrp : Fin 24 → Fin 4 → List ℤ := ![![[-6, 0, -42, 0, 70, 0, 42, 0], [0, -48, 0, -320, 0, -144, 0, 0], [0, 96, 0, -288, 0, 288, 0, -96], [24, 0, -216, 0, 360, 0, -168, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[12, 0, -108, 0, 180, 0, -84, 0], [0, 48, 0, -144, 0, 144, 0, -48], [0, 96, 0, 80, 0, 288, 0, 48], [-18, 0, -126, 0, 210, 0, 126, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [6, 0, 42, 0, -70, 0, -42, 0], [-24, 0, 216, 0, -360, 0, 168, 0], [0, 96, 0, -288, 0, 288, 0, -96]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, -48, 0, 144, 0, -144, 0, 48], [12, 0, -108, 0, 180, 0, -84, 0], [-18, 0, -126, 0, 210, 0, 126, 0], [0, -144, 0, -400, 0, -432, 0, -48]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 48, 0, -144, 0, 144, 0, -48], [-12, 0, 108, 0, -180, 0, 84, 0], [18, 0, 126, 0, -210, 0, -126, 0], [0, 144, 0, 400, 0, 432, 0, 48]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]],
  ![[12, 0, -108, 0, 180, 0, -84, 0], [0, 48, 0, -144, 0, 144, 0, -48], [0, 96, 0, 80, 0, 288, 0, 48], [-18, 0, -126, 0, 210, 0, 126, 0]]]
noncomputable def xl : Fin 4 → Fin 24 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0, 0, 0]]
noncomputable def gamma : Fin 4 → Fin 4 → ℤ := ![![1, 0, 0, 0],
  ![0, 1, 0, 0],
  ![0, 0, 2, 0],
  ![0, 0, 0, 2]]
noncomputable def ggram : Fin 4 → Fin 4 → ℤ := ![![0, 0, 0, 0],
  ![0, 4, 0, 0],
  ![0, 0, 8, 0],
  ![0, 0, 0, 32]]
noncomputable def hs : Fin 4 → Fin 4 → List ℤ := ![![[173, 211, -5035, 17164, -22799, 7991, 5543, -2080, 523, -3636, 1945], [-16, 1061, -5918, 12649, -14241, 13928, -13091, 4240, 3522, -2134], [30, -1942, 8711, -11198, -2211, 17239, -12681, -6492, 14808, -6264], [0]],
  ![[-16, 1061, -5918, 12649, -14241, 13928, -13091, 4240, 3522, -2134], [-7, 347, -339, -3271, 5817, -2683, 4080, -9230, 5105], [156, -674, -1209, 2863, 2829, -9609, 4342, 6332, -5128], [0]],
  ![[30, -1942, 8711, -11198, -2211, 17239, -12681, -6492, 14808, -6264], [156, -674, -1209, 2863, 2829, -9609, 4342, 6332, -5128], [-159, 1411, -3949, 4458, 6426, -10071, -8716, 8127, 2439], [0]],
  ![[0], [0], [0], [249, -562, 241, 183, -228, -431, -305, 98, 677]]]
noncomputable def hsp : Fin 4 → Fin 4 → List ℤ := ![![[211, -10070, 51492, -91196, 39955, 33258, -14560, 4184, -32724, 19450], [1061, -11836, 37947, -56964, 69640, -78546, 29680, 28176, -19206], [-1942, 17422, -33594, -8844, 86195, -76086, -45444, 118464, -56376], [0]],
  ![[1061, -11836, 37947, -56964, 69640, -78546, 29680, 28176, -19206], [347, -678, -9813, 23268, -13415, 24480, -64610, 40840], [-674, -2418, 8589, 11316, -48045, 26052, 44324, -41024], [0]],
  ![[-1942, 17422, -33594, -8844, 86195, -76086, -45444, 118464, -56376], [-674, -2418, 8589, 11316, -48045, 26052, 44324, -41024], [1411, -7898, 13374, 25704, -50355, -52296, 56889, 19512], [0]],
  ![[0], [0], [0], [-562, 482, 549, -912, -2155, -1830, 686, 5416]]]
noncomputable def xn (n : Fin 24 → Fin 4 → List ℤ) (a b : Fin 4) : List ℤ :=
  sumP (fun i => B557.psc (xl a i) (n i b))
noncomputable def nn (a b : Fin 4) : List ℤ :=
  sumP (fun i => B557.pmul (nr i a) (nr i b))
noncomputable def delta (a : Fin 4) : List ℤ := if a = 0 then [1] else [1,-1]
noncomputable def mc (a b : Fin 4) : List ℤ :=
  B557.padd (B557.psc 800 (nn a b)) (B557.padd (B557.psc (-800) (B557.pmul bp (B557.psub (B557.pmul d (xn nrp a b)) (B557.pmul dp (xn nr a b))))) (B557.padd (B557.psc (-16 * gamma a b) (B557.padd (B557.psc 2 (B557.pmul (B557.pmul (B557.pmul tp tp) (B557.pmul bp bp)) (B557.pmul kp kp))) (B557.psc 2 (B557.pmul (B557.pmul (B557.pmul bp bp) (B557.pmul kp kp)) (B557.pmul rp rp))))) (B557.padd (B557.psc (-32 * ggram a b) (B557.pmul (B557.pmul (B557.pmul tp tp) (B557.pmul kp kp)) (B557.pmul rp rp))) (B557.psc (-25) (B557.pmul (B557.pmul (B557.pmul bp (B557.pmul kp kp)) (B557.pmul rp rp)) (B557.psub (B557.pmul tp (hsp a b)) (hs a b)))))))
noncomputable def cleared (a b : Fin 4) : List ℤ := B557.pmul (B557.pmul (delta a) (mc a b)) (delta b)
theorem coefficient_0_0 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 4 4) [1,-2,1]) (cleared 0 0)) = true := by decide +kernel
theorem evaluated_0_0 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 4 4) t * (1-t)^2 = B557.pev (cleared 0 0) t := by
  have h := B557.pev_allZero _ coefficient_0_0 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_0_1 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 4 5) [1,-2,1]) (cleared 0 1)) = true := by decide +kernel
theorem evaluated_0_1 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 4 5) t * (1-t)^2 = B557.pev (cleared 0 1) t := by
  have h := B557.pev_allZero _ coefficient_0_1 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_0_2 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 4 6) [1,-2,1]) (cleared 0 2)) = true := by decide +kernel
theorem evaluated_0_2 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 4 6) t * (1-t)^2 = B557.pev (cleared 0 2) t := by
  have h := B557.pev_allZero _ coefficient_0_2 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_0_3 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 4 7) [1,-2,1]) (cleared 0 3)) = true := by decide +kernel
theorem evaluated_0_3 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 4 7) t * (1-t)^2 = B557.pev (cleared 0 3) t := by
  have h := B557.pev_allZero _ coefficient_0_3 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_1_0 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 5 4) [1,-2,1]) (cleared 1 0)) = true := by decide +kernel
theorem evaluated_1_0 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 5 4) t * (1-t)^2 = B557.pev (cleared 1 0) t := by
  have h := B557.pev_allZero _ coefficient_1_0 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_1_1 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 5 5) [1,-2,1]) (cleared 1 1)) = true := by decide +kernel
theorem evaluated_1_1 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 5 5) t * (1-t)^2 = B557.pev (cleared 1 1) t := by
  have h := B557.pev_allZero _ coefficient_1_1 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_1_2 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 5 6) [1,-2,1]) (cleared 1 2)) = true := by decide +kernel
theorem evaluated_1_2 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 5 6) t * (1-t)^2 = B557.pev (cleared 1 2) t := by
  have h := B557.pev_allZero _ coefficient_1_2 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_1_3 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 5 7) [1,-2,1]) (cleared 1 3)) = true := by decide +kernel
theorem evaluated_1_3 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 5 7) t * (1-t)^2 = B557.pev (cleared 1 3) t := by
  have h := B557.pev_allZero _ coefficient_1_3 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_2_0 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 6 4) [1,-2,1]) (cleared 2 0)) = true := by decide +kernel
theorem evaluated_2_0 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 6 4) t * (1-t)^2 = B557.pev (cleared 2 0) t := by
  have h := B557.pev_allZero _ coefficient_2_0 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_2_1 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 6 5) [1,-2,1]) (cleared 2 1)) = true := by decide +kernel
theorem evaluated_2_1 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 6 5) t * (1-t)^2 = B557.pev (cleared 2 1) t := by
  have h := B557.pev_allZero _ coefficient_2_1 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_2_2 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 6 6) [1,-2,1]) (cleared 2 2)) = true := by decide +kernel
theorem evaluated_2_2 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 6 6) t * (1-t)^2 = B557.pev (cleared 2 2) t := by
  have h := B557.pev_allZero _ coefficient_2_2 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_2_3 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 6 7) [1,-2,1]) (cleared 2 3)) = true := by decide +kernel
theorem evaluated_2_3 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 6 7) t * (1-t)^2 = B557.pev (cleared 2 3) t := by
  have h := B557.pev_allZero _ coefficient_2_3 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_3_0 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 7 4) [1,-2,1]) (cleared 3 0)) = true := by decide +kernel
theorem evaluated_3_0 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 7 4) t * (1-t)^2 = B557.pev (cleared 3 0) t := by
  have h := B557.pev_allZero _ coefficient_3_0 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_3_1 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 7 5) [1,-2,1]) (cleared 3 1)) = true := by decide +kernel
theorem evaluated_3_1 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 7 5) t * (1-t)^2 = B557.pev (cleared 3 1) t := by
  have h := B557.pev_allZero _ coefficient_3_1 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_3_2 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 7 6) [1,-2,1]) (cleared 3 2)) = true := by decide +kernel
theorem evaluated_3_2 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 7 6) t * (1-t)^2 = B557.pev (cleared 3 2) t := by
  have h := B557.pev_allZero _ coefficient_3_2 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem coefficient_3_3 : B557.allZero (B557.psub
    (B557.pmul (B557.pget BZB.P_zbg0 7 7) [1,-2,1]) (cleared 3 3)) = true := by decide +kernel
theorem evaluated_3_3 (t : ℝ) :
    B557.pev (B557.pget BZB.P_zbg0 7 7) t * (1-t)^2 = B557.pev (cleared 3 3) t := by
  have h := B557.pev_allZero _ coefficient_3_3 t
  rw [B557.pev_psub, B557.pev_pmul] at h
  have e : B557.pev [1,-2,1] t = (1-t)^2 := by
    simp only [B557.pev_cons, B557.pev_nil]; push_cast; ring
  rw [e] at h
  exact sub_eq_zero.mp h
theorem strict_fixture : (0 : ℝ) < 1/2 ∧ (1/2 : ℝ) < 1 := by norm_num
theorem faces_excluded : ¬ ((0 : ℝ) < 0 ∧ (0 : ℝ) < 1) ∧ ¬ ((0 : ℝ) < 1 ∧ (1 : ℝ) < 1) := by norm_num
theorem lower_nonmember : ¬ (4 ≤ (3 : Fin 8).val) := by decide
theorem lower_member : 4 ≤ (4 : Fin 8).val := by decide
end CPhysZeroLowerCoefficientCheck602
