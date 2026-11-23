import CPhysZeroEncodedBlock3Reduction180
set_option autoImplicit false
open KWCPhys363
open scoped Matrix BigOperators
namespace CPhysZeroEncodedBlock3Entries180
open CPhysZeroEncodedBlock3Matching180
noncomputable def k3 : Fin 8 → Fin 48 := ![8,9,10,11,32,33,34,35]
noncomputable def k5 : Fin 8 → Fin 48 := ![14,15,16,17,38,39,40,41]
theorem entry_3_0_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 0 0) t =
      (1600:ℝ) * reduced t (k3 0) (k3 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 0 0 = [28512, 114048, 361152, 874368, 1542816, 2255616, 2623104, 2255616, 1542816, 874368, 361152, 114048, 28512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [28512, 114048, 361152, 874368, 1542816, 2255616, 2623104, 2255616, 1542816, 874368, 361152, 114048, 28512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 8 8)
  change B557.pev [28512, 114048, 361152, 874368, 1542816, 2255616, 2623104, 2255616, 1542816, 874368, 361152, 114048, 28512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*1)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_0_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 0 1) t =
      (1600:ℝ) * reduced t (k3 0) (k3 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 0 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 8 9)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_0_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 0 2) t =
      (1600:ℝ) * reduced t (k3 0) (k3 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 0 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 8 10)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_0_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 0 3) t =
      (1600:ℝ) * reduced t (k3 0) (k3 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 0 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 8 11)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_0_4 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 0 4) t =
      (1600:ℝ) * reduced t (k3 0) (k3 4) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 0 4 = [-450, -86850, -95700, -404850, -427475, -384725, 211025, -394950, 2394375, -91350, 348425, 5232750, -3766075, -153100, -1543525, -6430050, 1633575, 298200, 1079775, 1997100, 166050, 417825, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-450, -86850, -95700, -404850, -427475, -384725, 211025, -394950, 2394375, -91350, 348425, 5232750, -3766075, -153100, -1543525, -6430050, 1633575, 298200, 1079775, 1997100, 166050, 417825, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 8 8)
  rw [Matrix.mul_diagonal]
  change B557.pev [-450, -86850, -95700, -404850, -427475, -384725, 211025, -394950, 2394375, -91350, 348425, 5232750, -3766075, -153100, -1543525, -6430050, 1633575, 298200, 1079775, 1997100, 166050, 417825, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p00.eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_0_5 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 0 5) t =
      (1600:ℝ) * reduced t (k3 0) (k3 5) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 0 5 = [2925, 50400, -525450, 1832700, -3656750, 9010250, -6325300, 7000675, 3723750, -23038175, 14783600, -20997725, 4526600, 17791125, -7164700, 16351825, -4581675, -3094725, -768150, -4187475, -14850, -718875, 0] := by decide +kernel
  rw [hp]
  change B557.pev [2925, 50400, -525450, 1832700, -3656750, 9010250, -6325300, 7000675, 3723750, -23038175, 14783600, -20997725, 4526600, 17791125, -7164700, 16351825, -4581675, -3094725, -768150, -4187475, -14850, -718875, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 8 9)
  rw [Matrix.mul_diagonal]
  change B557.pev [2925, 50400, -525450, 1832700, -3656750, 9010250, -6325300, 7000675, 3723750, -23038175, 14783600, -20997725, 4526600, 17791125, -7164700, 16351825, -4581675, -3094725, -768150, -4187475, -14850, -718875, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p01.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_0_6 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 0 6) t =
      (1600:ℝ) * reduced t (k3 0) (k3 6) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 0 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 8 10)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_0_7 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 0 7) t =
      (1600:ℝ) * reduced t (k3 0) (k3 7) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 0 7 = [-52875, 53325, -131325, 1050975, 63050, 3039525, -1325125, -3952325, -1673025, -11732225, 7755025, 15084225, 1221625, 9131375, -8847375, -16950175, -111600, -1593600, 2548800, 4767300, 552825, 1101600, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-52875, 53325, -131325, 1050975, 63050, 3039525, -1325125, -3952325, -1673025, -11732225, 7755025, 15084225, 1221625, 9131375, -8847375, -16950175, -111600, -1593600, 2548800, 4767300, 552825, 1101600, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 8 11)
  rw [Matrix.mul_diagonal]
  change B557.pev [-52875, 53325, -131325, 1050975, 63050, 3039525, -1325125, -3952325, -1673025, -11732225, 7755025, 15084225, 1221625, 9131375, -8847375, -16950175, -111600, -1593600, 2548800, 4767300, 552825, 1101600, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p03.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_1_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 1 0) t =
      (1600:ℝ) * reduced t (k3 1) (k3 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 1 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 9 8)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_1_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 1 1) t =
      (1600:ℝ) * reduced t (k3 1) (k3 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 1 1 = [57024, 228096, 722304, 1748736, 3085632, 4511232, 5246208, 4511232, 3085632, 1748736, 722304, 228096, 57024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [57024, 228096, 722304, 1748736, 3085632, 4511232, 5246208, 4511232, 3085632, 1748736, 722304, 228096, 57024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 9 9)
  change B557.pev [57024, 228096, 722304, 1748736, 3085632, 4511232, 5246208, 4511232, 3085632, 1748736, 722304, 228096, 57024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*2)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_1_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 1 2) t =
      (1600:ℝ) * reduced t (k3 1) (k3 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 1 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 9 10)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_1_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 1 3) t =
      (1600:ℝ) * reduced t (k3 1) (k3 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 1 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 9 11)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_1_4 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 1 4) t =
      (1600:ℝ) * reduced t (k3 1) (k3 4) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 1 4 = [2925, 53325, -472125, 1360575, -2296175, 6714075, 388775, 7389450, 11113200, -11924975, 2858625, -18139100, -13612500, 4178625, -2986075, 13365750, 8784075, 5689350, 4921200, 733725, 718875, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [2925, 53325, -472125, 1360575, -2296175, 6714075, 388775, 7389450, 11113200, -11924975, 2858625, -18139100, -13612500, 4178625, -2986075, 13365750, 8784075, 5689350, 4921200, 733725, 718875, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 9 8)
  rw [Matrix.mul_diagonal]
  change B557.pev [2925, 53325, -472125, 1360575, -2296175, 6714075, 388775, 7389450, 11113200, -11924975, 2858625, -18139100, -13612500, 4178625, -2986075, 13365750, 8784075, 5689350, 4921200, 733725, 718875, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p01.eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_1_5 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 1 5) t =
      (1600:ℝ) * reduced t (k3 1) (k3 5) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 1 5 = [-107325, -81450, -212400, -1302375, 1107375, -5397125, 486250, -3579450, -4583975, 17266675, 8948950, 24426700, 18184525, -4601575, -4582450, -20841750, -16287400, -9848925, -7302750, -1365525, -975600, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-107325, -81450, -212400, -1302375, 1107375, -5397125, 486250, -3579450, -4583975, 17266675, 8948950, 24426700, 18184525, -4601575, -4582450, -20841750, -16287400, -9848925, -7302750, -1365525, -975600, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 9 9)
  rw [Matrix.mul_diagonal]
  change B557.pev [-107325, -81450, -212400, -1302375, 1107375, -5397125, 486250, -3579450, -4583975, 17266675, 8948950, 24426700, 18184525, -4601575, -4582450, -20841750, -16287400, -9848925, -7302750, -1365525, -975600, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p11.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_1_6 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 1 6) t =
      (1600:ℝ) * reduced t (k3 1) (k3 6) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 1 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 9 10)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_1_7 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 1 7) t =
      (1600:ℝ) * reduced t (k3 1) (k3 7) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 1 7 = [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 9 11)
  rw [Matrix.mul_diagonal]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p13.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_2_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 2 0) t =
      (1600:ℝ) * reduced t (k3 2) (k3 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 2 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 10 8)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_2_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 2 1) t =
      (1600:ℝ) * reduced t (k3 2) (k3 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 2 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 10 9)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_2_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 2 2) t =
      (1600:ℝ) * reduced t (k3 2) (k3 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 2 2 = [28512, 114048, 361152, 874368, 1542816, 2255616, 2623104, 2255616, 1542816, 874368, 361152, 114048, 28512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [28512, 114048, 361152, 874368, 1542816, 2255616, 2623104, 2255616, 1542816, 874368, 361152, 114048, 28512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 10 10)
  change B557.pev [28512, 114048, 361152, 874368, 1542816, 2255616, 2623104, 2255616, 1542816, 874368, 361152, 114048, 28512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*1)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_2_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 2 3) t =
      (1600:ℝ) * reduced t (k3 2) (k3 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 2 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 10 11)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_2_4 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 2 4) t =
      (1600:ℝ) * reduced t (k3 2) (k3 4) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 2 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 10 8)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_2_5 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 2 5) t =
      (1600:ℝ) * reduced t (k3 2) (k3 5) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 2 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 10 9)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_2_6 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 2 6) t =
      (1600:ℝ) * reduced t (k3 2) (k3 6) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 2 6 = [-33075, -89325, -115200, -380625, 293775, 233675, 1194600, 1937125, 232550, 498225, -528600, -92725, 1433250, 1426625, 1658200, 528175, 73325, -123600, -263400, -46350, -54225, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-33075, -89325, -115200, -380625, 293775, 233675, 1194600, 1937125, 232550, 498225, -528600, -92725, 1433250, 1426625, 1658200, 528175, 73325, -123600, -263400, -46350, -54225, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 10 10)
  rw [Matrix.mul_diagonal]
  change B557.pev [-33075, -89325, -115200, -380625, 293775, 233675, 1194600, 1937125, 232550, 498225, -528600, -92725, 1433250, 1426625, 1658200, 528175, 73325, -123600, -263400, -46350, -54225, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p22.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_2_7 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 2 7) t =
      (1600:ℝ) * reduced t (k3 2) (k3 7) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 2 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 10 11)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_3_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 3 0) t =
      (1600:ℝ) * reduced t (k3 3) (k3 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 3 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 11 8)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_3_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 3 1) t =
      (1600:ℝ) * reduced t (k3 3) (k3 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 3 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 11 9)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_3_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 3 2) t =
      (1600:ℝ) * reduced t (k3 3) (k3 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 3 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 11 10)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_3_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 3 3) t =
      (1600:ℝ) * reduced t (k3 3) (k3 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 3 3 = [57024, 228096, 722304, 1748736, 3085632, 4511232, 5246208, 4511232, 3085632, 1748736, 722304, 228096, 57024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [57024, 228096, 722304, 1748736, 3085632, 4511232, 5246208, 4511232, 3085632, 1748736, 722304, 228096, 57024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 11 11)
  change B557.pev [57024, 228096, 722304, 1748736, 3085632, 4511232, 5246208, 4511232, 3085632, 1748736, 722304, 228096, 57024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*2)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_3_4 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 3 4) t =
      (1600:ℝ) * reduced t (k3 3) (k3 4) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 3 4 = [-52875, 450, -130875, 920100, 983150, 4022675, 2697550, -1254775, -2927800, -14660025, -6905000, 8179225, 9400850, 18532225, 9684850, -7265325, -7376925, -8970525, -6421725, -1654425, -1101600, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-52875, 450, -130875, 920100, 983150, 4022675, 2697550, -1254775, -2927800, -14660025, -6905000, 8179225, 9400850, 18532225, 9684850, -7265325, -7376925, -8970525, -6421725, -1654425, -1101600, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 11 8)
  rw [Matrix.mul_diagonal]
  change B557.pev [-52875, 450, -130875, 920100, 983150, 4022675, 2697550, -1254775, -2927800, -14660025, -6905000, 8179225, 9400850, 18532225, 9684850, -7265325, -7376925, -8970525, -6421725, -1654425, -1101600, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p03.eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_3_5 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 3 5) t =
      (1600:ℝ) * reduced t (k3 3) (k3 5) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 3 5 = [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 11 9)
  rw [Matrix.mul_diagonal]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p13.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_3_6 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 3 6) t =
      (1600:ℝ) * reduced t (k3 3) (k3 6) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 3 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 11 10)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_3_7 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 3 7) t =
      (1600:ℝ) * reduced t (k3 3) (k3 7) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 3 7 = [51525, -203175, 1179375, -1210725, 3733000, -2615700, -4810625, -4742625, -20575500, -4558850, 7472125, 12545325, 25214050, 16735700, 1553125, -94875, -2911025, -3597975, 366000, -737100, 247950, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [51525, -203175, 1179375, -1210725, 3733000, -2615700, -4810625, -4742625, -20575500, -4558850, 7472125, 12545325, 25214050, 16735700, 1553125, -94875, -2911025, -3597975, 366000, -737100, 247950, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 11 11)
  rw [Matrix.mul_diagonal]
  change B557.pev [51525, -203175, 1179375, -1210725, 3733000, -2615700, -4810625, -4742625, -20575500, -4558850, 7472125, 12545325, 25214050, 16735700, 1553125, -94875, -2911025, -3597975, 366000, -737100, 247950, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p33.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_4_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 4 0) t =
      (1600:ℝ) * reduced t (k3 4) (k3 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 4 0 = [-450, -86850, -95700, -404850, -427475, -384725, 211025, -394950, 2394375, -91350, 348425, 5232750, -3766075, -153100, -1543525, -6430050, 1633575, 298200, 1079775, 1997100, 166050, 417825, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-450, -86850, -95700, -404850, -427475, -384725, 211025, -394950, 2394375, -91350, 348425, 5232750, -3766075, -153100, -1543525, -6430050, 1633575, 298200, 1079775, 1997100, 166050, 417825, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 8 8)
  rw [Matrix.mul_diagonal]
  change B557.pev [-450, -86850, -95700, -404850, -427475, -384725, 211025, -394950, 2394375, -91350, 348425, 5232750, -3766075, -153100, -1543525, -6430050, 1633575, 298200, 1079775, 1997100, 166050, 417825, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p00.eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_4_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 4 1) t =
      (1600:ℝ) * reduced t (k3 4) (k3 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 4 1 = [2925, 53325, -472125, 1360575, -2296175, 6714075, 388775, 7389450, 11113200, -11924975, 2858625, -18139100, -13612500, 4178625, -2986075, 13365750, 8784075, 5689350, 4921200, 733725, 718875, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [2925, 53325, -472125, 1360575, -2296175, 6714075, 388775, 7389450, 11113200, -11924975, 2858625, -18139100, -13612500, 4178625, -2986075, 13365750, 8784075, 5689350, 4921200, 733725, 718875, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 9 8)
  rw [Matrix.mul_diagonal]
  change B557.pev [2925, 53325, -472125, 1360575, -2296175, 6714075, 388775, 7389450, 11113200, -11924975, 2858625, -18139100, -13612500, 4178625, -2986075, 13365750, 8784075, 5689350, 4921200, 733725, 718875, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p01.eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_4_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 4 2) t =
      (1600:ℝ) * reduced t (k3 4) (k3 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 4 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 10 8)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_4_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 4 3) t =
      (1600:ℝ) * reduced t (k3 4) (k3 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 4 3 = [-52875, 450, -130875, 920100, 983150, 4022675, 2697550, -1254775, -2927800, -14660025, -6905000, 8179225, 9400850, 18532225, 9684850, -7265325, -7376925, -8970525, -6421725, -1654425, -1101600, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-52875, 450, -130875, 920100, 983150, 4022675, 2697550, -1254775, -2927800, -14660025, -6905000, 8179225, 9400850, 18532225, 9684850, -7265325, -7376925, -8970525, -6421725, -1654425, -1101600, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 11 8)
  rw [Matrix.mul_diagonal]
  change B557.pev [-52875, 450, -130875, 920100, 983150, 4022675, 2697550, -1254775, -2927800, -14660025, -6905000, 8179225, 9400850, 18532225, 9684850, -7265325, -7376925, -8970525, -6421725, -1654425, -1101600, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p03.eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_5_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 5 0) t =
      (1600:ℝ) * reduced t (k3 5) (k3 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 5 0 = [2925, 50400, -525450, 1832700, -3656750, 9010250, -6325300, 7000675, 3723750, -23038175, 14783600, -20997725, 4526600, 17791125, -7164700, 16351825, -4581675, -3094725, -768150, -4187475, -14850, -718875, 0] := by decide +kernel
  rw [hp]
  change B557.pev [2925, 50400, -525450, 1832700, -3656750, 9010250, -6325300, 7000675, 3723750, -23038175, 14783600, -20997725, 4526600, 17791125, -7164700, 16351825, -4581675, -3094725, -768150, -4187475, -14850, -718875, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 8 9)
  rw [Matrix.mul_diagonal]
  change B557.pev [2925, 50400, -525450, 1832700, -3656750, 9010250, -6325300, 7000675, 3723750, -23038175, 14783600, -20997725, 4526600, 17791125, -7164700, 16351825, -4581675, -3094725, -768150, -4187475, -14850, -718875, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p01.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_5_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 5 1) t =
      (1600:ℝ) * reduced t (k3 5) (k3 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 5 1 = [-107325, -81450, -212400, -1302375, 1107375, -5397125, 486250, -3579450, -4583975, 17266675, 8948950, 24426700, 18184525, -4601575, -4582450, -20841750, -16287400, -9848925, -7302750, -1365525, -975600, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-107325, -81450, -212400, -1302375, 1107375, -5397125, 486250, -3579450, -4583975, 17266675, 8948950, 24426700, 18184525, -4601575, -4582450, -20841750, -16287400, -9848925, -7302750, -1365525, -975600, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 9 9)
  rw [Matrix.mul_diagonal]
  change B557.pev [-107325, -81450, -212400, -1302375, 1107375, -5397125, 486250, -3579450, -4583975, 17266675, 8948950, 24426700, 18184525, -4601575, -4582450, -20841750, -16287400, -9848925, -7302750, -1365525, -975600, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p11.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_5_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 5 2) t =
      (1600:ℝ) * reduced t (k3 5) (k3 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 5 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 10 9)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_5_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 5 3) t =
      (1600:ℝ) * reduced t (k3 5) (k3 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 5 3 = [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 11 9)
  rw [Matrix.mul_diagonal]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p13.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_6_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 6 0) t =
      (1600:ℝ) * reduced t (k3 6) (k3 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 6 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 8 10)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_6_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 6 1) t =
      (1600:ℝ) * reduced t (k3 6) (k3 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 6 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 9 10)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_6_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 6 2) t =
      (1600:ℝ) * reduced t (k3 6) (k3 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 6 2 = [-33075, -89325, -115200, -380625, 293775, 233675, 1194600, 1937125, 232550, 498225, -528600, -92725, 1433250, 1426625, 1658200, 528175, 73325, -123600, -263400, -46350, -54225, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-33075, -89325, -115200, -380625, 293775, 233675, 1194600, 1937125, 232550, 498225, -528600, -92725, 1433250, 1426625, 1658200, 528175, 73325, -123600, -263400, -46350, -54225, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 10 10)
  rw [Matrix.mul_diagonal]
  change B557.pev [-33075, -89325, -115200, -380625, 293775, 233675, 1194600, 1937125, 232550, 498225, -528600, -92725, 1433250, 1426625, 1658200, 528175, 73325, -123600, -263400, -46350, -54225, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p22.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_6_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 6 3) t =
      (1600:ℝ) * reduced t (k3 6) (k3 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 6 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 11 10)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_7_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 7 0) t =
      (1600:ℝ) * reduced t (k3 7) (k3 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 7 0 = [-52875, 53325, -131325, 1050975, 63050, 3039525, -1325125, -3952325, -1673025, -11732225, 7755025, 15084225, 1221625, 9131375, -8847375, -16950175, -111600, -1593600, 2548800, 4767300, 552825, 1101600, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-52875, 53325, -131325, 1050975, 63050, 3039525, -1325125, -3952325, -1673025, -11732225, 7755025, 15084225, 1221625, 9131375, -8847375, -16950175, -111600, -1593600, 2548800, 4767300, 552825, 1101600, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 8 11)
  rw [Matrix.mul_diagonal]
  change B557.pev [-52875, 53325, -131325, 1050975, 63050, 3039525, -1325125, -3952325, -1673025, -11732225, 7755025, 15084225, 1221625, 9131375, -8847375, -16950175, -111600, -1593600, 2548800, 4767300, 552825, 1101600, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p03.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_7_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 7 1) t =
      (1600:ℝ) * reduced t (k3 7) (k3 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 7 1 = [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 9 11)
  rw [Matrix.mul_diagonal]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p13.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_7_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 7 2) t =
      (1600:ℝ) * reduced t (k3 7) (k3 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 7 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 10 11)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_3_7_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg3 7 3) t =
      (1600:ℝ) * reduced t (k3 7) (k3 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg3 7 3 = [51525, -203175, 1179375, -1210725, 3733000, -2615700, -4810625, -4742625, -20575500, -4558850, 7472125, 12545325, 25214050, 16735700, 1553125, -94875, -2911025, -3597975, 366000, -737100, 247950, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [51525, -203175, 1179375, -1210725, 3733000, -2615700, -4810625, -4742625, -20575500, -4558850, 7472125, 12545325, 25214050, 16735700, 1553125, -94875, -2911025, -3597975, 366000, -737100, 247950, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 11 11)
  rw [Matrix.mul_diagonal]
  change B557.pev [51525, -203175, 1179375, -1210725, 3733000, -2615700, -4810625, -4742625, -20575500, -4558850, 7472125, 12545325, 25214050, 16735700, 1553125, -94875, -2911025, -3597975, 366000, -737100, 247950, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p33.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_0_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 0 0) t =
      (1600:ℝ) * reduced t (k5 0) (k5 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 0 0 = [28512, 114048, 361152, 874368, 1542816, 2255616, 2623104, 2255616, 1542816, 874368, 361152, 114048, 28512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [28512, 114048, 361152, 874368, 1542816, 2255616, 2623104, 2255616, 1542816, 874368, 361152, 114048, 28512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 14 14)
  change B557.pev [28512, 114048, 361152, 874368, 1542816, 2255616, 2623104, 2255616, 1542816, 874368, 361152, 114048, 28512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*1)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_0_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 0 1) t =
      (1600:ℝ) * reduced t (k5 0) (k5 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 0 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 14 15)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_0_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 0 2) t =
      (1600:ℝ) * reduced t (k5 0) (k5 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 0 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 14 16)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_0_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 0 3) t =
      (1600:ℝ) * reduced t (k5 0) (k5 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 0 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 14 17)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_0_4 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 0 4) t =
      (1600:ℝ) * reduced t (k5 0) (k5 4) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 0 4 = [-450, -86850, -95700, -404850, -427475, -384725, 211025, -394950, 2394375, -91350, 348425, 5232750, -3766075, -153100, -1543525, -6430050, 1633575, 298200, 1079775, 1997100, 166050, 417825, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-450, -86850, -95700, -404850, -427475, -384725, 211025, -394950, 2394375, -91350, 348425, 5232750, -3766075, -153100, -1543525, -6430050, 1633575, 298200, 1079775, 1997100, 166050, 417825, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 14 14)
  rw [Matrix.mul_diagonal]
  change B557.pev [-450, -86850, -95700, -404850, -427475, -384725, 211025, -394950, 2394375, -91350, 348425, 5232750, -3766075, -153100, -1543525, -6430050, 1633575, 298200, 1079775, 1997100, 166050, 417825, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p00.eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_0_5 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 0 5) t =
      (1600:ℝ) * reduced t (k5 0) (k5 5) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 0 5 = [2925, 50400, -525450, 1832700, -3656750, 9010250, -6325300, 7000675, 3723750, -23038175, 14783600, -20997725, 4526600, 17791125, -7164700, 16351825, -4581675, -3094725, -768150, -4187475, -14850, -718875, 0] := by decide +kernel
  rw [hp]
  change B557.pev [2925, 50400, -525450, 1832700, -3656750, 9010250, -6325300, 7000675, 3723750, -23038175, 14783600, -20997725, 4526600, 17791125, -7164700, 16351825, -4581675, -3094725, -768150, -4187475, -14850, -718875, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 14 15)
  rw [Matrix.mul_diagonal]
  change B557.pev [2925, 50400, -525450, 1832700, -3656750, 9010250, -6325300, 7000675, 3723750, -23038175, 14783600, -20997725, 4526600, 17791125, -7164700, 16351825, -4581675, -3094725, -768150, -4187475, -14850, -718875, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p01.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_0_6 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 0 6) t =
      (1600:ℝ) * reduced t (k5 0) (k5 6) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 0 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 14 16)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_0_7 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 0 7) t =
      (1600:ℝ) * reduced t (k5 0) (k5 7) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 0 7 = [-52875, 53325, -131325, 1050975, 63050, 3039525, -1325125, -3952325, -1673025, -11732225, 7755025, 15084225, 1221625, 9131375, -8847375, -16950175, -111600, -1593600, 2548800, 4767300, 552825, 1101600, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-52875, 53325, -131325, 1050975, 63050, 3039525, -1325125, -3952325, -1673025, -11732225, 7755025, 15084225, 1221625, 9131375, -8847375, -16950175, -111600, -1593600, 2548800, 4767300, 552825, 1101600, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 14 17)
  rw [Matrix.mul_diagonal]
  change B557.pev [-52875, 53325, -131325, 1050975, 63050, 3039525, -1325125, -3952325, -1673025, -11732225, 7755025, 15084225, 1221625, 9131375, -8847375, -16950175, -111600, -1593600, 2548800, 4767300, 552825, 1101600, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p03.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_1_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 1 0) t =
      (1600:ℝ) * reduced t (k5 1) (k5 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 1 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 15 14)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_1_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 1 1) t =
      (1600:ℝ) * reduced t (k5 1) (k5 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 1 1 = [57024, 228096, 722304, 1748736, 3085632, 4511232, 5246208, 4511232, 3085632, 1748736, 722304, 228096, 57024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [57024, 228096, 722304, 1748736, 3085632, 4511232, 5246208, 4511232, 3085632, 1748736, 722304, 228096, 57024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 15 15)
  change B557.pev [57024, 228096, 722304, 1748736, 3085632, 4511232, 5246208, 4511232, 3085632, 1748736, 722304, 228096, 57024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*2)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_1_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 1 2) t =
      (1600:ℝ) * reduced t (k5 1) (k5 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 1 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 15 16)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_1_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 1 3) t =
      (1600:ℝ) * reduced t (k5 1) (k5 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 1 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 15 17)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_1_4 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 1 4) t =
      (1600:ℝ) * reduced t (k5 1) (k5 4) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 1 4 = [2925, 53325, -472125, 1360575, -2296175, 6714075, 388775, 7389450, 11113200, -11924975, 2858625, -18139100, -13612500, 4178625, -2986075, 13365750, 8784075, 5689350, 4921200, 733725, 718875, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [2925, 53325, -472125, 1360575, -2296175, 6714075, 388775, 7389450, 11113200, -11924975, 2858625, -18139100, -13612500, 4178625, -2986075, 13365750, 8784075, 5689350, 4921200, 733725, 718875, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 15 14)
  rw [Matrix.mul_diagonal]
  change B557.pev [2925, 53325, -472125, 1360575, -2296175, 6714075, 388775, 7389450, 11113200, -11924975, 2858625, -18139100, -13612500, 4178625, -2986075, 13365750, 8784075, 5689350, 4921200, 733725, 718875, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p01.eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_1_5 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 1 5) t =
      (1600:ℝ) * reduced t (k5 1) (k5 5) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 1 5 = [-107325, -81450, -212400, -1302375, 1107375, -5397125, 486250, -3579450, -4583975, 17266675, 8948950, 24426700, 18184525, -4601575, -4582450, -20841750, -16287400, -9848925, -7302750, -1365525, -975600, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-107325, -81450, -212400, -1302375, 1107375, -5397125, 486250, -3579450, -4583975, 17266675, 8948950, 24426700, 18184525, -4601575, -4582450, -20841750, -16287400, -9848925, -7302750, -1365525, -975600, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 15 15)
  rw [Matrix.mul_diagonal]
  change B557.pev [-107325, -81450, -212400, -1302375, 1107375, -5397125, 486250, -3579450, -4583975, 17266675, 8948950, 24426700, 18184525, -4601575, -4582450, -20841750, -16287400, -9848925, -7302750, -1365525, -975600, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p11.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_1_6 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 1 6) t =
      (1600:ℝ) * reduced t (k5 1) (k5 6) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 1 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 15 16)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_1_7 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 1 7) t =
      (1600:ℝ) * reduced t (k5 1) (k5 7) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 1 7 = [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 15 17)
  rw [Matrix.mul_diagonal]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p13.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_2_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 2 0) t =
      (1600:ℝ) * reduced t (k5 2) (k5 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 2 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 16 14)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_2_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 2 1) t =
      (1600:ℝ) * reduced t (k5 2) (k5 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 2 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 16 15)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_2_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 2 2) t =
      (1600:ℝ) * reduced t (k5 2) (k5 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 2 2 = [28512, 114048, 361152, 874368, 1542816, 2255616, 2623104, 2255616, 1542816, 874368, 361152, 114048, 28512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [28512, 114048, 361152, 874368, 1542816, 2255616, 2623104, 2255616, 1542816, 874368, 361152, 114048, 28512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 16 16)
  change B557.pev [28512, 114048, 361152, 874368, 1542816, 2255616, 2623104, 2255616, 1542816, 874368, 361152, 114048, 28512, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*1)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_2_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 2 3) t =
      (1600:ℝ) * reduced t (k5 2) (k5 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 2 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 16 17)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_2_4 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 2 4) t =
      (1600:ℝ) * reduced t (k5 2) (k5 4) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 2 4 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 16 14)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_2_5 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 2 5) t =
      (1600:ℝ) * reduced t (k5 2) (k5 5) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 2 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 16 15)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_2_6 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 2 6) t =
      (1600:ℝ) * reduced t (k5 2) (k5 6) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 2 6 = [-33075, -89325, -115200, -380625, 293775, 233675, 1194600, 1937125, 232550, 498225, -528600, -92725, 1433250, 1426625, 1658200, 528175, 73325, -123600, -263400, -46350, -54225, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-33075, -89325, -115200, -380625, 293775, 233675, 1194600, 1937125, 232550, 498225, -528600, -92725, 1433250, 1426625, 1658200, 528175, 73325, -123600, -263400, -46350, -54225, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 16 16)
  rw [Matrix.mul_diagonal]
  change B557.pev [-33075, -89325, -115200, -380625, 293775, 233675, 1194600, 1937125, 232550, 498225, -528600, -92725, 1433250, 1426625, 1658200, 528175, 73325, -123600, -263400, -46350, -54225, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p22.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_2_7 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 2 7) t =
      (1600:ℝ) * reduced t (k5 2) (k5 7) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 2 7 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 16 17)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_3_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 3 0) t =
      (1600:ℝ) * reduced t (k5 3) (k5 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 3 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 17 14)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_3_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 3 1) t =
      (1600:ℝ) * reduced t (k5 3) (k5 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 3 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 17 15)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_3_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 3 2) t =
      (1600:ℝ) * reduced t (k5 3) (k5 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 3 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 17 16)
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*0)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_3_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 3 3) t =
      (1600:ℝ) * reduced t (k5 3) (k5 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 3 3 = [57024, 228096, 722304, 1748736, 3085632, 4511232, 5246208, 4511232, 3085632, 1748736, 722304, 228096, 57024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [57024, 228096, 722304, 1748736, 3085632, 4511232, 5246208, 4511232, 3085632, 1748736, 722304, 228096, 57024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2) * (Matrix.diagonal CPhysZeroCertificateBasis163.gammaR) 17 17)
  change B557.pev [57024, 228096, 722304, 1748736, 3085632, 4511232, 5246208, 4511232, 3085632, 1748736, 722304, 228096, 57024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t =
    (1600:ℝ)*((2*(99/100:ℝ)*(1+t)^4*(3*t^4+10*t^2+3)^2)*2)
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_3_4 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 3 4) t =
      (1600:ℝ) * reduced t (k5 3) (k5 4) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 3 4 = [-52875, 450, -130875, 920100, 983150, 4022675, 2697550, -1254775, -2927800, -14660025, -6905000, 8179225, 9400850, 18532225, 9684850, -7265325, -7376925, -8970525, -6421725, -1654425, -1101600, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-52875, 450, -130875, 920100, 983150, 4022675, 2697550, -1254775, -2927800, -14660025, -6905000, 8179225, 9400850, 18532225, 9684850, -7265325, -7376925, -8970525, -6421725, -1654425, -1101600, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 17 14)
  rw [Matrix.mul_diagonal]
  change B557.pev [-52875, 450, -130875, 920100, 983150, 4022675, 2697550, -1254775, -2927800, -14660025, -6905000, 8179225, 9400850, 18532225, 9684850, -7265325, -7376925, -8970525, -6421725, -1654425, -1101600, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p03.eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_3_5 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 3 5) t =
      (1600:ℝ) * reduced t (k5 3) (k5 5) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 3 5 = [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 17 15)
  rw [Matrix.mul_diagonal]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p13.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_3_6 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 3 6) t =
      (1600:ℝ) * reduced t (k5 3) (k5 6) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 3 6 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 17 16)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_3_7 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 3 7) t =
      (1600:ℝ) * reduced t (k5 3) (k5 7) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 3 7 = [51525, -203175, 1179375, -1210725, 3733000, -2615700, -4810625, -4742625, -20575500, -4558850, 7472125, 12545325, 25214050, 16735700, 1553125, -94875, -2911025, -3597975, 366000, -737100, 247950, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [51525, -203175, 1179375, -1210725, 3733000, -2615700, -4810625, -4742625, -20575500, -4558850, 7472125, 12545325, 25214050, 16735700, 1553125, -94875, -2911025, -3597975, 366000, -737100, 247950, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 17 17)
  rw [Matrix.mul_diagonal]
  change B557.pev [51525, -203175, 1179375, -1210725, 3733000, -2615700, -4810625, -4742625, -20575500, -4558850, 7472125, 12545325, 25214050, 16735700, 1553125, -94875, -2911025, -3597975, 366000, -737100, 247950, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p33.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_4_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 4 0) t =
      (1600:ℝ) * reduced t (k5 4) (k5 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 4 0 = [-450, -86850, -95700, -404850, -427475, -384725, 211025, -394950, 2394375, -91350, 348425, 5232750, -3766075, -153100, -1543525, -6430050, 1633575, 298200, 1079775, 1997100, 166050, 417825, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-450, -86850, -95700, -404850, -427475, -384725, 211025, -394950, 2394375, -91350, 348425, 5232750, -3766075, -153100, -1543525, -6430050, 1633575, 298200, 1079775, 1997100, 166050, 417825, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 14 14)
  rw [Matrix.mul_diagonal]
  change B557.pev [-450, -86850, -95700, -404850, -427475, -384725, 211025, -394950, 2394375, -91350, 348425, 5232750, -3766075, -153100, -1543525, -6430050, 1633575, 298200, 1079775, 1997100, 166050, 417825, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p00.eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_4_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 4 1) t =
      (1600:ℝ) * reduced t (k5 4) (k5 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 4 1 = [2925, 53325, -472125, 1360575, -2296175, 6714075, 388775, 7389450, 11113200, -11924975, 2858625, -18139100, -13612500, 4178625, -2986075, 13365750, 8784075, 5689350, 4921200, 733725, 718875, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [2925, 53325, -472125, 1360575, -2296175, 6714075, 388775, 7389450, 11113200, -11924975, 2858625, -18139100, -13612500, 4178625, -2986075, 13365750, 8784075, 5689350, 4921200, 733725, 718875, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 15 14)
  rw [Matrix.mul_diagonal]
  change B557.pev [2925, 53325, -472125, 1360575, -2296175, 6714075, 388775, 7389450, 11113200, -11924975, 2858625, -18139100, -13612500, 4178625, -2986075, 13365750, 8784075, 5689350, 4921200, 733725, 718875, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p01.eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_4_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 4 2) t =
      (1600:ℝ) * reduced t (k5 4) (k5 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 4 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 16 14)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_4_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 4 3) t =
      (1600:ℝ) * reduced t (k5 4) (k5 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 4 3 = [-52875, 450, -130875, 920100, 983150, 4022675, 2697550, -1254775, -2927800, -14660025, -6905000, 8179225, 9400850, 18532225, 9684850, -7265325, -7376925, -8970525, -6421725, -1654425, -1101600, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-52875, 450, -130875, 920100, 983150, 4022675, 2697550, -1254775, -2927800, -14660025, -6905000, 8179225, 9400850, 18532225, 9684850, -7265325, -7376925, -8970525, -6421725, -1654425, -1101600, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 17 14)
  rw [Matrix.mul_diagonal]
  change B557.pev [-52875, 450, -130875, 920100, 983150, 4022675, 2697550, -1254775, -2927800, -14660025, -6905000, 8179225, 9400850, 18532225, 9684850, -7265325, -7376925, -8970525, -6421725, -1654425, -1101600, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p03.eval t*(1:ℝ)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_5_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 5 0) t =
      (1600:ℝ) * reduced t (k5 5) (k5 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 5 0 = [2925, 50400, -525450, 1832700, -3656750, 9010250, -6325300, 7000675, 3723750, -23038175, 14783600, -20997725, 4526600, 17791125, -7164700, 16351825, -4581675, -3094725, -768150, -4187475, -14850, -718875, 0] := by decide +kernel
  rw [hp]
  change B557.pev [2925, 50400, -525450, 1832700, -3656750, 9010250, -6325300, 7000675, 3723750, -23038175, 14783600, -20997725, 4526600, 17791125, -7164700, 16351825, -4581675, -3094725, -768150, -4187475, -14850, -718875, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 14 15)
  rw [Matrix.mul_diagonal]
  change B557.pev [2925, 50400, -525450, 1832700, -3656750, 9010250, -6325300, 7000675, 3723750, -23038175, 14783600, -20997725, 4526600, 17791125, -7164700, 16351825, -4581675, -3094725, -768150, -4187475, -14850, -718875, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p01.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_5_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 5 1) t =
      (1600:ℝ) * reduced t (k5 5) (k5 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 5 1 = [-107325, -81450, -212400, -1302375, 1107375, -5397125, 486250, -3579450, -4583975, 17266675, 8948950, 24426700, 18184525, -4601575, -4582450, -20841750, -16287400, -9848925, -7302750, -1365525, -975600, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-107325, -81450, -212400, -1302375, 1107375, -5397125, 486250, -3579450, -4583975, 17266675, 8948950, 24426700, 18184525, -4601575, -4582450, -20841750, -16287400, -9848925, -7302750, -1365525, -975600, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 15 15)
  rw [Matrix.mul_diagonal]
  change B557.pev [-107325, -81450, -212400, -1302375, 1107375, -5397125, 486250, -3579450, -4583975, 17266675, 8948950, 24426700, 18184525, -4601575, -4582450, -20841750, -16287400, -9848925, -7302750, -1365525, -975600, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p11.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_5_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 5 2) t =
      (1600:ℝ) * reduced t (k5 5) (k5 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 5 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 16 15)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_5_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 5 3) t =
      (1600:ℝ) * reduced t (k5 5) (k5 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 5 3 = [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 17 15)
  rw [Matrix.mul_diagonal]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p13.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_6_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 6 0) t =
      (1600:ℝ) * reduced t (k5 6) (k5 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 6 0 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 14 16)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_6_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 6 1) t =
      (1600:ℝ) * reduced t (k5 6) (k5 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 6 1 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 15 16)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_6_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 6 2) t =
      (1600:ℝ) * reduced t (k5 6) (k5 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 6 2 = [-33075, -89325, -115200, -380625, 293775, 233675, 1194600, 1937125, 232550, 498225, -528600, -92725, 1433250, 1426625, 1658200, 528175, 73325, -123600, -263400, -46350, -54225, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-33075, -89325, -115200, -380625, 293775, 233675, 1194600, 1937125, 232550, 498225, -528600, -92725, 1433250, 1426625, 1658200, 528175, 73325, -123600, -263400, -46350, -54225, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 16 16)
  rw [Matrix.mul_diagonal]
  change B557.pev [-33075, -89325, -115200, -380625, 293775, 233675, 1194600, 1937125, 232550, 498225, -528600, -92725, 1433250, 1426625, 1658200, 528175, 73325, -123600, -263400, -46350, -54225, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p22.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_6_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 6 3) t =
      (1600:ℝ) * reduced t (k5 6) (k5 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 6 3 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 17 16)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_7_0 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 7 0) t =
      (1600:ℝ) * reduced t (k5 7) (k5 0) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 7 0 = [-52875, 53325, -131325, 1050975, 63050, 3039525, -1325125, -3952325, -1673025, -11732225, 7755025, 15084225, 1221625, 9131375, -8847375, -16950175, -111600, -1593600, 2548800, 4767300, 552825, 1101600, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-52875, 53325, -131325, 1050975, 63050, 3039525, -1325125, -3952325, -1673025, -11732225, 7755025, 15084225, 1221625, 9131375, -8847375, -16950175, -111600, -1593600, 2548800, 4767300, 552825, 1101600, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 14 17)
  rw [Matrix.mul_diagonal]
  change B557.pev [-52875, 53325, -131325, 1050975, 63050, 3039525, -1325125, -3952325, -1673025, -11732225, 7755025, 15084225, 1221625, 9131375, -8847375, -16950175, -111600, -1593600, 2548800, 4767300, 552825, 1101600, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p03.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_7_1 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 7 1) t =
      (1600:ℝ) * reduced t (k5 7) (k5 1) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 7 1 = [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 15 17)
  rw [Matrix.mul_diagonal]
  change B557.pev [-6300, -73800, 240150, -583800, 1701650, 177200, 3268125, 7923000, 1072175, 6780800, -5738175, -24309400, -16334725, -18273200, -4686625, 16761000, 14200625, 13437000, 8964525, 2257200, 1414575, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p13.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_7_2 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 7 2) t =
      (1600:ℝ) * reduced t (k5 7) (k5 2) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 7 2 = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 16 17)
  rw [Matrix.mul_diagonal]
  change B557.pev [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*((0:Polynomial ℝ).eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
theorem entry_5_7_3 (t : ℝ) (ht0 : 0<t) (ht1 : t<1) :
    B557.pev (B557.pget BZB.P_zbg5 7 3) t =
      (1600:ℝ) * reduced t (k5 7) (k5 3) := by
  have hm : 1-t ≠ 0 := ne_of_gt (sub_pos.mpr ht1)
  have hp : B557.pget BZB.P_zbg5 7 3 = [51525, -203175, 1179375, -1210725, 3733000, -2615700, -4810625, -4742625, -20575500, -4558850, 7472125, 12545325, 25214050, 16735700, 1553125, -94875, -2911025, -3597975, 366000, -737100, 247950, 0, 0] := by decide +kernel
  rw [hp]
  change B557.pev [51525, -203175, 1179375, -1210725, 3733000, -2615700, -4810625, -4742625, -20575500, -4558850, 7472125, 12545325, 25214050, 16735700, 1553125, -94875, -2911025, -3597975, 366000, -737100, 247950, 0, 0] t = (1600:ℝ) * ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t)) *
      (CPhysZeroFixedCorrection169Application.evalMatrix t *
        Matrix.diagonal (fun i : Fin 24 => if CPhysZeroFixedCorrection169Application.localIndex i=0 then (1:ℝ) else 1-t)) 17 17)
  rw [Matrix.mul_diagonal]
  change B557.pev [51525, -203175, 1179375, -1210725, 3733000, -2615700, -4810625, -4742625, -20575500, -4558850, 7472125, 12545325, 25214050, 16735700, 1553125, -94875, -2911025, -3597975, 366000, -737100, 247950, 0, 0] t = (1600:ℝ)*
    ((-4*(1+t^2)*(1+t)^2*(3*t^4+10*t^2+3)^2/(1-t))*(CPhysZeroCorrectionBlock3PoleDivisibility165.p33.eval t*(1-t)))
  norm_num [B557.pev, CPhysZeroCorrectionBlock3PoleDivisibility165.p00, CPhysZeroCorrectionBlock3PoleDivisibility165.p01, CPhysZeroCorrectionBlock3PoleDivisibility165.p03, CPhysZeroCorrectionBlock3PoleDivisibility165.p11, CPhysZeroCorrectionBlock3PoleDivisibility165.p13, CPhysZeroCorrectionBlock3PoleDivisibility165.p22, CPhysZeroCorrectionBlock3PoleDivisibility165.p33]
  <;> field_simp [hm]
  <;> ring
end CPhysZeroEncodedBlock3Entries180
