import CPhysUnit557DenseRows02QSide275
import CPhysLow074Mode2Rows02_03Clearing240
import CPhysUnit557RawResidualExpansion240
import CPhysUnit557ConcreteCorrection239Values
import CPhysMeridianQuarticNormalForm237
import CPhysUnit557ModeBlockCompression275
import Cert557
set_option autoImplicit false
open MeasureTheory KWCPhys363
open scoped Matrix BigOperators ENNReal

example : KWCPhys363.G 2 1 = 1 := by simpa using CPhysLow074Mode2Rows02_03Clearing240.R02.G_row_R 1
