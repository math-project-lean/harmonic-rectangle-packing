import P30.Assembly
import HR.Geometry
import P30.Evidence.Ends
import P30.Evidence.Packs0
import P30.Evidence.Packs12
import P30.Evidence.Packs24
import P30.Evidence.Packs36
import P30.Evidence.Packs48
import P30.Evidence.Packs60
import P30.Evidence.Packs72
import P30.Evidence.Packs84
import P30.Evidence.Packs96
import P30.Evidence.Packs108
import P30.Evidence.Packs120
import P30.Evidence.Packs132
import P30.Evidence.Packs169
import P30.Evidence.Packs206
import P30.Evidence.Packs243
import P30.Evidence.Packs284
import P30.Evidence.Packs324
import P30.Evidence.Packs333
import P30.Evidence.Packs342
import P30.Evidence.Packs351
import P30.Evidence.Packs360
import P30.Evidence.Packs369
import P30.Evidence.Packs378
import P30.Evidence.Packs394
import P30.Evidence.Packs410
import P30.Evidence.Credit4_0
import P30.Evidence.Credit4_63
import P30.Evidence.Credit4_126
import P30.Evidence.Credit5_0
import P30.Evidence.Credit5_63
import P30.Evidence.Credit5_126

set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
set_option linter.unusedVariables false
noncomputable section
open P30
namespace P30.Evidence
set_option Elab.async false
noncomputable def S12_36 : Sheet := S12_24.join S24_36
theorem vS12_36 : Sent mesh S12_36 ⟨12,12,12,12,12,12⟩ ⟨24,24,24,24,24,24⟩ := Sent.join vS12_24 vS24_36
noncomputable def S0_36 : Sheet := S0_12.join S12_36
theorem vS0_36 : Sent mesh S0_36 ⟨0,0,0,0,0,0⟩ ⟨36,36,36,36,36,36⟩ := Sent.join vS0_12 vS12_36
noncomputable def S48_72 : Sheet := S48_60.join S60_72
theorem vS48_72 : Sent mesh S48_72 ⟨48,48,48,48,48,48⟩ ⟨24,24,24,24,24,24⟩ := Sent.join vS48_60 vS60_72
noncomputable def S36_72 : Sheet := S36_48.join S48_72
theorem vS36_72 : Sent mesh S36_72 ⟨36,36,36,36,36,36⟩ ⟨36,36,36,36,36,36⟩ := Sent.join vS36_48 vS48_72
noncomputable def S0_72 : Sheet := S0_36.join S36_72
theorem vS0_72 : Sent mesh S0_72 ⟨0,0,0,0,0,0⟩ ⟨72,72,72,72,72,72⟩ := Sent.join vS0_36 vS36_72
noncomputable def S84_108 : Sheet := S84_96.join S96_108
theorem vS84_108 : Sent mesh S84_108 ⟨84,84,84,84,84,84⟩ ⟨24,24,24,24,24,24⟩ := Sent.join vS84_96 vS96_108
noncomputable def S72_108 : Sheet := S72_84.join S84_108
theorem vS72_108 : Sent mesh S72_108 ⟨72,72,72,72,72,72⟩ ⟨36,36,36,36,36,36⟩ := Sent.join vS72_84 vS84_108
noncomputable def S120_169 : Sheet := S120_132.join S132_169
theorem vS120_169 : Sent mesh S120_169 ⟨120,120,120,120,120,120⟩ ⟨49,49,49,49,12,12⟩ := Sent.join vS120_132 vS132_169
noncomputable def S108_169 : Sheet := S108_120.join S120_169
theorem vS108_169 : Sent mesh S108_169 ⟨108,108,108,108,108,108⟩ ⟨61,61,61,61,24,24⟩ := Sent.join vS108_120 vS120_169
noncomputable def S72_169 : Sheet := S72_108.join S108_169
theorem vS72_169 : Sent mesh S72_169 ⟨72,72,72,72,72,72⟩ ⟨97,97,97,97,60,60⟩ := Sent.join vS72_108 vS108_169
noncomputable def S0_169 : Sheet := S0_72.join S72_169
theorem vS0_169 : Sent mesh S0_169 ⟨0,0,0,0,0,0⟩ ⟨169,169,169,169,132,132⟩ := Sent.join vS0_72 vS72_169
noncomputable def S206_284 : Sheet := S206_243.join S243_284
theorem vS206_284 : Sent mesh S206_284 ⟨206,206,206,206,132,132⟩ ⟨78,37,37,37,0,0⟩ := Sent.join vS206_243 vS243_284
noncomputable def S169_284 : Sheet := S169_206.join S206_284
theorem vS169_284 : Sent mesh S169_284 ⟨169,169,169,169,132,132⟩ ⟨115,74,74,74,0,0⟩ := Sent.join vS169_206 vS206_284
noncomputable def S324_342 : Sheet := S324_333.join S333_342
theorem vS324_342 : Sent mesh S324_342 ⟨324,243,243,243,132,132⟩ ⟨18,0,18,18,18,18⟩ := Sent.join vS324_333 vS333_342
noncomputable def S284_342 : Sheet := S284_324.join S324_342
theorem vS284_342 : Sent mesh S284_342 ⟨284,243,243,243,132,132⟩ ⟨58,0,18,18,18,18⟩ := Sent.join vS284_324 vS324_342
noncomputable def S169_342 : Sheet := S169_284.join S284_342
theorem vS169_342 : Sent mesh S169_342 ⟨169,169,169,169,132,132⟩ ⟨173,74,92,92,18,18⟩ := Sent.join vS169_284 vS284_342
noncomputable def S351_369 : Sheet := S351_360.join S360_369
theorem vS351_369 : Sent mesh S351_369 ⟨351,243,270,270,159,159⟩ ⟨18,0,18,18,18,18⟩ := Sent.join vS351_360 vS360_369
noncomputable def S342_369 : Sheet := S342_351.join S351_369
theorem vS342_369 : Sent mesh S342_369 ⟨342,243,261,261,150,150⟩ ⟨27,0,27,27,27,27⟩ := Sent.join vS342_351 vS351_369
noncomputable def S369_394 : Sheet := S369_378.join S378_394
theorem vS369_394 : Sent mesh S369_394 ⟨369,243,288,288,177,177⟩ ⟨25,16,25,25,9,9⟩ := Sent.join vS369_378 vS378_394
noncomputable def S394_412 : Sheet := S394_410.join S410_412
theorem vS394_412 : Sent mesh S394_412 ⟨394,259,313,313,186,186⟩ ⟨18,18,16,16,0,0⟩ := Sent.join vS394_410 vS410_412
noncomputable def S369_412 : Sheet := S369_394.join S394_412
theorem vS369_412 : Sent mesh S369_412 ⟨369,243,288,288,177,177⟩ ⟨43,34,41,41,9,9⟩ := Sent.join vS369_394 vS394_412
noncomputable def S342_412 : Sheet := S342_369.join S369_412
theorem vS342_412 : Sent mesh S342_412 ⟨342,243,261,261,150,150⟩ ⟨70,34,68,68,36,36⟩ := Sent.join vS342_369 vS369_412
noncomputable def S169_412 : Sheet := S169_342.join S342_412
theorem vS169_412 : Sent mesh S169_412 ⟨169,169,169,169,132,132⟩ ⟨243,108,160,160,54,54⟩ := Sent.join vS169_342 vS342_412
noncomputable def S0_412 : Sheet := S0_169.join S169_412
theorem vS0_412 : Sent mesh S0_412 ⟨0,0,0,0,0,0⟩ ⟨412,277,329,329,186,186⟩ := Sent.join vS0_169 vS169_412
theorem z4_63_189 : Aligned signFee map4.col 63 126 0 := Aligned.zeros z4_63_126 z4_126_189
theorem z4_0_189 : Aligned signFee map4.col 0 189 0 := Aligned.zeros z4_0_63 z4_63_189
theorem z5_63_189 : Aligned signFee map5.col 63 126 0 := Aligned.zeros z5_63_126 z5_126_189
theorem z5_0_189 : Aligned signFee map5.col 0 189 0 := Aligned.zeros z5_0_63 z5_63_189
theorem exactTotals : S0_412.costR = 11501026269814135103393 ∧ S0_412.costS = 4630001049854449620516 := by decide +kernel
theorem paidAll : 100*S0_412.costR ≤ HR.Fixed.Q ∧ 1000*S0_412.costS ≤ 6*HR.Fixed.Q := by rw [exactTotals.1,exactTotals.2]; decide +kernel
theorem answer : HarmonicPacking.UnitSquareQuestion := P30.assembled vS0_412 vd0_44 entered okExit okIn okFinish okBegin z4_0_189 z5_0_189 shape ending paidAll
end P30.Evidence
end

namespace HarmonicPacking

theorem unit_square_packing : UnitSquareQuestion :=
  P30.Evidence.answer

theorem one_based_packing : GeometricConclusion :=
  geometric_of_packing unit_square_packing

#check unit_square_packing
#print axioms unit_square_packing
#check one_based_packing
#print axioms one_based_packing

end HarmonicPacking

