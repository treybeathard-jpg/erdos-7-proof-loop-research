module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C110
public import RequestProject.LcmData.C111
public import RequestProject.LcmData.C112
public import RequestProject.LcmData.C113
public import RequestProject.LcmData.C114
public import RequestProject.LcmData.C115
public import RequestProject.LcmData.C116
public import RequestProject.LcmData.C117
public import RequestProject.LcmData.C118
public import RequestProject.LcmData.C119
public import RequestProject.LcmData.C120
public import RequestProject.LcmData.C121
public import RequestProject.LcmData.C122
public import RequestProject.LcmData.C123
public import RequestProject.LcmData.C124
public import RequestProject.LcmData.C125
public import RequestProject.LcmData.C126
public import RequestProject.LcmData.C127
public import RequestProject.LcmData.C128
public import RequestProject.LcmData.C129
public import RequestProject.LcmData.C130
public import RequestProject.LcmData.C131
public import RequestProject.LcmData.C132
public import RequestProject.LcmData.C133
public import RequestProject.LcmData.C134
public import RequestProject.LcmData.C135
public import RequestProject.LcmData.C136
public import RequestProject.LcmData.C137
public import RequestProject.LcmData.C138
public import RequestProject.LcmData.C139
public import RequestProject.LcmData.C140
public import RequestProject.LcmData.C141
public import RequestProject.LcmData.C142
public import RequestProject.LcmData.C143
public import RequestProject.LcmData.C144
public import RequestProject.LcmData.C145
public import RequestProject.LcmData.C146
public import RequestProject.LcmData.C147
public import RequestProject.LcmData.C148
public import RequestProject.LcmData.C149
public import RequestProject.LcmData.C150
public import RequestProject.LcmData.C151
public import RequestProject.LcmData.C152
public import RequestProject.LcmData.C153
public import RequestProject.LcmData.C154
public import RequestProject.LcmData.C155
public import RequestProject.LcmData.C156
public import RequestProject.LcmData.C157
public import RequestProject.LcmData.C158
public import RequestProject.LcmData.C159
public import RequestProject.LcmData.C160
public import RequestProject.LcmData.C161
public import RequestProject.LcmData.C162
public import RequestProject.LcmData.C163
public import RequestProject.LcmData.C164
public import RequestProject.LcmData.C165
public import RequestProject.LcmData.C166
public import RequestProject.LcmData.C167
public import RequestProject.LcmData.C168
public import RequestProject.LcmData.C169
public import RequestProject.LcmData.C170
public import RequestProject.LcmData.C171
public import RequestProject.LcmData.C172
public import RequestProject.LcmData.C173
public import RequestProject.LcmData.C174
public import RequestProject.LcmData.C175
public import RequestProject.LcmData.C176
public import RequestProject.LcmData.C177
public import RequestProject.LcmData.C178
public import RequestProject.LcmData.C179
public import RequestProject.LcmData.C180
public import RequestProject.LcmData.C181
public import RequestProject.LcmData.C182
public import RequestProject.LcmData.C183
public import RequestProject.LcmData.C184
public import RequestProject.LcmData.C185
public import RequestProject.LcmData.C186
public import RequestProject.LcmData.C187
public import RequestProject.LcmData.C188
public import RequestProject.LcmData.C189
public import RequestProject.LcmData.C190
public import RequestProject.LcmData.C191
public import RequestProject.LcmData.C192
public import RequestProject.LcmData.C193
public import RequestProject.LcmData.C194
public import RequestProject.LcmData.C195
public import RequestProject.LcmData.C196
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE02 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC110, checkedC110⟩ 26 38,
  sliceChecked ⟨certsC111, checkedC111⟩ 0 64,
  sliceChecked ⟨certsC112, checkedC112⟩ 0 64,
  sliceChecked ⟨certsC113, checkedC113⟩ 0 64,
  sliceChecked ⟨certsC114, checkedC114⟩ 0 64,
  sliceChecked ⟨certsC115, checkedC115⟩ 0 64,
  sliceChecked ⟨certsC116, checkedC116⟩ 0 64,
  sliceChecked ⟨certsC117, checkedC117⟩ 0 64,
  sliceChecked ⟨certsC118, checkedC118⟩ 0 64,
  sliceChecked ⟨certsC119, checkedC119⟩ 0 64,
  sliceChecked ⟨certsC120, checkedC120⟩ 0 64,
  sliceChecked ⟨certsC121, checkedC121⟩ 0 64,
  sliceChecked ⟨certsC122, checkedC122⟩ 0 64,
  sliceChecked ⟨certsC123, checkedC123⟩ 0 64,
  sliceChecked ⟨certsC124, checkedC124⟩ 0 64,
  sliceChecked ⟨certsC125, checkedC125⟩ 0 64,
  sliceChecked ⟨certsC126, checkedC126⟩ 0 64,
  sliceChecked ⟨certsC127, checkedC127⟩ 0 64,
  sliceChecked ⟨certsC128, checkedC128⟩ 0 64,
  sliceChecked ⟨certsC129, checkedC129⟩ 0 64,
  sliceChecked ⟨certsC130, checkedC130⟩ 0 64,
  sliceChecked ⟨certsC131, checkedC131⟩ 0 64,
  sliceChecked ⟨certsC132, checkedC132⟩ 0 64,
  sliceChecked ⟨certsC133, checkedC133⟩ 0 64,
  sliceChecked ⟨certsC134, checkedC134⟩ 0 64,
  sliceChecked ⟨certsC135, checkedC135⟩ 0 64,
  sliceChecked ⟨certsC136, checkedC136⟩ 0 64,
  sliceChecked ⟨certsC137, checkedC137⟩ 0 64,
  sliceChecked ⟨certsC138, checkedC138⟩ 0 64,
  sliceChecked ⟨certsC139, checkedC139⟩ 0 64,
  sliceChecked ⟨certsC140, checkedC140⟩ 0 64,
  sliceChecked ⟨certsC141, checkedC141⟩ 0 64,
  sliceChecked ⟨certsC142, checkedC142⟩ 0 64,
  sliceChecked ⟨certsC143, checkedC143⟩ 0 64,
  sliceChecked ⟨certsC144, checkedC144⟩ 0 64,
  sliceChecked ⟨certsC145, checkedC145⟩ 0 64,
  sliceChecked ⟨certsC146, checkedC146⟩ 0 64,
  sliceChecked ⟨certsC147, checkedC147⟩ 0 64,
  sliceChecked ⟨certsC148, checkedC148⟩ 0 64,
  sliceChecked ⟨certsC149, checkedC149⟩ 0 64,
  sliceChecked ⟨certsC150, checkedC150⟩ 0 64,
  sliceChecked ⟨certsC151, checkedC151⟩ 0 64,
  sliceChecked ⟨certsC152, checkedC152⟩ 0 64,
  sliceChecked ⟨certsC153, checkedC153⟩ 0 64,
  sliceChecked ⟨certsC154, checkedC154⟩ 0 64,
  sliceChecked ⟨certsC155, checkedC155⟩ 0 64,
  sliceChecked ⟨certsC156, checkedC156⟩ 0 64,
  sliceChecked ⟨certsC157, checkedC157⟩ 0 64,
  sliceChecked ⟨certsC158, checkedC158⟩ 0 64,
  sliceChecked ⟨certsC159, checkedC159⟩ 0 64,
  sliceChecked ⟨certsC160, checkedC160⟩ 0 64,
  sliceChecked ⟨certsC161, checkedC161⟩ 0 64,
  sliceChecked ⟨certsC162, checkedC162⟩ 0 64,
  sliceChecked ⟨certsC163, checkedC163⟩ 0 64,
  sliceChecked ⟨certsC164, checkedC164⟩ 0 64,
  sliceChecked ⟨certsC165, checkedC165⟩ 0 64,
  sliceChecked ⟨certsC166, checkedC166⟩ 0 64,
  sliceChecked ⟨certsC167, checkedC167⟩ 0 64,
  sliceChecked ⟨certsC168, checkedC168⟩ 0 64,
  sliceChecked ⟨certsC169, checkedC169⟩ 0 64,
  sliceChecked ⟨certsC170, checkedC170⟩ 0 64,
  sliceChecked ⟨certsC171, checkedC171⟩ 0 64,
  sliceChecked ⟨certsC172, checkedC172⟩ 0 64,
  sliceChecked ⟨certsC173, checkedC173⟩ 0 64,
  sliceChecked ⟨certsC174, checkedC174⟩ 0 64,
  sliceChecked ⟨certsC175, checkedC175⟩ 0 64,
  sliceChecked ⟨certsC176, checkedC176⟩ 0 64,
  sliceChecked ⟨certsC177, checkedC177⟩ 0 64,
  sliceChecked ⟨certsC178, checkedC178⟩ 0 64,
  sliceChecked ⟨certsC179, checkedC179⟩ 0 64,
  sliceChecked ⟨certsC180, checkedC180⟩ 0 64,
  sliceChecked ⟨certsC181, checkedC181⟩ 0 64,
  sliceChecked ⟨certsC182, checkedC182⟩ 0 64,
  sliceChecked ⟨certsC183, checkedC183⟩ 0 64,
  sliceChecked ⟨certsC184, checkedC184⟩ 0 64,
  sliceChecked ⟨certsC185, checkedC185⟩ 0 64,
  sliceChecked ⟨certsC186, checkedC186⟩ 0 64,
  sliceChecked ⟨certsC187, checkedC187⟩ 0 64,
  sliceChecked ⟨certsC188, checkedC188⟩ 0 64,
  sliceChecked ⟨certsC189, checkedC189⟩ 0 64,
  sliceChecked ⟨certsC190, checkedC190⟩ 0 64,
  sliceChecked ⟨certsC191, checkedC191⟩ 0 64,
  sliceChecked ⟨certsC192, checkedC192⟩ 0 64,
  sliceChecked ⟨certsC193, checkedC193⟩ 0 64,
  sliceChecked ⟨certsC194, checkedC194⟩ 0 64,
  sliceChecked ⟨certsC195, checkedC195⟩ 0 64,
  sliceChecked ⟨certsC196, checkedC196⟩ 0 3
]
theorem coverageE02 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 2)).map (2 :: ·) =
      bucketE02.val.map Certificate.exponents := by decide

#print axioms bucketE02
#print axioms coverageE02
end SchroederCovering.Capped.Lcm.Checker
