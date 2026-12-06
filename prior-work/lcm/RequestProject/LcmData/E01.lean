module
public import RequestProject.LcmEnumeration
public import RequestProject.LcmData.Join
public import RequestProject.LcmData.C000
public import RequestProject.LcmData.C001
public import RequestProject.LcmData.C002
public import RequestProject.LcmData.C003
public import RequestProject.LcmData.C004
public import RequestProject.LcmData.C005
public import RequestProject.LcmData.C006
public import RequestProject.LcmData.C007
public import RequestProject.LcmData.C008
public import RequestProject.LcmData.C009
public import RequestProject.LcmData.C010
public import RequestProject.LcmData.C011
public import RequestProject.LcmData.C012
public import RequestProject.LcmData.C013
public import RequestProject.LcmData.C014
public import RequestProject.LcmData.C015
public import RequestProject.LcmData.C016
public import RequestProject.LcmData.C017
public import RequestProject.LcmData.C018
public import RequestProject.LcmData.C019
public import RequestProject.LcmData.C020
public import RequestProject.LcmData.C021
public import RequestProject.LcmData.C022
public import RequestProject.LcmData.C023
public import RequestProject.LcmData.C024
public import RequestProject.LcmData.C025
public import RequestProject.LcmData.C026
public import RequestProject.LcmData.C027
public import RequestProject.LcmData.C028
public import RequestProject.LcmData.C029
public import RequestProject.LcmData.C030
public import RequestProject.LcmData.C031
public import RequestProject.LcmData.C032
public import RequestProject.LcmData.C033
public import RequestProject.LcmData.C034
public import RequestProject.LcmData.C035
public import RequestProject.LcmData.C036
public import RequestProject.LcmData.C037
public import RequestProject.LcmData.C038
public import RequestProject.LcmData.C039
public import RequestProject.LcmData.C040
public import RequestProject.LcmData.C041
public import RequestProject.LcmData.C042
public import RequestProject.LcmData.C043
public import RequestProject.LcmData.C044
public import RequestProject.LcmData.C045
public import RequestProject.LcmData.C046
public import RequestProject.LcmData.C047
public import RequestProject.LcmData.C048
public import RequestProject.LcmData.C049
public import RequestProject.LcmData.C050
public import RequestProject.LcmData.C051
public import RequestProject.LcmData.C052
public import RequestProject.LcmData.C053
public import RequestProject.LcmData.C054
public import RequestProject.LcmData.C055
public import RequestProject.LcmData.C056
public import RequestProject.LcmData.C057
public import RequestProject.LcmData.C058
public import RequestProject.LcmData.C059
public import RequestProject.LcmData.C060
public import RequestProject.LcmData.C061
public import RequestProject.LcmData.C062
public import RequestProject.LcmData.C063
public import RequestProject.LcmData.C064
public import RequestProject.LcmData.C065
public import RequestProject.LcmData.C066
public import RequestProject.LcmData.C067
public import RequestProject.LcmData.C068
public import RequestProject.LcmData.C069
public import RequestProject.LcmData.C070
public import RequestProject.LcmData.C071
public import RequestProject.LcmData.C072
public import RequestProject.LcmData.C073
public import RequestProject.LcmData.C074
public import RequestProject.LcmData.C075
public import RequestProject.LcmData.C076
public import RequestProject.LcmData.C077
public import RequestProject.LcmData.C078
public import RequestProject.LcmData.C079
public import RequestProject.LcmData.C080
public import RequestProject.LcmData.C081
public import RequestProject.LcmData.C082
public import RequestProject.LcmData.C083
public import RequestProject.LcmData.C084
public import RequestProject.LcmData.C085
public import RequestProject.LcmData.C086
public import RequestProject.LcmData.C087
public import RequestProject.LcmData.C088
public import RequestProject.LcmData.C089
public import RequestProject.LcmData.C090
public import RequestProject.LcmData.C091
public import RequestProject.LcmData.C092
public import RequestProject.LcmData.C093
public import RequestProject.LcmData.C094
public import RequestProject.LcmData.C095
public import RequestProject.LcmData.C096
public import RequestProject.LcmData.C097
public import RequestProject.LcmData.C098
public import RequestProject.LcmData.C099
public import RequestProject.LcmData.C100
public import RequestProject.LcmData.C101
public import RequestProject.LcmData.C102
public import RequestProject.LcmData.C103
public import RequestProject.LcmData.C104
public import RequestProject.LcmData.C105
public import RequestProject.LcmData.C106
public import RequestProject.LcmData.C107
public import RequestProject.LcmData.C108
public import RequestProject.LcmData.C109
public import RequestProject.LcmData.C110
@[expose] public section
namespace SchroederCovering.Capped.Lcm.Checker
set_option maxRecDepth 1000000
set_option maxHeartbeats 2000000000

def bucketE01 : {cs : List Certificate // cs.all check = true} := joinChecked [
  sliceChecked ⟨certsC000, checkedC000⟩ 0 64,
  sliceChecked ⟨certsC001, checkedC001⟩ 0 64,
  sliceChecked ⟨certsC002, checkedC002⟩ 0 64,
  sliceChecked ⟨certsC003, checkedC003⟩ 0 64,
  sliceChecked ⟨certsC004, checkedC004⟩ 0 64,
  sliceChecked ⟨certsC005, checkedC005⟩ 0 64,
  sliceChecked ⟨certsC006, checkedC006⟩ 0 64,
  sliceChecked ⟨certsC007, checkedC007⟩ 0 64,
  sliceChecked ⟨certsC008, checkedC008⟩ 0 64,
  sliceChecked ⟨certsC009, checkedC009⟩ 0 64,
  sliceChecked ⟨certsC010, checkedC010⟩ 0 64,
  sliceChecked ⟨certsC011, checkedC011⟩ 0 64,
  sliceChecked ⟨certsC012, checkedC012⟩ 0 64,
  sliceChecked ⟨certsC013, checkedC013⟩ 0 64,
  sliceChecked ⟨certsC014, checkedC014⟩ 0 64,
  sliceChecked ⟨certsC015, checkedC015⟩ 0 64,
  sliceChecked ⟨certsC016, checkedC016⟩ 0 64,
  sliceChecked ⟨certsC017, checkedC017⟩ 0 64,
  sliceChecked ⟨certsC018, checkedC018⟩ 0 64,
  sliceChecked ⟨certsC019, checkedC019⟩ 0 64,
  sliceChecked ⟨certsC020, checkedC020⟩ 0 64,
  sliceChecked ⟨certsC021, checkedC021⟩ 0 64,
  sliceChecked ⟨certsC022, checkedC022⟩ 0 64,
  sliceChecked ⟨certsC023, checkedC023⟩ 0 64,
  sliceChecked ⟨certsC024, checkedC024⟩ 0 64,
  sliceChecked ⟨certsC025, checkedC025⟩ 0 64,
  sliceChecked ⟨certsC026, checkedC026⟩ 0 64,
  sliceChecked ⟨certsC027, checkedC027⟩ 0 64,
  sliceChecked ⟨certsC028, checkedC028⟩ 0 64,
  sliceChecked ⟨certsC029, checkedC029⟩ 0 64,
  sliceChecked ⟨certsC030, checkedC030⟩ 0 64,
  sliceChecked ⟨certsC031, checkedC031⟩ 0 64,
  sliceChecked ⟨certsC032, checkedC032⟩ 0 64,
  sliceChecked ⟨certsC033, checkedC033⟩ 0 64,
  sliceChecked ⟨certsC034, checkedC034⟩ 0 64,
  sliceChecked ⟨certsC035, checkedC035⟩ 0 64,
  sliceChecked ⟨certsC036, checkedC036⟩ 0 64,
  sliceChecked ⟨certsC037, checkedC037⟩ 0 64,
  sliceChecked ⟨certsC038, checkedC038⟩ 0 64,
  sliceChecked ⟨certsC039, checkedC039⟩ 0 64,
  sliceChecked ⟨certsC040, checkedC040⟩ 0 64,
  sliceChecked ⟨certsC041, checkedC041⟩ 0 64,
  sliceChecked ⟨certsC042, checkedC042⟩ 0 64,
  sliceChecked ⟨certsC043, checkedC043⟩ 0 64,
  sliceChecked ⟨certsC044, checkedC044⟩ 0 64,
  sliceChecked ⟨certsC045, checkedC045⟩ 0 64,
  sliceChecked ⟨certsC046, checkedC046⟩ 0 64,
  sliceChecked ⟨certsC047, checkedC047⟩ 0 64,
  sliceChecked ⟨certsC048, checkedC048⟩ 0 64,
  sliceChecked ⟨certsC049, checkedC049⟩ 0 64,
  sliceChecked ⟨certsC050, checkedC050⟩ 0 64,
  sliceChecked ⟨certsC051, checkedC051⟩ 0 64,
  sliceChecked ⟨certsC052, checkedC052⟩ 0 64,
  sliceChecked ⟨certsC053, checkedC053⟩ 0 64,
  sliceChecked ⟨certsC054, checkedC054⟩ 0 64,
  sliceChecked ⟨certsC055, checkedC055⟩ 0 64,
  sliceChecked ⟨certsC056, checkedC056⟩ 0 64,
  sliceChecked ⟨certsC057, checkedC057⟩ 0 64,
  sliceChecked ⟨certsC058, checkedC058⟩ 0 64,
  sliceChecked ⟨certsC059, checkedC059⟩ 0 64,
  sliceChecked ⟨certsC060, checkedC060⟩ 0 64,
  sliceChecked ⟨certsC061, checkedC061⟩ 0 64,
  sliceChecked ⟨certsC062, checkedC062⟩ 0 64,
  sliceChecked ⟨certsC063, checkedC063⟩ 0 64,
  sliceChecked ⟨certsC064, checkedC064⟩ 0 64,
  sliceChecked ⟨certsC065, checkedC065⟩ 0 64,
  sliceChecked ⟨certsC066, checkedC066⟩ 0 64,
  sliceChecked ⟨certsC067, checkedC067⟩ 0 64,
  sliceChecked ⟨certsC068, checkedC068⟩ 0 64,
  sliceChecked ⟨certsC069, checkedC069⟩ 0 64,
  sliceChecked ⟨certsC070, checkedC070⟩ 0 64,
  sliceChecked ⟨certsC071, checkedC071⟩ 0 64,
  sliceChecked ⟨certsC072, checkedC072⟩ 0 64,
  sliceChecked ⟨certsC073, checkedC073⟩ 0 64,
  sliceChecked ⟨certsC074, checkedC074⟩ 0 64,
  sliceChecked ⟨certsC075, checkedC075⟩ 0 64,
  sliceChecked ⟨certsC076, checkedC076⟩ 0 64,
  sliceChecked ⟨certsC077, checkedC077⟩ 0 64,
  sliceChecked ⟨certsC078, checkedC078⟩ 0 64,
  sliceChecked ⟨certsC079, checkedC079⟩ 0 64,
  sliceChecked ⟨certsC080, checkedC080⟩ 0 64,
  sliceChecked ⟨certsC081, checkedC081⟩ 0 64,
  sliceChecked ⟨certsC082, checkedC082⟩ 0 64,
  sliceChecked ⟨certsC083, checkedC083⟩ 0 64,
  sliceChecked ⟨certsC084, checkedC084⟩ 0 64,
  sliceChecked ⟨certsC085, checkedC085⟩ 0 64,
  sliceChecked ⟨certsC086, checkedC086⟩ 0 64,
  sliceChecked ⟨certsC087, checkedC087⟩ 0 64,
  sliceChecked ⟨certsC088, checkedC088⟩ 0 64,
  sliceChecked ⟨certsC089, checkedC089⟩ 0 64,
  sliceChecked ⟨certsC090, checkedC090⟩ 0 64,
  sliceChecked ⟨certsC091, checkedC091⟩ 0 64,
  sliceChecked ⟨certsC092, checkedC092⟩ 0 64,
  sliceChecked ⟨certsC093, checkedC093⟩ 0 64,
  sliceChecked ⟨certsC094, checkedC094⟩ 0 64,
  sliceChecked ⟨certsC095, checkedC095⟩ 0 64,
  sliceChecked ⟨certsC096, checkedC096⟩ 0 64,
  sliceChecked ⟨certsC097, checkedC097⟩ 0 64,
  sliceChecked ⟨certsC098, checkedC098⟩ 0 64,
  sliceChecked ⟨certsC099, checkedC099⟩ 0 64,
  sliceChecked ⟨certsC100, checkedC100⟩ 0 64,
  sliceChecked ⟨certsC101, checkedC101⟩ 0 64,
  sliceChecked ⟨certsC102, checkedC102⟩ 0 64,
  sliceChecked ⟨certsC103, checkedC103⟩ 0 64,
  sliceChecked ⟨certsC104, checkedC104⟩ 0 64,
  sliceChecked ⟨certsC105, checkedC105⟩ 0 64,
  sliceChecked ⟨certsC106, checkedC106⟩ 0 64,
  sliceChecked ⟨certsC107, checkedC107⟩ 0 64,
  sliceChecked ⟨certsC108, checkedC108⟩ 0 64,
  sliceChecked ⟨certsC109, checkedC109⟩ 0 64,
  sliceChecked ⟨certsC110, checkedC110⟩ 0 26
]
theorem coverageE01 :
    (enumerate 29 primes.tail ((bound - 1) / 3 ^ 1)).map (1 :: ·) =
      bucketE01.val.map Certificate.exponents := by decide

#print axioms bucketE01
#print axioms coverageE01
end SchroederCovering.Capped.Lcm.Checker
