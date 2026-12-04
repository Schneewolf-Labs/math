import SchneewolfMath.BusyBeaver.BB4.Part166Join000
import SchneewolfMath.BusyBeaver.BB4.Part166Join001
import SchneewolfMath.BusyBeaver.BB4.Part166Join002
import SchneewolfMath.BusyBeaver.BB4.Part166Join003
import SchneewolfMath.BusyBeaver.BB4.Part166Tree000
import SchneewolfMath.BusyBeaver.BB4.Part166Tree001
import SchneewolfMath.BusyBeaver.BB4.Part166Tree002
import SchneewolfMath.BusyBeaver.BB4.Part166Tree003
import SchneewolfMath.BusyBeaver.BB4.Part166Tree004
import SchneewolfMath.BusyBeaver.BB4.Part166Tree005
import SchneewolfMath.BusyBeaver.BB4.Part166Tree006
import SchneewolfMath.BusyBeaver.BB4.Part166Tree007
import SchneewolfMath.BusyBeaver.BB4.Part166Tree008
import SchneewolfMath.BusyBeaver.BB4.Part166Tree010
import SchneewolfMath.BusyBeaver.BB4.Part166Tree011
import SchneewolfMath.BusyBeaver.BB4.Part166Tree012
import SchneewolfMath.BusyBeaver.BB4.Part166Tree013
import SchneewolfMath.BusyBeaver.BB4.Part166Tree014
import SchneewolfMath.BusyBeaver.BB4.Part166Tree015
import SchneewolfMath.BusyBeaver.BB4.Part166Tree016
import SchneewolfMath.BusyBeaver.BB4.Part166Tree017
import SchneewolfMath.BusyBeaver.BB4.Part166Tree018
import SchneewolfMath.BusyBeaver.BB4.Part166Tree020
import SchneewolfMath.BusyBeaver.BB4.Part166Tree021
import SchneewolfMath.BusyBeaver.BB4.Part166Tree022
import SchneewolfMath.BusyBeaver.BB4.Part166Tree023
import SchneewolfMath.BusyBeaver.BB4.Part166Tree024
import SchneewolfMath.BusyBeaver.BB4.Part166Tree025
import SchneewolfMath.BusyBeaver.BB4.Part166Tree026
import SchneewolfMath.BusyBeaver.BB4.Part166Tree027
import SchneewolfMath.BusyBeaver.BB4.Part166Tree028
import SchneewolfMath.BusyBeaver.BB4.Part166Tree031
import SchneewolfMath.BusyBeaver.BB4.Part166Tree033
import SchneewolfMath.BusyBeaver.BB4.Part166Tree034
import SchneewolfMath.BusyBeaver.BB4.Part166Tree035
import SchneewolfMath.BusyBeaver.BB4.Part166Tree036
import SchneewolfMath.BusyBeaver.BB4.Part166Tree037
import SchneewolfMath.BusyBeaver.BB4.Part166Tree038
import SchneewolfMath.BusyBeaver.BB4.Part166Tree039
import SchneewolfMath.BusyBeaver.BB4.Part166Tree040
import SchneewolfMath.BusyBeaver.BB4.Part166Tree041
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part166
noncomputable def p1 : PartialMachine 4 := unpackPartial4 8349912
noncomputable def d1 : SubtreeDB4 := (.node 8350164 ⟨3,3,false,p378,b378⟩ (.node 8350059 ⟨3,3,false,p198,b198⟩ (.node 8349996 ⟨3,3,false,p4,b4⟩ (.node 8349975 ⟨3,3,false,p3,b3⟩ (.node 8349954 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 8350017 ⟨3,4,false,p85,b85⟩ .empty .empty)) (.node 8350101 ⟨3,3,false,p200,b200⟩ (.node 8350080 ⟨3,3,false,p199,b199⟩ .empty .empty) (.node 8350122 ⟨3,4,false,p281,b281⟩ .empty .empty))) (.node 8350269 ⟨3,3,false,p686,b686⟩ (.node 8350206 ⟨3,3,false,p460,b460⟩ (.node 8350185 ⟨3,3,false,p459,b459⟩ .empty .empty) (.node 8350227 ⟨3,4,false,p541,b541⟩ .empty .empty)) (.node 8350311 ⟨3,3,false,p688,b688⟩ (.node 8350290 ⟨3,3,false,p687,b687⟩ .empty .empty) (.node 8350332 ⟨3,4,false,p769,b769⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p898 : PartialMachine 4 := unpackPartial4 12434013
noncomputable def d898 : SubtreeDB4 := (.node 14767785 ⟨3,3,false,p1227,b1227⟩ (.node 13795380 ⟨3,3,false,p1127,b1127⟩ (.node 13211937 ⟨3,3,false,p981,b981⟩ (.node 13017456 ⟨3,3,false,p980,b980⟩ (.node 12822975 ⟨3,3,false,p899,b899⟩ .empty .empty) .empty) (.node 13406418 ⟨3,4,false,p982,b982⟩ .empty .empty)) (.node 14184342 ⟨3,3,false,p1129,b1129⟩ (.node 13989861 ⟨3,3,false,p1128,b1128⟩ .empty .empty) (.node 14378823 ⟨3,4,false,p1130,b1130⟩ .empty .empty))) (.node 15740190 ⟨3,3,false,p1471,b1471⟩ (.node 15156747 ⟨3,3,false,p1309,b1309⟩ (.node 14962266 ⟨3,3,false,p1308,b1308⟩ .empty .empty) (.node 15351228 ⟨3,4,false,p1310,b1310⟩ .empty .empty)) (.node 16129152 ⟨3,3,false,p1473,b1473⟩ (.node 15934671 ⟨3,3,false,p1472,b1472⟩ .empty .empty) (.node 16323633 ⟨3,4,false,p1474,b1474⟩ .empty .empty))))
theorem b898 : SubtreeBound4 4 3 false p898 :=
  checkPartition4_sound d898 _ _ _ _ (by decide +kernel)
noncomputable def p1587 : PartialMachine 4 := unpackPartial4 16518114
noncomputable def d1587 : SubtreeDB4 := (.node 18851886 ⟨3,3,false,p1676,b1676⟩ (.node 17879481 ⟨3,3,false,p1640,b1640⟩ (.node 17296038 ⟨3,3,false,p1590,b1590⟩ (.node 17101557 ⟨3,3,false,p1589,b1589⟩ (.node 16907076 ⟨3,3,false,p1588,b1588⟩ .empty .empty) .empty) (.node 17490519 ⟨3,4,false,p1591,b1591⟩ .empty .empty)) (.node 18268443 ⟨3,3,false,p1642,b1642⟩ (.node 18073962 ⟨3,3,false,p1641,b1641⟩ .empty .empty) (.node 18462924 ⟨3,4,false,p1643,b1643⟩ .empty .empty))) (.node 19824291 ⟨3,3,false,p1872,b1872⟩ (.node 19240848 ⟨3,3,false,p1758,b1758⟩ (.node 19046367 ⟨3,3,false,p1757,b1757⟩ .empty .empty) (.node 19435329 ⟨3,4,false,p1759,b1759⟩ .empty .empty)) (.node 20213253 ⟨3,3,false,p1874,b1874⟩ (.node 20018772 ⟨3,3,false,p1873,b1873⟩ .empty .empty) (.node 20407734 ⟨3,4,false,p1875,b1875⟩ .empty .empty))))
theorem b1587 : SubtreeBound4 4 3 false p1587 :=
  checkPartition4_sound d1587 _ _ _ _ (by decide +kernel)
noncomputable def p1956 : PartialMachine 4 := unpackPartial4 20602215
noncomputable def d1956 : SubtreeDB4 := (.node 21633664707 ⟨3,4,false,p2365,b2365⟩ (.node 12628222002 ⟨3,4,false,p2169,b2169⟩ (.node 7224956379 ⟨3,4,false,p1959,b1959⟩ (.node 5423867838 ⟨3,4,false,p1958,b1958⟩ (.node 3622779297 ⟨3,4,false,p1957,b1957⟩ .empty .empty) .empty) (.node 9026044920 ⟨3,4,false,p2072,b2072⟩ .empty .empty)) (.node 16230399084 ⟨3,4,false,p2171,b2171⟩ (.node 14429310543 ⟨3,4,false,p2170,b2170⟩ .empty .empty) (.node 18031487625 ⟨3,4,false,p2268,b2268⟩ .empty .empty))) (.node 30639107412 ⟨3,4,false,p2801,b2801⟩ (.node 25235841789 ⟨3,4,false,p2543,b2543⟩ (.node 23434753248 ⟨3,4,false,p2542,b2542⟩ .empty .empty) (.node 27036930330 ⟨3,4,false,p2672,b2672⟩ .empty .empty)) (.node 34241284494 ⟨3,4,false,p2803,b2803⟩ (.node 32440195953 ⟨3,4,false,p2802,b2802⟩ .empty .empty) (.node 36042373035 ⟨3,4,false,p2916,b2916⟩ .empty .empty))))
theorem b1956 : SubtreeBound4 4 4 false p1956 :=
  checkPartition4_sound d1956 _ _ _ _ (by decide +kernel)
noncomputable def p3062 : PartialMachine 4 := unpackPartial4 32854518
noncomputable def d3062 : SubtreeDB4 := (.node 35188290 ⟨3,3,false,p3359,b3359⟩ (.node 34215885 ⟨3,3,false,p3291,b3291⟩ (.node 33632442 ⟨3,3,false,p3145,b3145⟩ (.node 33437961 ⟨3,3,false,p3144,b3144⟩ (.node 33243480 ⟨3,3,false,p3063,b3063⟩ .empty .empty) .empty) (.node 33826923 ⟨3,4,false,p3146,b3146⟩ .empty .empty)) (.node 34604847 ⟨3,3,false,p3293,b3293⟩ (.node 34410366 ⟨3,3,false,p3292,b3292⟩ .empty .empty) (.node 34799328 ⟨3,4,false,p3294,b3294⟩ .empty .empty))) (.node 36160695 ⟨3,3,false,p3587,b3587⟩ (.node 35577252 ⟨3,3,false,p3441,b3441⟩ (.node 35382771 ⟨3,3,false,p3440,b3440⟩ .empty .empty) (.node 35771733 ⟨3,4,false,p3442,b3442⟩ .empty .empty)) (.node 36549657 ⟨3,3,false,p3589,b3589⟩ (.node 36355176 ⟨3,3,false,p3588,b3588⟩ .empty .empty) (.node 36744138 ⟨3,4,false,p3590,b3590⟩ .empty .empty))))
theorem b3062 : SubtreeBound4 4 3 false p3062 :=
  checkPartition4_sound d3062 _ _ _ _ (by decide +kernel)
noncomputable def p3671 : PartialMachine 4 := unpackPartial4 36938619
noncomputable def d3671 : SubtreeDB4 := (.node 39272391 ⟨3,3,false,p3856,b3856⟩ (.node 38299986 ⟨3,3,false,p3788,b3788⟩ (.node 37716543 ⟨3,3,false,p3674,b3674⟩ (.node 37522062 ⟨3,3,false,p3673,b3673⟩ (.node 37327581 ⟨3,3,false,p3672,b3672⟩ .empty .empty) .empty) (.node 37911024 ⟨3,4,false,p3675,b3675⟩ .empty .empty)) (.node 38688948 ⟨3,3,false,p3790,b3790⟩ (.node 38494467 ⟨3,3,false,p3789,b3789⟩ .empty .empty) (.node 38883429 ⟨3,4,false,p3791,b3791⟩ .empty .empty))) (.node 40244796 ⟨3,3,false,p4132,b4132⟩ (.node 39661353 ⟨3,3,false,p3938,b3938⟩ (.node 39466872 ⟨3,3,false,p3937,b3937⟩ .empty .empty) (.node 39855834 ⟨3,4,false,p3939,b3939⟩ .empty .empty)) (.node 40633758 ⟨3,3,false,p4134,b4134⟩ (.node 40439277 ⟨3,3,false,p4133,b4133⟩ .empty .empty) (.node 40828239 ⟨3,4,false,p4135,b4135⟩ .empty .empty))))
theorem b3671 : SubtreeBound4 4 3 false p3671 :=
  checkPartition4_sound d3671 _ _ _ _ (by decide +kernel)
noncomputable def p4216 : PartialMachine 4 := unpackPartial4 41022720
noncomputable def d4216 : SubtreeDB4 := (.node 1070216172 ⟨3,4,false,p4657,b4657⟩ (.node 641385567 ⟨3,4,false,p4429,b4429⟩ (.node 384087204 ⟨3,4,false,p4219,b4219⟩ (.node 298321083 ⟨3,4,false,p4218,b4218⟩ (.node 212554962 ⟨3,4,false,p4217,b4217⟩ .empty .empty) .empty) (.node 469853325 ⟨3,4,false,p4332,b4332⟩ .empty .empty)) (.node 812917809 ⟨3,4,false,p4559,b4559⟩ (.node 727151688 ⟨3,4,false,p4430,b4430⟩ .empty .empty) (.node 898683930 ⟨3,4,false,p4656,b4656⟩ .empty .empty))) (.node 1499046777 ⟨3,4,false,p5237,b5237⟩ (.node 1241748414 ⟨3,4,false,p4899,b4899⟩ (.node 1155982293 ⟨3,4,false,p4786,b4786⟩ .empty .empty) (.node 1327514535 ⟨3,4,false,p5092,b5092⟩ .empty .empty)) (.node 1670579019 ⟨3,4,false,p5239,b5239⟩ (.node 1584812898 ⟨3,4,false,p5238,b5238⟩ .empty .empty) (.node 1756345140 ⟨3,4,false,p5352,b5352⟩ .empty .empty))))
theorem b4216 : SubtreeBound4 4 4 false p4216 :=
  checkPartition4_sound d4216 _ _ _ _ (by decide +kernel)
noncomputable def p5353 : PartialMachine 4 := unpackPartial4 49190922
noncomputable def d5353 : SubtreeDB4 := (.node 49191174 ⟨3,3,false,p5922,b5922⟩ (.node 49191069 ⟨3,3,false,p5598,b5598⟩ (.node 49191006 ⟨3,3,false,p5356,b5356⟩ (.node 49190985 ⟨3,3,false,p5355,b5355⟩ (.node 49190964 ⟨3,3,false,p5354,b5354⟩ .empty .empty) .empty) (.node 49191027 ⟨3,4,false,p5437,b5437⟩ .empty .empty)) (.node 49191111 ⟨3,3,false,p5680,b5680⟩ (.node 49191090 ⟨3,3,false,p5599,b5599⟩ .empty .empty) (.node 49191132 ⟨3,4,false,p5761,b5761⟩ .empty .empty))) (.node 49191279 ⟨3,3,false,p6150,b6150⟩ (.node 49191216 ⟨3,3,false,p5924,b5924⟩ (.node 49191195 ⟨3,3,false,p5923,b5923⟩ .empty .empty) (.node 49191237 ⟨3,4,false,p6005,b6005⟩ .empty .empty)) (.node 49191321 ⟨3,3,false,p6232,b6232⟩ (.node 49191300 ⟨3,3,false,p6151,b6151⟩ .empty .empty) (.node 49191342 ⟨3,4,false,p6233,b6233⟩ .empty .empty))))
theorem b5353 : SubtreeBound4 4 3 false p5353 :=
  checkPartition4_sound d5353 _ _ _ _ (by decide +kernel)
noncomputable def p6411 : PartialMachine 4 := unpackPartial4 57359124
noncomputable def d6411 : SubtreeDB4 := (.node 59692896 ⟨3,3,false,p6756,b6756⟩ (.node 58720491 ⟨3,3,false,p6496,b6496⟩ (.node 58137048 ⟨3,3,false,p6414,b6414⟩ (.node 57942567 ⟨3,3,false,p6413,b6413⟩ (.node 57748086 ⟨3,3,false,p6412,b6412⟩ .empty .empty) .empty) (.node 58331529 ⟨3,4,false,p6415,b6415⟩ .empty .empty)) (.node 59109453 ⟨3,3,false,p6578,b6578⟩ (.node 58914972 ⟨3,3,false,p6577,b6577⟩ .empty .empty) (.node 59303934 ⟨3,4,false,p6579,b6579⟩ .empty .empty))) (.node 60665301 ⟨3,3,false,p6840,b6840⟩ (.node 60081858 ⟨3,3,false,p6758,b6758⟩ (.node 59887377 ⟨3,3,false,p6757,b6757⟩ .empty .empty) (.node 60276339 ⟨3,4,false,p6759,b6759⟩ .empty .empty)) (.node 61054263 ⟨3,3,false,p6922,b6922⟩ (.node 60859782 ⟨3,3,false,p6921,b6921⟩ .empty .empty) (.node 61248744 ⟨3,4,false,p6923,b6923⟩ .empty .empty))))
theorem b6411 : SubtreeBound4 4 3 false p6411 :=
  checkPartition4_sound d6411 _ _ _ _ (by decide +kernel)
noncomputable def p7132 : PartialMachine 4 := unpackPartial4 61443225
noncomputable def d7132 : SubtreeDB4 := (.node 21674505717 ⟨3,4,false,p7941,b7941⟩ (.node 12669063012 ⟨3,4,false,p7409,b7409⟩ (.node 7265797389 ⟨3,4,false,p7135,b7135⟩ (.node 5464708848 ⟨3,4,false,p7134,b7134⟩ (.node 3663620307 ⟨3,4,false,p7133,b7133⟩ .empty .empty) .empty) (.node 9066885930 ⟨3,4,false,p7280,b7280⟩ .empty .empty)) (.node 16271240094 ⟨3,4,false,p7683,b7683⟩ (.node 14470151553 ⟨3,4,false,p7570,b7570⟩ .empty .empty) (.node 18072328635 ⟨3,4,false,p7844,b7844⟩ .empty .empty))) (.node 30679948422 ⟨3,4,false,p8265,b8265⟩ (.node 25276682799 ⟨3,4,false,p8039,b8039⟩ (.node 23475594258 ⟨3,4,false,p8038,b8038⟩ .empty .empty) (.node 27077771340 ⟨3,4,false,p8184,b8184⟩ .empty .empty)) (.node 34282125504 ⟨3,4,false,p8491,b8491⟩ (.node 32481036963 ⟨3,4,false,p8410,b8410⟩ .empty .empty) (.node 36083214045 ⟨3,4,false,p8492,b8492⟩ .empty .empty))))
theorem b7132 : SubtreeBound4 4 4 false p7132 :=
  checkPartition4_sound d7132 _ _ _ _ (by decide +kernel)
noncomputable def p8591 : PartialMachine 4 := unpackPartial4 77779629
noncomputable def d8591 : SubtreeDB4 := (.node 80113401 ⟨3,3,false,p8888,b8888⟩ (.node 79140996 ⟨3,3,false,p8820,b8820⟩ (.node 78557553 ⟨3,3,false,p8674,b8674⟩ (.node 78363072 ⟨3,3,false,p8673,b8673⟩ (.node 78168591 ⟨3,3,false,p8592,b8592⟩ .empty .empty) .empty) (.node 78752034 ⟨3,4,false,p8675,b8675⟩ .empty .empty)) (.node 79529958 ⟨3,3,false,p8822,b8822⟩ (.node 79335477 ⟨3,3,false,p8821,b8821⟩ .empty .empty) (.node 79724439 ⟨3,4,false,p8823,b8823⟩ .empty .empty))) (.node 81085806 ⟨3,3,false,p9132,b9132⟩ (.node 80502363 ⟨3,3,false,p8970,b8970⟩ (.node 80307882 ⟨3,3,false,p8969,b8969⟩ .empty .empty) (.node 80696844 ⟨3,4,false,p8971,b8971⟩ .empty .empty)) (.node 81474768 ⟨3,3,false,p9134,b9134⟩ (.node 81280287 ⟨3,3,false,p9133,b9133⟩ .empty .empty) (.node 81669249 ⟨3,4,false,p9135,b9135⟩ .empty .empty))))
theorem b8591 : SubtreeBound4 4 3 false p8591 :=
  checkPartition4_sound d8591 _ _ _ _ (by decide +kernel)
noncomputable def p9216 : PartialMachine 4 := unpackPartial4 81863730
noncomputable def d9216 : SubtreeDB4 := (.node 1111057182 ⟨3,4,false,p9785,b9785⟩ (.node 682226577 ⟨3,4,false,p9605,b9605⟩ (.node 424928214 ⟨3,4,false,p9491,b9491⟩ (.node 339162093 ⟨3,4,false,p9378,b9378⟩ (.node 253395972 ⟨3,4,false,p9217,b9217⟩ .empty .empty) .empty) (.node 510694335 ⟨3,4,false,p9492,b9492⟩ .empty .empty)) (.node 853758819 ⟨3,4,false,p9703,b9703⟩ (.node 767992698 ⟨3,4,false,p9606,b9606⟩ .empty .empty) (.node 939524940 ⟨3,4,false,p9784,b9784⟩ .empty .empty))) (.node 1539887787 ⟨3,4,false,p10269,b10269⟩ (.node 1282589424 ⟨3,4,false,p9979,b9979⟩ (.node 1196823303 ⟨3,4,false,p9978,b9978⟩ .empty .empty) (.node 1368355545 ⟨3,4,false,p10124,b10124⟩ .empty .empty)) (.node 1711420029 ⟨3,4,false,p10271,b10271⟩ (.node 1625653908 ⟨3,4,false,p10270,b10270⟩ .empty .empty) (.node 1797186150 ⟨3,4,false,p10384,b10384⟩ .empty .empty))))
theorem b9216 : SubtreeBound4 4 4 false p9216 :=
  checkPartition4_sound d9216 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part166
