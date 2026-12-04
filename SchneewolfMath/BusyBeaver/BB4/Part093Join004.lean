import SchneewolfMath.BusyBeaver.BB4.Part093Join000
import SchneewolfMath.BusyBeaver.BB4.Part093Join001
import SchneewolfMath.BusyBeaver.BB4.Part093Join002
import SchneewolfMath.BusyBeaver.BB4.Part093Join003
import SchneewolfMath.BusyBeaver.BB4.Part093Tree000
import SchneewolfMath.BusyBeaver.BB4.Part093Tree001
import SchneewolfMath.BusyBeaver.BB4.Part093Tree002
import SchneewolfMath.BusyBeaver.BB4.Part093Tree003
import SchneewolfMath.BusyBeaver.BB4.Part093Tree004
import SchneewolfMath.BusyBeaver.BB4.Part093Tree005
import SchneewolfMath.BusyBeaver.BB4.Part093Tree006
import SchneewolfMath.BusyBeaver.BB4.Part093Tree007
import SchneewolfMath.BusyBeaver.BB4.Part093Tree008
import SchneewolfMath.BusyBeaver.BB4.Part093Tree009
import SchneewolfMath.BusyBeaver.BB4.Part093Tree010
import SchneewolfMath.BusyBeaver.BB4.Part093Tree011
import SchneewolfMath.BusyBeaver.BB4.Part093Tree012
import SchneewolfMath.BusyBeaver.BB4.Part093Tree013
import SchneewolfMath.BusyBeaver.BB4.Part093Tree016
import SchneewolfMath.BusyBeaver.BB4.Part093Tree018
import SchneewolfMath.BusyBeaver.BB4.Part093Tree021
import SchneewolfMath.BusyBeaver.BB4.Part093Tree022
import SchneewolfMath.BusyBeaver.BB4.Part093Tree023
import SchneewolfMath.BusyBeaver.BB4.Part093Tree024
import SchneewolfMath.BusyBeaver.BB4.Part093Tree025
import SchneewolfMath.BusyBeaver.BB4.Part093Tree028
import SchneewolfMath.BusyBeaver.BB4.Part093Tree029
import SchneewolfMath.BusyBeaver.BB4.Part093Tree030
import SchneewolfMath.BusyBeaver.BB4.Part093Tree031
import SchneewolfMath.BusyBeaver.BB4.Part093Tree032
import SchneewolfMath.BusyBeaver.BB4.Part093Tree033
import SchneewolfMath.BusyBeaver.BB4.Part093Tree035
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part093
noncomputable def p4 : PartialMachine 4 := unpackPartial4 973599
noncomputable def d4 : SubtreeDB4 := (.node 1030167051 ⟨3,4,false,p253,b253⟩ (.node 601336446 ⟨3,4,false,p9,b9⟩ (.node 344038083 ⟨3,4,false,p7,b7⟩ (.node 258271962 ⟨3,4,false,p6,b6⟩ (.node 172505841 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 429804204 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 772868688 ⟨3,4,false,p203,b203⟩ (.node 687102567 ⟨3,4,false,p202,b202⟩ .empty .empty) (.node 858634809 ⟨3,4,false,p204,b204⟩ .empty .empty))) (.node 1458997656 ⟨3,4,false,p449,b449⟩ (.node 1201699293 ⟨3,4,false,p447,b447⟩ (.node 1115933172 ⟨3,4,false,p446,b446⟩ .empty .empty) (.node 1287465414 ⟨3,4,false,p448,b448⟩ .empty .empty)) (.node 1630529898 ⟨3,4,false,p691,b691⟩ (.node 1544763777 ⟨3,4,false,p690,b690⟩ .empty .empty) (.node 1716296019 ⟨3,4,false,p804,b804⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p982 : PartialMachine 4 := unpackPartial4 1557042
noncomputable def d982 : SubtreeDB4 := (.node 1668174 ⟨3,3,false,p1103,b1103⟩ (.node 1621869 ⟨3,3,false,p1051,b1051⟩ (.node 1594086 ⟨3,3,false,p985,b985⟩ (.node 1584825 ⟨3,3,false,p984,b984⟩ (.node 1575564 ⟨3,3,false,p983,b983⟩ .empty .empty) .empty) (.node 1603347 ⟨3,4,false,p986,b986⟩ .empty .empty)) (.node 1640391 ⟨3,3,false,p1053,b1053⟩ (.node 1631130 ⟨3,3,false,p1052,b1052⟩ .empty .empty) (.node 1649652 ⟨3,4,false,p1054,b1054⟩ .empty .empty))) (.node 1714479 ⟨3,3,false,p1235,b1235⟩ (.node 1686696 ⟨3,3,false,p1105,b1105⟩ (.node 1677435 ⟨3,3,false,p1104,b1104⟩ .empty .empty) (.node 1695957 ⟨3,4,false,p1106,b1106⟩ .empty .empty)) (.node 1733001 ⟨3,3,false,p1317,b1317⟩ (.node 1723740 ⟨3,3,false,p1316,b1316⟩ .empty .empty) (.node 1742262 ⟨3,4,false,p1398,b1398⟩ .empty .empty))))
theorem b982 : SubtreeBound4 4 3 false p982 :=
  checkPartition4_sound d982 _ _ _ _ (by decide +kernel)
noncomputable def p1575 : PartialMachine 4 := unpackPartial4 1751523
noncomputable def d1575 : SubtreeDB4 := (.node 50760735 ⟨3,3,false,p1680,b1680⟩ (.node 30340230 ⟨3,3,false,p1628,b1628⟩ (.node 18087927 ⟨3,3,false,p1578,b1578⟩ (.node 14003826 ⟨3,3,false,p1577,b1577⟩ (.node 9919725 ⟨3,3,false,p1576,b1576⟩ .empty .empty) .empty) (.node 22172028 ⟨3,4,false,p1579,b1579⟩ .empty .empty)) (.node 38508432 ⟨3,3,false,p1630,b1630⟩ (.node 34424331 ⟨3,3,false,p1629,b1629⟩ .empty .empty) (.node 42592533 ⟨3,4,false,p1631,b1631⟩ .empty .empty))) (.node 71181240 ⟨3,3,false,p1876,b1876⟩ (.node 58928937 ⟨3,3,false,p1762,b1762⟩ (.node 54844836 ⟨3,3,false,p1761,b1761⟩ .empty .empty) (.node 63013038 ⟨3,4,false,p1763,b1763⟩ .empty .empty)) (.node 79349442 ⟨3,3,false,p1878,b1878⟩ (.node 75265341 ⟨3,3,false,p1877,b1877⟩ .empty .empty) (.node 83433543 ⟨3,4,false,p1879,b1879⟩ .empty .empty))))
theorem b1575 : SubtreeBound4 4 3 false p1575 :=
  checkPartition4_sound d1575 _ _ _ _ (by decide +kernel)
noncomputable def p2040 : PartialMachine 4 := unpackPartial4 1946004
noncomputable def d2040 : SubtreeDB4 := (.node 21615008496 ⟨3,4,false,p2241,b2241⟩ (.node 12609565791 ⟨3,4,false,p2141,b2141⟩ (.node 7206300168 ⟨3,4,false,p2043,b2043⟩ (.node 5405211627 ⟨3,4,false,p2042,b2042⟩ (.node 3604123086 ⟨3,4,false,p2041,b2041⟩ .empty .empty) .empty) (.node 9007388709 ⟨3,4,false,p2092,b2092⟩ .empty .empty)) (.node 16211742873 ⟨3,4,false,p2143,b2143⟩ (.node 14410654332 ⟨3,4,false,p2142,b2142⟩ .empty .empty) (.node 18012831414 ⟨3,4,false,p2192,b2192⟩ .empty .empty))) (.node 30620451201 ⟨3,4,false,p2517,b2517⟩ (.node 25217185578 ⟨3,4,false,p2403,b2403⟩ (.node 23416097037 ⟨3,4,false,p2402,b2402⟩ .empty .empty) (.node 27018274119 ⟨3,4,false,p2404,b2404⟩ .empty .empty)) (.node 34222628283 ⟨3,4,false,p2695,b2695⟩ (.node 32421539742 ⟨3,4,false,p2694,b2694⟩ .empty .empty) (.node 36023716824 ⟨3,4,false,p2776,b2776⟩ .empty .empty))))
theorem b2040 : SubtreeBound4 4 4 false p2040 :=
  checkPartition4_sound d2040 _ _ _ _ (by decide +kernel)
noncomputable def p2921 : PartialMachine 4 := unpackPartial4 2334966
noncomputable def d2921 : SubtreeDB4 := (.node 2446098 ⟨3,3,false,p3346,b3346⟩ (.node 2399793 ⟨3,3,false,p3102,b3102⟩ (.node 2372010 ⟨3,3,false,p2924,b2924⟩ (.node 2362749 ⟨3,3,false,p2923,b2923⟩ (.node 2353488 ⟨3,3,false,p2922,b2922⟩ .empty .empty) .empty) (.node 2381271 ⟨3,4,false,p3005,b3005⟩ .empty .empty)) (.node 2418315 ⟨3,3,false,p3104,b3104⟩ (.node 2409054 ⟨3,3,false,p3103,b3103⟩ .empty .empty) (.node 2427576 ⟨3,4,false,p3185,b3185⟩ .empty .empty))) (.node 2492403 ⟨3,3,false,p3574,b3574⟩ (.node 2464620 ⟨3,3,false,p3348,b3348⟩ (.node 2455359 ⟨3,3,false,p3347,b3347⟩ .empty .empty) (.node 2473881 ⟨3,4,false,p3429,b3429⟩ .empty .empty)) (.node 2510925 ⟨3,3,false,p3736,b3736⟩ (.node 2501664 ⟨3,3,false,p3655,b3655⟩ .empty .empty) (.node 2520186 ⟨3,4,false,p3817,b3817⟩ .empty .empty))))
theorem b2921 : SubtreeBound4 4 3 false p2921 :=
  checkPartition4_sound d2921 _ _ _ _ (by decide +kernel)
noncomputable def p4076 : PartialMachine 4 := unpackPartial4 2918409
noncomputable def d4076 : SubtreeDB4 := (.node 1032111861 ⟨3,4,false,p4421,b4421⟩ (.node 603281256 ⟨3,4,false,p4081,b4081⟩ (.node 345982893 ⟨3,4,false,p4079,b4079⟩ (.node 260216772 ⟨3,4,false,p4078,b4078⟩ (.node 174450651 ⟨3,4,false,p4077,b4077⟩ .empty .empty) .empty) (.node 431749014 ⟨3,4,false,p4080,b4080⟩ .empty .empty)) (.node 774813498 ⟨3,4,false,p4195,b4195⟩ (.node 689047377 ⟨3,4,false,p4082,b4082⟩ .empty .empty) (.node 860579619 ⟨3,4,false,p4308,b4308⟩ .empty .empty))) (.node 1460942466 ⟨3,4,false,p4617,b4617⟩ (.node 1203644103 ⟨3,4,false,p4615,b4615⟩ (.node 1117877982 ⟨3,4,false,p4614,b4614⟩ .empty .empty) (.node 1289410224 ⟨3,4,false,p4616,b4616⟩ .empty .empty)) (.node 1632474708 ⟨3,4,false,p4955,b4955⟩ (.node 1546708587 ⟨3,4,false,p4746,b4746⟩ .empty .empty) (.node 1718240829 ⟨3,4,false,p5132,b5132⟩ .empty .empty))))
theorem b4076 : SubtreeBound4 4 4 false p4076 :=
  checkPartition4_sound d4076 _ _ _ _ (by decide +kernel)
noncomputable def p5293 : PartialMachine 4 := unpackPartial4 3307371
noncomputable def d5293 : SubtreeDB4 := (.node 52316583 ⟨3,3,false,p5670,b5670⟩ (.node 31896078 ⟨3,3,false,p5490,b5490⟩ (.node 19643775 ⟨3,3,false,p5296,b5296⟩ (.node 15559674 ⟨3,3,false,p5295,b5295⟩ (.node 11475573 ⟨3,3,false,p5294,b5294⟩ .empty .empty) .empty) (.node 23727876 ⟨3,4,false,p5377,b5377⟩ .empty .empty)) (.node 40064280 ⟨3,3,false,p5572,b5572⟩ (.node 35980179 ⟨3,3,false,p5491,b5491⟩ .empty .empty) (.node 44148381 ⟨3,4,false,p5573,b5573⟩ .empty .empty))) (.node 72737088 ⟨3,3,false,p5882,b5882⟩ (.node 60484785 ⟨3,3,false,p5752,b5752⟩ (.node 56400684 ⟨3,3,false,p5751,b5751⟩ .empty .empty) (.node 64568886 ⟨3,4,false,p5753,b5753⟩ .empty .empty)) (.node 80905290 ⟨3,3,false,p5964,b5964⟩ (.node 76821189 ⟨3,3,false,p5883,b5883⟩ .empty .empty) (.node 84989391 ⟨3,4,false,p5965,b5965⟩ .empty .empty))))
theorem b5293 : SubtreeBound4 4 3 false p5293 :=
  checkPartition4_sound d5293 _ _ _ _ (by decide +kernel)
noncomputable def p6094 : PartialMachine 4 := unpackPartial4 3501852
noncomputable def d6094 : SubtreeDB4 := (.node 3612984 ⟨3,3,false,p6487,b6487⟩ (.node 3566679 ⟨3,3,false,p6291,b6291⟩ (.node 3538896 ⟨3,3,false,p6097,b6097⟩ (.node 3529635 ⟨3,3,false,p6096,b6096⟩ (.node 3520374 ⟨3,3,false,p6095,b6095⟩ .empty .empty) .empty) (.node 3548157 ⟨3,4,false,p6178,b6178⟩ .empty .empty)) (.node 3585201 ⟨3,3,false,p6373,b6373⟩ (.node 3575940 ⟨3,3,false,p6292,b6292⟩ .empty .empty) (.node 3594462 ⟨3,4,false,p6374,b6374⟩ .empty .empty))) (.node 3659289 ⟨3,3,false,p6715,b6715⟩ (.node 3631506 ⟨3,3,false,p6489,b6489⟩ (.node 3622245 ⟨3,3,false,p6488,b6488⟩ .empty .empty) (.node 3640767 ⟨3,4,false,p6570,b6570⟩ .empty .empty)) (.node 3677811 ⟨3,3,false,p6877,b6877⟩ (.node 3668550 ⟨3,3,false,p6796,b6796⟩ .empty .empty) (.node 3687072 ⟨3,4,false,p6958,b6958⟩ .empty .empty))))
theorem b6094 : SubtreeBound4 4 3 false p6094 :=
  checkPartition4_sound d6094 _ _ _ _ (by decide +kernel)
noncomputable def p7151 : PartialMachine 4 := unpackPartial4 3696333
noncomputable def d7151 : SubtreeDB4 := (.node 52705545 ⟨3,3,false,p7528,b7528⟩ (.node 32285040 ⟨3,3,false,p7348,b7348⟩ (.node 20032737 ⟨3,3,false,p7234,b7234⟩ (.node 15948636 ⟨3,3,false,p7153,b7153⟩ (.node 11864535 ⟨3,3,false,p7152,b7152⟩ .empty .empty) .empty) (.node 24116838 ⟨3,4,false,p7235,b7235⟩ .empty .empty)) (.node 40453242 ⟨3,3,false,p7430,b7430⟩ (.node 36369141 ⟨3,3,false,p7349,b7349⟩ .empty .empty) (.node 44537343 ⟨3,4,false,p7431,b7431⟩ .empty .empty))) (.node 73126050 ⟨3,3,false,p7788,b7788⟩ (.node 60873747 ⟨3,3,false,p7610,b7610⟩ (.node 56789646 ⟨3,3,false,p7529,b7529⟩ .empty .empty) (.node 64957848 ⟨3,4,false,p7611,b7611⟩ .empty .empty)) (.node 81294252 ⟨3,3,false,p7870,b7870⟩ (.node 77210151 ⟨3,3,false,p7789,b7789⟩ .empty .empty) (.node 85378353 ⟨3,4,false,p7871,b7871⟩ .empty .empty))))
theorem b7151 : SubtreeBound4 4 3 false p7151 :=
  checkPartition4_sound d7151 _ _ _ _ (by decide +kernel)
noncomputable def p8048 : PartialMachine 4 := unpackPartial4 3890814
noncomputable def d8048 : SubtreeDB4 := (.node 21616953306 ⟨3,4,false,p8809,b8809⟩ (.node 12611510601 ⟨3,4,false,p8405,b8405⟩ (.node 7208244978 ⟨3,4,false,p8195,b8195⟩ (.node 5407156437 ⟨3,4,false,p8050,b8050⟩ (.node 3606067896 ⟨3,4,false,p8049,b8049⟩ .empty .empty) .empty) (.node 9009333519 ⟨3,4,false,p8340,b8340⟩ .empty .empty)) (.node 16213687683 ⟨3,4,false,p8567,b8567⟩ (.node 14412599142 ⟨3,4,false,p8406,b8406⟩ .empty .empty) (.node 18014776224 ⟨3,4,false,p8728,b8728⟩ .empty .empty))) (.node 30622396011 ⟨3,4,false,p9213,b9213⟩ (.node 25219130388 ⟨3,4,false,p8939,b8939⟩ (.node 23418041847 ⟨3,4,false,p8810,b8810⟩ .empty .empty) (.node 27020218929 ⟨3,4,false,p9084,b9084⟩ .empty .empty)) (.node 34224573093 ⟨3,4,false,p9551,b9551⟩ (.node 32423484552 ⟨3,4,false,p9390,b9390⟩ .empty .empty) (.node 36025661634 ⟨3,4,false,p9728,b9728⟩ .empty .empty))))
theorem b8048 : SubtreeBound4 4 4 false p8048 :=
  checkPartition4_sound d8048 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part093
