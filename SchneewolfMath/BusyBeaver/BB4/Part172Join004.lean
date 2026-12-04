import SchneewolfMath.BusyBeaver.BB4.Part172Join000
import SchneewolfMath.BusyBeaver.BB4.Part172Join001
import SchneewolfMath.BusyBeaver.BB4.Part172Join002
import SchneewolfMath.BusyBeaver.BB4.Part172Join003
import SchneewolfMath.BusyBeaver.BB4.Part172Tree000
import SchneewolfMath.BusyBeaver.BB4.Part172Tree001
import SchneewolfMath.BusyBeaver.BB4.Part172Tree002
import SchneewolfMath.BusyBeaver.BB4.Part172Tree003
import SchneewolfMath.BusyBeaver.BB4.Part172Tree004
import SchneewolfMath.BusyBeaver.BB4.Part172Tree005
import SchneewolfMath.BusyBeaver.BB4.Part172Tree006
import SchneewolfMath.BusyBeaver.BB4.Part172Tree007
import SchneewolfMath.BusyBeaver.BB4.Part172Tree008
import SchneewolfMath.BusyBeaver.BB4.Part172Tree009
import SchneewolfMath.BusyBeaver.BB4.Part172Tree010
import SchneewolfMath.BusyBeaver.BB4.Part172Tree011
import SchneewolfMath.BusyBeaver.BB4.Part172Tree012
import SchneewolfMath.BusyBeaver.BB4.Part172Tree013
import SchneewolfMath.BusyBeaver.BB4.Part172Tree014
import SchneewolfMath.BusyBeaver.BB4.Part172Tree016
import SchneewolfMath.BusyBeaver.BB4.Part172Tree017
import SchneewolfMath.BusyBeaver.BB4.Part172Tree018
import SchneewolfMath.BusyBeaver.BB4.Part172Tree019
import SchneewolfMath.BusyBeaver.BB4.Part172Tree020
import SchneewolfMath.BusyBeaver.BB4.Part172Tree021
import SchneewolfMath.BusyBeaver.BB4.Part172Tree022
import SchneewolfMath.BusyBeaver.BB4.Part172Tree023
import SchneewolfMath.BusyBeaver.BB4.Part172Tree024
import SchneewolfMath.BusyBeaver.BB4.Part172Tree027
import SchneewolfMath.BusyBeaver.BB4.Part172Tree029
import SchneewolfMath.BusyBeaver.BB4.Part172Tree030
import SchneewolfMath.BusyBeaver.BB4.Part172Tree031
import SchneewolfMath.BusyBeaver.BB4.Part172Tree032
import SchneewolfMath.BusyBeaver.BB4.Part172Tree033
import SchneewolfMath.BusyBeaver.BB4.Part172Tree034
import SchneewolfMath.BusyBeaver.BB4.Part172Tree035
import SchneewolfMath.BusyBeaver.BB4.Part172Tree036
import SchneewolfMath.BusyBeaver.BB4.Part172Tree037
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part172
noncomputable def p2 : PartialMachine 4 := unpackPartial4 32706783
noncomputable def d2 : SubtreeDB4 := (.node 35040555 ⟨3,3,false,p283,b283⟩ (.node 34068150 ⟨3,3,false,p71,b71⟩ (.node 33484707 ⟨3,3,false,p5,b5⟩ (.node 33290226 ⟨3,3,false,p4,b4⟩ (.node 33095745 ⟨3,3,false,p3,b3⟩ .empty .empty) .empty) (.node 33679188 ⟨3,4,false,p6,b6⟩ .empty .empty)) (.node 34457112 ⟨3,3,false,p153,b153⟩ (.node 34262631 ⟨3,3,false,p152,b152⟩ .empty .empty) (.node 34651593 ⟨3,4,false,p154,b154⟩ .empty .empty))) (.node 36012960 ⟨3,3,false,p367,b367⟩ (.node 35429517 ⟨3,3,false,p285,b285⟩ (.node 35235036 ⟨3,3,false,p284,b284⟩ .empty .empty) (.node 35623998 ⟨3,4,false,p286,b286⟩ .empty .empty)) (.node 36401922 ⟨3,3,false,p449,b449⟩ (.node 36207441 ⟨3,3,false,p448,b448⟩ .empty .empty) (.node 36596403 ⟨3,4,false,p450,b450⟩ .empty .empty))))
theorem b2 : SubtreeBound4 4 3 false p2 :=
  checkPartition4_sound d2 _ _ _ _ (by decide +kernel)
noncomputable def p595 : PartialMachine 4 := unpackPartial4 32716044
noncomputable def d595 : SubtreeDB4 := (.node 35049816 ⟨3,3,false,p748,b748⟩ (.node 34077411 ⟨3,3,false,p648,b648⟩ (.node 33493968 ⟨3,3,false,p598,b598⟩ (.node 33299487 ⟨3,3,false,p597,b597⟩ (.node 33105006 ⟨3,3,false,p596,b596⟩ .empty .empty) .empty) (.node 33688449 ⟨3,4,false,p599,b599⟩ .empty .empty)) (.node 34466373 ⟨3,3,false,p650,b650⟩ (.node 34271892 ⟨3,3,false,p649,b649⟩ .empty .empty) (.node 34660854 ⟨3,4,false,p651,b651⟩ .empty .empty))) (.node 36022221 ⟨3,3,false,p848,b848⟩ (.node 35438778 ⟨3,3,false,p750,b750⟩ (.node 35244297 ⟨3,3,false,p749,b749⟩ .empty .empty) (.node 35633259 ⟨3,4,false,p751,b751⟩ .empty .empty)) (.node 36411183 ⟨3,3,false,p850,b850⟩ (.node 36216702 ⟨3,3,false,p849,b849⟩ .empty .empty) (.node 36605664 ⟨3,4,false,p851,b851⟩ .empty .empty))))
theorem b595 : SubtreeBound4 4 3 false p595 :=
  checkPartition4_sound d595 _ _ _ _ (by decide +kernel)
noncomputable def p964 : PartialMachine 4 := unpackPartial4 32725305
noncomputable def d964 : SubtreeDB4 := (.node 1061918757 ⟨3,4,false,p1293,b1293⟩ (.node 633088152 ⟨3,4,false,p1145,b1145⟩ (.node 375789789 ⟨3,4,false,p1079,b1079⟩ (.node 290023668 ⟨3,4,false,p966,b966⟩ (.node 204257547 ⟨3,4,false,p965,b965⟩ .empty .empty) .empty) (.node 461555910 ⟨3,4,false,p1144,b1144⟩ .empty .empty)) (.node 804620394 ⟨3,4,false,p1259,b1259⟩ (.node 718854273 ⟨3,4,false,p1146,b1146⟩ .empty .empty) (.node 890386515 ⟨3,4,false,p1292,b1292⟩ .empty .empty))) (.node 1490749362 ⟨3,4,false,p1681,b1681⟩ (.node 1233450999 ⟨3,4,false,p1567,b1567⟩ (.node 1147684878 ⟨3,4,false,p1454,b1454⟩ .empty .empty) (.node 1319217120 ⟨3,4,false,p1680,b1680⟩ .empty .empty)) (.node 1662281604 ⟨3,4,false,p1683,b1683⟩ (.node 1576515483 ⟨3,4,false,p1682,b1682⟩ .empty .empty) (.node 1748047725 ⟨3,4,false,p1764,b1764⟩ .empty .empty))))
theorem b964 : SubtreeBound4 4 4 false p964 :=
  checkPartition4_sound d964 _ _ _ _ (by decide +kernel)
noncomputable def p1766 : PartialMachine 4 := unpackPartial4 32753088
noncomputable def d1766 : SubtreeDB4 := (.node 35086860 ⟨3,3,false,p2095,b2095⟩ (.node 34114455 ⟨3,3,false,p1883,b1883⟩ (.node 33531012 ⟨3,3,false,p1769,b1769⟩ (.node 33336531 ⟨3,3,false,p1768,b1768⟩ (.node 33142050 ⟨3,3,false,p1767,b1767⟩ .empty .empty) .empty) (.node 33725493 ⟨3,4,false,p1770,b1770⟩ .empty .empty)) (.node 34503417 ⟨3,3,false,p1965,b1965⟩ (.node 34308936 ⟨3,3,false,p1964,b1964⟩ .empty .empty) (.node 34697898 ⟨3,4,false,p1966,b1966⟩ .empty .empty))) (.node 36059265 ⟨3,3,false,p2179,b2179⟩ (.node 35475822 ⟨3,3,false,p2097,b2097⟩ (.node 35281341 ⟨3,3,false,p2096,b2096⟩ .empty .empty) (.node 35670303 ⟨3,4,false,p2098,b2098⟩ .empty .empty)) (.node 36448227 ⟨3,3,false,p2261,b2261⟩ (.node 36253746 ⟨3,3,false,p2260,b2260⟩ .empty .empty) (.node 36642708 ⟨3,4,false,p2262,b2262⟩ .empty .empty))))
theorem b1766 : SubtreeBound4 4 3 false p1766 :=
  checkPartition4_sound d1766 _ _ _ _ (by decide +kernel)
noncomputable def p2407 : PartialMachine 4 := unpackPartial4 32762349
noncomputable def d2407 : SubtreeDB4 := (.node 35096121 ⟨3,3,false,p2544,b2544⟩ (.node 34123716 ⟨3,3,false,p2460,b2460⟩ (.node 33540273 ⟨3,3,false,p2410,b2410⟩ (.node 33345792 ⟨3,3,false,p2409,b2409⟩ (.node 33151311 ⟨3,3,false,p2408,b2408⟩ .empty .empty) .empty) (.node 33734754 ⟨3,4,false,p2411,b2411⟩ .empty .empty)) (.node 34512678 ⟨3,3,false,p2462,b2462⟩ (.node 34318197 ⟨3,3,false,p2461,b2461⟩ .empty .empty) (.node 34707159 ⟨3,4,false,p2463,b2463⟩ .empty .empty))) (.node 36068526 ⟨3,3,false,p2660,b2660⟩ (.node 35485083 ⟨3,3,false,p2546,b2546⟩ (.node 35290602 ⟨3,3,false,p2545,b2545⟩ .empty .empty) (.node 35679564 ⟨3,4,false,p2547,b2547⟩ .empty .empty)) (.node 36457488 ⟨3,3,false,p2662,b2662⟩ (.node 36263007 ⟨3,3,false,p2661,b2661⟩ .empty .empty) (.node 36651969 ⟨3,4,false,p2663,b2663⟩ .empty .empty))))
theorem b2407 : SubtreeBound4 4 3 false p2407 :=
  checkPartition4_sound d2407 _ _ _ _ (by decide +kernel)
noncomputable def p2792 : PartialMachine 4 := unpackPartial4 32771610
noncomputable def d2792 : SubtreeDB4 := (.node 1061965062 ⟨3,4,false,p3105,b3105⟩ (.node 633134457 ⟨3,4,false,p2957,b2957⟩ (.node 375836094 ⟨3,4,false,p2907,b2907⟩ (.node 290069973 ⟨3,4,false,p2794,b2794⟩ (.node 204303852 ⟨3,4,false,p2793,b2793⟩ .empty .empty) .empty) (.node 461602215 ⟨3,4,false,p2956,b2956⟩ .empty .empty)) (.node 804666699 ⟨3,4,false,p3087,b3087⟩ (.node 718900578 ⟨3,4,false,p2958,b2958⟩ .empty .empty) (.node 890432820 ⟨3,4,false,p3104,b3104⟩ .empty .empty))) (.node 1490795667 ⟨3,4,false,p3365,b3365⟩ (.node 1233497304 ⟨3,4,false,p3251,b3251⟩ (.node 1147731183 ⟨3,4,false,p3106,b3106⟩ .empty .empty) (.node 1319263425 ⟨3,4,false,p3364,b3364⟩ .empty .empty)) (.node 1662327909 ⟨3,4,false,p3367,b3367⟩ (.node 1576561788 ⟨3,4,false,p3366,b3366⟩ .empty .empty) (.node 1748094030 ⟨3,4,false,p3464,b3464⟩ .empty .empty))))
theorem b2792 : SubtreeBound4 4 4 false p2792 :=
  checkPartition4_sound d2792 _ _ _ _ (by decide +kernel)
noncomputable def p3465 : PartialMachine 4 := unpackPartial4 32790132
noncomputable def d3465 : SubtreeDB4 := (.node 32790384 ⟨3,3,false,p4082,b4082⟩ (.node 32790279 ⟨3,3,false,p3806,b3806⟩ (.node 32790216 ⟨3,3,false,p3548,b3548⟩ (.node 32790195 ⟨3,3,false,p3467,b3467⟩ (.node 32790174 ⟨3,3,false,p3466,b3466⟩ .empty .empty) .empty) (.node 32790237 ⟨3,4,false,p3629,b3629⟩ .empty .empty)) (.node 32790321 ⟨3,3,false,p3808,b3808⟩ (.node 32790300 ⟨3,3,false,p3807,b3807⟩ .empty .empty) (.node 32790342 ⟨3,4,false,p3889,b3889⟩ .empty .empty))) (.node 32790489 ⟨3,3,false,p4390,b4390⟩ (.node 32790426 ⟨3,3,false,p4164,b4164⟩ (.node 32790405 ⟨3,3,false,p4083,b4083⟩ .empty .empty) (.node 32790447 ⟨3,4,false,p4245,b4245⟩ .empty .empty)) (.node 32790531 ⟨3,3,false,p4392,b4392⟩ (.node 32790510 ⟨3,3,false,p4391,b4391⟩ .empty .empty) (.node 32790552 ⟨3,4,false,p4473,b4473⟩ .empty .empty))))
theorem b3465 : SubtreeBound4 4 3 false p3465 :=
  checkPartition4_sound d3465 _ _ _ _ (by decide +kernel)
noncomputable def p4634 : PartialMachine 4 := unpackPartial4 32799393
noncomputable def d4634 : SubtreeDB4 := (.node 35133165 ⟨3,3,false,p4947,b4947⟩ (.node 34160760 ⟨3,3,false,p4703,b4703⟩ (.node 33577317 ⟨3,3,false,p4637,b4637⟩ (.node 33382836 ⟨3,3,false,p4636,b4636⟩ (.node 33188355 ⟨3,3,false,p4635,b4635⟩ .empty .empty) .empty) (.node 33771798 ⟨3,4,false,p4638,b4638⟩ .empty .empty)) (.node 34549722 ⟨3,3,false,p4785,b4785⟩ (.node 34355241 ⟨3,3,false,p4784,b4784⟩ .empty .empty) (.node 34744203 ⟨3,4,false,p4786,b4786⟩ .empty .empty))) (.node 36105570 ⟨3,3,false,p5031,b5031⟩ (.node 35522127 ⟨3,3,false,p4949,b4949⟩ (.node 35327646 ⟨3,3,false,p4948,b4948⟩ .empty .empty) (.node 35716608 ⟨3,4,false,p4950,b4950⟩ .empty .empty)) (.node 36494532 ⟨3,3,false,p5113,b5113⟩ (.node 36300051 ⟨3,3,false,p5112,b5112⟩ .empty .empty) (.node 36689013 ⟨3,4,false,p5114,b5114⟩ .empty .empty))))
theorem b4634 : SubtreeBound4 4 3 false p4634 :=
  checkPartition4_sound d4634 _ _ _ _ (by decide +kernel)
noncomputable def p5291 : PartialMachine 4 := unpackPartial4 32808654
noncomputable def d5291 : SubtreeDB4 := (.node 35142426 ⟨3,3,false,p5588,b5588⟩ (.node 34170021 ⟨3,3,false,p5376,b5376⟩ (.node 33586578 ⟨3,3,false,p5294,b5294⟩ (.node 33392097 ⟨3,3,false,p5293,b5293⟩ (.node 33197616 ⟨3,3,false,p5292,b5292⟩ .empty .empty) .empty) (.node 33781059 ⟨3,4,false,p5295,b5295⟩ .empty .empty)) (.node 34558983 ⟨3,3,false,p5458,b5458⟩ (.node 34364502 ⟨3,3,false,p5457,b5457⟩ .empty .empty) (.node 34753464 ⟨3,4,false,p5459,b5459⟩ .empty .empty))) (.node 36114831 ⟨3,3,false,p5688,b5688⟩ (.node 35531388 ⟨3,3,false,p5590,b5590⟩ (.node 35336907 ⟨3,3,false,p5589,b5589⟩ .empty .empty) (.node 35725869 ⟨3,4,false,p5591,b5591⟩ .empty .empty)) (.node 36503793 ⟨3,3,false,p5770,b5770⟩ (.node 36309312 ⟨3,3,false,p5769,b5769⟩ .empty .empty) (.node 36698274 ⟨3,4,false,p5771,b5771⟩ .empty .empty))))
theorem b5291 : SubtreeBound4 4 3 false p5291 :=
  checkPartition4_sound d5291 _ _ _ _ (by decide +kernel)
noncomputable def p5916 : PartialMachine 4 := unpackPartial4 32817915
noncomputable def d5916 : SubtreeDB4 := (.node 1062011367 ⟨3,4,false,p6517,b6517⟩ (.node 633180762 ⟨3,4,false,p6129,b6129⟩ (.node 375882399 ⟨3,4,false,p6047,b6047⟩ (.node 290116278 ⟨3,4,false,p5918,b5918⟩ (.node 204350157 ⟨3,4,false,p5917,b5917⟩ .empty .empty) .empty) (.node 461648520 ⟨3,4,false,p6128,b6128⟩ .empty .empty)) (.node 804713004 ⟨3,4,false,p6275,b6275⟩ (.node 718946883 ⟨3,4,false,p6274,b6274⟩ .empty .empty) (.node 890479125 ⟨3,4,false,p6388,b6388⟩ .empty .empty))) (.node 1490841972 ⟨3,4,false,p6889,b6889⟩ (.node 1233543609 ⟨3,4,false,p6775,b6775⟩ (.node 1147777488 ⟨3,4,false,p6662,b6662⟩ .empty .empty) (.node 1319309730 ⟨3,4,false,p6888,b6888⟩ .empty .empty)) (.node 1662374214 ⟨3,4,false,p7163,b7163⟩ (.node 1576608093 ⟨3,4,false,p7018,b7018⟩ .empty .empty) (.node 1748140335 ⟨3,4,false,p7340,b7340⟩ .empty .empty))))
theorem b5916 : SubtreeBound4 4 4 false p5916 :=
  checkPartition4_sound d5916 _ _ _ _ (by decide +kernel)
noncomputable def p7455 : PartialMachine 4 := unpackPartial4 32854959
noncomputable def d7455 : SubtreeDB4 := (.node 35188731 ⟨3,3,false,p7832,b7832⟩ (.node 34216326 ⟨3,3,false,p7732,b7732⟩ (.node 33632883 ⟨3,3,false,p7538,b7538⟩ (.node 33438402 ⟨3,3,false,p7537,b7537⟩ (.node 33243921 ⟨3,3,false,p7456,b7456⟩ .empty .empty) .empty) (.node 33827364 ⟨3,4,false,p7539,b7539⟩ .empty .empty)) (.node 34605288 ⟨3,3,false,p7734,b7734⟩ (.node 34410807 ⟨3,3,false,p7733,b7733⟩ .empty .empty) (.node 34799769 ⟨3,4,false,p7735,b7735⟩ .empty .empty))) (.node 36161136 ⟨3,3,false,p8124,b8124⟩ (.node 35577693 ⟨3,3,false,p7914,b7914⟩ (.node 35383212 ⟨3,3,false,p7913,b7913⟩ .empty .empty) (.node 35772174 ⟨3,4,false,p7915,b7915⟩ .empty .empty)) (.node 36550098 ⟨3,3,false,p8126,b8126⟩ (.node 36355617 ⟨3,3,false,p8125,b8125⟩ .empty .empty) (.node 36744579 ⟨3,4,false,p8127,b8127⟩ .empty .empty))))
theorem b7455 : SubtreeBound4 4 3 false p7455 :=
  checkPartition4_sound d7455 _ _ _ _ (by decide +kernel)
noncomputable def p8256 : PartialMachine 4 := unpackPartial4 32864220
noncomputable def d8256 : SubtreeDB4 := (.node 1062057672 ⟨3,4,false,p8905,b8905⟩ (.node 633227067 ⟨3,4,false,p8677,b8677⟩ (.node 375928704 ⟨3,4,false,p8419,b8419⟩ (.node 290162583 ⟨3,4,false,p8418,b8418⟩ (.node 204396462 ⟨3,4,false,p8257,b8257⟩ .empty .empty) .empty) (.node 461694825 ⟨3,4,false,p8532,b8532⟩ .empty .empty)) (.node 804759309 ⟨3,4,false,p8855,b8855⟩ (.node 718993188 ⟨3,4,false,p8678,b8678⟩ .empty .empty) (.node 890525430 ⟨3,4,false,p8904,b8904⟩ .empty .empty))) (.node 1490888277 ⟨3,4,false,p9437,b9437⟩ (.node 1233589914 ⟨3,4,false,p9259,b9259⟩ (.node 1147823793 ⟨3,4,false,p9114,b9114⟩ .empty .empty) (.node 1319356035 ⟨3,4,false,p9260,b9260⟩ .empty .empty)) (.node 1662420519 ⟨3,4,false,p9439,b9439⟩ (.node 1576654398 ⟨3,4,false,p9438,b9438⟩ .empty .empty) (.node 1748186640 ⟨3,4,false,p9536,b9536⟩ .empty .empty))))
theorem b8256 : SubtreeBound4 4 4 false p8256 :=
  checkPartition4_sound d8256 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part172
