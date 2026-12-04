import SchneewolfMath.BusyBeaver.BB4.Part057Join000
import SchneewolfMath.BusyBeaver.BB4.Part057Join001
import SchneewolfMath.BusyBeaver.BB4.Part057Join002
import SchneewolfMath.BusyBeaver.BB4.Part057Tree000
import SchneewolfMath.BusyBeaver.BB4.Part057Tree001
import SchneewolfMath.BusyBeaver.BB4.Part057Tree002
import SchneewolfMath.BusyBeaver.BB4.Part057Tree003
import SchneewolfMath.BusyBeaver.BB4.Part057Tree004
import SchneewolfMath.BusyBeaver.BB4.Part057Tree006
import SchneewolfMath.BusyBeaver.BB4.Part057Tree007
import SchneewolfMath.BusyBeaver.BB4.Part057Tree008
import SchneewolfMath.BusyBeaver.BB4.Part057Tree009
import SchneewolfMath.BusyBeaver.BB4.Part057Tree011
import SchneewolfMath.BusyBeaver.BB4.Part057Tree015
import SchneewolfMath.BusyBeaver.BB4.Part057Tree016
import SchneewolfMath.BusyBeaver.BB4.Part057Tree017
import SchneewolfMath.BusyBeaver.BB4.Part057Tree018
import SchneewolfMath.BusyBeaver.BB4.Part057Tree020
import SchneewolfMath.BusyBeaver.BB4.Part057Tree021
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part057
noncomputable def p3 : PartialMachine 4 := unpackPartial4 7206305156
noncomputable def d3 : SubtreeDB4 := (.node 8235498608 ⟨3,4,false,p12,b12⟩ (.node 7806668003 ⟨3,4,false,p8,b8⟩ (.node 7549369640 ⟨3,4,false,p6,b6⟩ (.node 7463603519 ⟨3,4,false,p5,b5⟩ (.node 7377837398 ⟨3,4,false,p4,b4⟩ .empty .empty) .empty) (.node 7635135761 ⟨3,4,false,p7,b7⟩ .empty .empty)) (.node 7978200245 ⟨3,4,false,p10,b10⟩ (.node 7892434124 ⟨3,4,false,p9,b9⟩ .empty .empty) (.node 8063966366 ⟨3,4,false,p11,b11⟩ .empty .empty))) (.node 8664329213 ⟨3,4,false,p64,b64⟩ (.node 8407030850 ⟨3,4,false,p62,b62⟩ (.node 8321264729 ⟨3,4,false,p61,b61⟩ .empty .empty) (.node 8492796971 ⟨3,4,false,p63,b63⟩ .empty .empty)) (.node 8835861455 ⟨3,4,false,p242,b242⟩ (.node 8750095334 ⟨3,4,false,p65,b65⟩ .empty .empty) (.node 8921627576 ⟨3,4,false,p243,b243⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 4 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p244 : PartialMachine 4 := unpackPartial4 9007393697
noncomputable def d244 : SubtreeDB4 := (.node 10036587149 ⟨3,4,false,p253,b253⟩ (.node 9607756544 ⟨3,4,false,p249,b249⟩ (.node 9350458181 ⟨3,4,false,p247,b247⟩ (.node 9264692060 ⟨3,4,false,p246,b246⟩ (.node 9178925939 ⟨3,4,false,p245,b245⟩ .empty .empty) .empty) (.node 9436224302 ⟨3,4,false,p248,b248⟩ .empty .empty)) (.node 9779288786 ⟨3,4,false,p251,b251⟩ (.node 9693522665 ⟨3,4,false,p250,b250⟩ .empty .empty) (.node 9865054907 ⟨3,4,false,p252,b252⟩ .empty .empty))) (.node 10465417754 ⟨3,4,false,p321,b321⟩ (.node 10208119391 ⟨3,4,false,p319,b319⟩ (.node 10122353270 ⟨3,4,false,p318,b318⟩ .empty .empty) (.node 10293885512 ⟨3,4,false,p320,b320⟩ .empty .empty)) (.node 10636949996 ⟨3,4,false,p451,b451⟩ (.node 10551183875 ⟨3,4,false,p322,b322⟩ .empty .empty) (.node 10722716117 ⟨3,4,false,p452,b452⟩ .empty .empty))))
theorem b244 : SubtreeBound4 4 4 false p244 :=
  checkPartition4_sound d244 _ _ _ _ (by decide +kernel)
noncomputable def p455 : PartialMachine 4 := unpackPartial4 16211747861
noncomputable def d455 : SubtreeDB4 := (.node 17240941313 ⟨3,4,false,p464,b464⟩ (.node 16812110708 ⟨3,4,false,p460,b460⟩ (.node 16554812345 ⟨3,4,false,p458,b458⟩ (.node 16469046224 ⟨3,4,false,p457,b457⟩ (.node 16383280103 ⟨3,4,false,p456,b456⟩ .empty .empty) .empty) (.node 16640578466 ⟨3,4,false,p459,b459⟩ .empty .empty)) (.node 16983642950 ⟨3,4,false,p462,b462⟩ (.node 16897876829 ⟨3,4,false,p461,b461⟩ .empty .empty) (.node 17069409071 ⟨3,4,false,p463,b463⟩ .empty .empty))) (.node 17669771918 ⟨3,4,false,p596,b596⟩ (.node 17412473555 ⟨3,4,false,p594,b594⟩ (.node 17326707434 ⟨3,4,false,p529,b529⟩ .empty .empty) (.node 17498239676 ⟨3,4,false,p595,b595⟩ .empty .empty)) (.node 17841304160 ⟨3,4,false,p726,b726⟩ (.node 17755538039 ⟨3,4,false,p597,b597⟩ .empty .empty) (.node 17927070281 ⟨3,4,false,p727,b727⟩ .empty .empty))))
theorem b455 : SubtreeBound4 4 4 false p455 :=
  checkPartition4_sound d455 _ _ _ _ (by decide +kernel)
noncomputable def p728 : PartialMachine 4 := unpackPartial4 18012836402
noncomputable def d728 : SubtreeDB4 := (.node 19042029854 ⟨3,4,false,p737,b737⟩ (.node 18613199249 ⟨3,4,false,p733,b733⟩ (.node 18355900886 ⟨3,4,false,p731,b731⟩ (.node 18270134765 ⟨3,4,false,p730,b730⟩ (.node 18184368644 ⟨3,4,false,p729,b729⟩ .empty .empty) .empty) (.node 18441667007 ⟨3,4,false,p732,b732⟩ .empty .empty)) (.node 18784731491 ⟨3,4,false,p735,b735⟩ (.node 18698965370 ⟨3,4,false,p734,b734⟩ .empty .empty) (.node 18870497612 ⟨3,4,false,p736,b736⟩ .empty .empty))) (.node 19470860459 ⟨3,4,false,p789,b789⟩ (.node 19213562096 ⟨3,4,false,p787,b787⟩ (.node 19127795975 ⟨3,4,false,p786,b786⟩ .empty .empty) (.node 19299328217 ⟨3,4,false,p788,b788⟩ .empty .empty)) (.node 19642392701 ⟨3,4,false,p935,b935⟩ (.node 19556626580 ⟨3,4,false,p790,b790⟩ .empty .empty) (.node 19728158822 ⟨3,4,false,p936,b936⟩ .empty .empty))))
theorem b728 : SubtreeBound4 4 4 false p728 :=
  checkPartition4_sound d728 _ _ _ _ (by decide +kernel)
noncomputable def p937 : PartialMachine 4 := unpackPartial4 21615013484
noncomputable def d937 : SubtreeDB4 := (.node 21615124616 ⟨3,4,false,p1090,b1090⟩ (.node 21615078311 ⟨3,4,false,p1006,b1006⟩ (.node 21615050528 ⟨3,4,false,p940,b940⟩ (.node 21615041267 ⟨3,4,false,p939,b939⟩ (.node 21615032006 ⟨3,4,false,p938,b938⟩ .empty .empty) .empty) (.node 21615059789 ⟨3,4,false,p973,b973⟩ .empty .empty)) (.node 21615096833 ⟨3,4,false,p1008,b1008⟩ (.node 21615087572 ⟨3,4,false,p1007,b1007⟩ .empty .empty) (.node 21615106094 ⟨3,4,false,p1057,b1057⟩ .empty .empty))) (.node 21615170921 ⟨3,4,false,p1190,b1190⟩ (.node 21615143138 ⟨3,4,false,p1092,b1092⟩ (.node 21615133877 ⟨3,4,false,p1091,b1091⟩ .empty .empty) (.node 21615152399 ⟨3,4,false,p1093,b1093⟩ .empty .empty)) (.node 21615189443 ⟨3,4,false,p1368,b1368⟩ (.node 21615180182 ⟨3,4,false,p1191,b1191⟩ .empty .empty) (.node 21615198704 ⟨3,4,false,p1449,b1449⟩ .empty .empty))))
theorem b937 : SubtreeBound4 4 4 false p937 :=
  checkPartition4_sound d937 _ _ _ _ (by decide +kernel)
noncomputable def p1580 : PartialMachine 4 := unpackPartial4 27018279107
noncomputable def d1580 : SubtreeDB4 := (.node 28047472559 ⟨3,4,false,p1717,b1717⟩ (.node 27618641954 ⟨3,4,false,p1585,b1585⟩ (.node 27361343591 ⟨3,4,false,p1583,b1583⟩ (.node 27275577470 ⟨3,4,false,p1582,b1582⟩ (.node 27189811349 ⟨3,4,false,p1581,b1581⟩ .empty .empty) .empty) (.node 27447109712 ⟨3,4,false,p1584,b1584⟩ .empty .empty)) (.node 27790174196 ⟨3,4,false,p1667,b1667⟩ (.node 27704408075 ⟨3,4,false,p1634,b1634⟩ .empty .empty) (.node 27875940317 ⟨3,4,false,p1716,b1716⟩ .empty .empty))) (.node 28476303164 ⟨3,4,false,p1817,b1817⟩ (.node 28219004801 ⟨3,4,false,p1815,b1815⟩ (.node 28133238680 ⟨3,4,false,p1814,b1814⟩ .empty .empty) (.node 28304770922 ⟨3,4,false,p1816,b1816⟩ .empty .empty)) (.node 28647835406 ⟨3,4,false,p2091,b2091⟩ (.node 28562069285 ⟨3,4,false,p1930,b1930⟩ .empty .empty) (.node 28733601527 ⟨3,4,false,p2188,b2188⟩ .empty .empty))))
theorem b1580 : SubtreeBound4 4 4 false p1580 :=
  checkPartition4_sound d1580 _ _ _ _ (by decide +kernel)
noncomputable def p2190 : PartialMachine 4 := unpackPartial4 32421544730
noncomputable def d2190 : SubtreeDB4 := (.node 32470553942 ⟨3,4,false,p2919,b2919⟩ (.node 32450133437 ⟨3,4,false,p2579,b2579⟩ (.node 32437881134 ⟨3,4,false,p2321,b2321⟩ (.node 32433797033 ⟨3,4,false,p2320,b2320⟩ (.node 32429712932 ⟨3,4,false,p2191,b2191⟩ .empty .empty) .empty) (.node 32441965235 ⟨3,4,false,p2466,b2466⟩ .empty .empty)) (.node 32458301639 ⟨3,4,false,p2869,b2869⟩ (.node 32454217538 ⟨3,4,false,p2740,b2740⟩ .empty .empty) (.node 32462385740 ⟨3,4,false,p2918,b2918⟩ .empty .empty))) (.node 32490974447 ⟨3,4,false,p3499,b3499⟩ (.node 32478722144 ⟨3,4,false,p3193,b3193⟩ (.node 32474638043 ⟨3,4,false,p3096,b3096⟩ .empty .empty) (.node 32482806245 ⟨3,4,false,p3306,b3306⟩ .empty .empty)) (.node 32499142649 ⟨3,4,false,p3757,b3757⟩ (.node 32495058548 ⟨3,4,false,p3644,b3644⟩ .empty .empty) (.node 32503226750 ⟨3,4,false,p3806,b3806⟩ .empty .empty))))
theorem b2190 : SubtreeBound4 4 4 false p2190 :=
  checkPartition4_sound d2190 _ _ _ _ (by decide +kernel)
noncomputable def p3807 : PartialMachine 4 := unpackPartial4 34222633271
noncomputable def d3807 : SubtreeDB4 := (.node 35251826723 ⟨3,4,false,p3944,b3944⟩ (.node 34822996118 ⟨3,4,false,p3940,b3940⟩ (.node 34565697755 ⟨3,4,false,p3938,b3938⟩ (.node 34479931634 ⟨3,4,false,p3809,b3809⟩ (.node 34394165513 ⟨3,4,false,p3808,b3808⟩ .empty .empty) .empty) (.node 34651463876 ⟨3,4,false,p3939,b3939⟩ .empty .empty)) (.node 34994528360 ⟨3,4,false,p3942,b3942⟩ (.node 34908762239 ⟨3,4,false,p3941,b3941⟩ .empty .empty) (.node 35080294481 ⟨3,4,false,p3943,b3943⟩ .empty .empty))) (.node 35680657328 ⟨3,4,false,p4364,b4364⟩ (.node 35423358965 ⟨3,4,false,p4218,b4218⟩ (.node 35337592844 ⟨3,4,false,p4057,b4057⟩ .empty .empty) (.node 35509125086 ⟨3,4,false,p4219,b4219⟩ .empty .empty)) (.node 35852189570 ⟨3,4,false,p4526,b4526⟩ (.node 35766423449 ⟨3,4,false,p4365,b4365⟩ .empty .empty) (.node 35937955691 ⟨3,4,false,p4527,b4527⟩ .empty .empty))))
theorem b3807 : SubtreeBound4 4 4 false p3807 :=
  checkPartition4_sound d3807 _ _ _ _ (by decide +kernel)
noncomputable def p4528 : PartialMachine 4 := unpackPartial4 36023721812
noncomputable def d4528 : SubtreeDB4 := (.node 37052915264 ⟨3,4,false,p4713,b4713⟩ (.node 36624084659 ⟨3,4,false,p4709,b4709⟩ (.node 36366786296 ⟨3,4,false,p4643,b4643⟩ (.node 36281020175 ⟨3,4,false,p4594,b4594⟩ (.node 36195254054 ⟨3,4,false,p4529,b4529⟩ .empty .empty) .empty) (.node 36452552417 ⟨3,4,false,p4708,b4708⟩ .empty .empty)) (.node 36795616901 ⟨3,4,false,p4711,b4711⟩ (.node 36709850780 ⟨3,4,false,p4710,b4710⟩ .empty .empty) (.node 36881383022 ⟨3,4,false,p4712,b4712⟩ .empty .empty))) (.node 37481745869 ⟨3,4,false,p5165,b5165⟩ (.node 37224447506 ⟨3,4,false,p5035,b5035⟩ (.node 37138681385 ⟨3,4,false,p4890,b4890⟩ .empty .empty) (.node 37310213627 ⟨3,4,false,p5164,b5164⟩ .empty .empty)) (.node 37653278111 ⟨3,4,false,p5343,b5343⟩ (.node 37567511990 ⟨3,4,false,p5166,b5166⟩ .empty .empty) (.node 37739044232 ⟨3,4,false,p5344,b5344⟩ .empty .empty))))
theorem b4528 : SubtreeBound4 4 4 false p4528 :=
  checkPartition4_sound d4528 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part057
