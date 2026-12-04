import SchneewolfMath.BusyBeaver.BB4.Part053Join000
import SchneewolfMath.BusyBeaver.BB4.Part053Join001
import SchneewolfMath.BusyBeaver.BB4.Part053Join002
import SchneewolfMath.BusyBeaver.BB4.Part053Tree000
import SchneewolfMath.BusyBeaver.BB4.Part053Tree001
import SchneewolfMath.BusyBeaver.BB4.Part053Tree002
import SchneewolfMath.BusyBeaver.BB4.Part053Tree003
import SchneewolfMath.BusyBeaver.BB4.Part053Tree006
import SchneewolfMath.BusyBeaver.BB4.Part053Tree008
import SchneewolfMath.BusyBeaver.BB4.Part053Tree012
import SchneewolfMath.BusyBeaver.BB4.Part053Tree013
import SchneewolfMath.BusyBeaver.BB4.Part053Tree014
import SchneewolfMath.BusyBeaver.BB4.Part053Tree017
import SchneewolfMath.BusyBeaver.BB4.Part053Tree018
import SchneewolfMath.BusyBeaver.BB4.Part053Tree020
import SchneewolfMath.BusyBeaver.BB4.Part053Tree021
import SchneewolfMath.BusyBeaver.BB4.Part053Tree022
import SchneewolfMath.BusyBeaver.BB4.Part053Tree024
import SchneewolfMath.BusyBeaver.BB4.Part053Tree025
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def p5 : PartialMachine 4 := unpackPartial4 601341434
noncomputable def d5 : SubtreeDB4 := (.node 601452566 ⟨3,4,false,p14,b14⟩ (.node 601406261 ⟨3,4,false,p10,b10⟩ (.node 601378478 ⟨3,4,false,p8,b8⟩ (.node 601369217 ⟨3,4,false,p7,b7⟩ (.node 601359956 ⟨3,4,false,p6,b6⟩ .empty .empty) .empty) (.node 601387739 ⟨3,4,false,p9,b9⟩ .empty .empty)) (.node 601424783 ⟨3,4,false,p12,b12⟩ (.node 601415522 ⟨3,4,false,p11,b11⟩ .empty .empty) (.node 601434044 ⟨3,4,false,p13,b13⟩ .empty .empty))) (.node 601498871 ⟨3,4,false,p82,b82⟩ (.node 601471088 ⟨3,4,false,p16,b16⟩ (.node 601461827 ⟨3,4,false,p15,b15⟩ .empty .empty) (.node 601480349 ⟨3,4,false,p17,b17⟩ .empty .empty)) (.node 601517393 ⟨3,4,false,p356,b356⟩ (.node 601508132 ⟨3,4,false,p211,b211⟩ .empty .empty) (.node 601526654 ⟨3,4,false,p421,b421⟩ .empty .empty))))
theorem b5 : SubtreeBound4 4 4 false p5 :=
  checkPartition4_sound d5 _ _ _ _ (by decide +kernel)
noncomputable def p424 : PartialMachine 4 := unpackPartial4 858639797
noncomputable def d424 : SubtreeDB4 := (.node 22471702289 ⟨3,4,false,p433,b433⟩ (.node 13466259584 ⟨3,4,false,p429,b429⟩ (.node 8062993961 ⟨3,4,false,p427,b427⟩ (.node 6261905420 ⟨3,4,false,p426,b426⟩ (.node 4460816879 ⟨3,4,false,p425,b425⟩ .empty .empty) .empty) (.node 9864082502 ⟨3,4,false,p428,b428⟩ .empty .empty)) (.node 17068436666 ⟨3,4,false,p431,b431⟩ (.node 15267348125 ⟨3,4,false,p430,b430⟩ .empty .empty) (.node 18869525207 ⟨3,4,false,p432,b432⟩ .empty .empty))) (.node 31477144994 ⟨3,4,false,p469,b469⟩ (.node 26073879371 ⟨3,4,false,p467,b467⟩ (.node 24272790830 ⟨3,4,false,p466,b466⟩ .empty .empty) (.node 27874967912 ⟨3,4,false,p468,b468⟩ .empty .empty)) (.node 35079322076 ⟨3,4,false,p695,b695⟩ (.node 33278233535 ⟨3,4,false,p534,b534⟩ .empty .empty) (.node 36880410617 ⟨3,4,false,p696,b696⟩ .empty .empty))))
theorem b424 : SubtreeBound4 4 4 false p424 :=
  checkPartition4_sound d424 _ _ _ _ (by decide +kernel)
noncomputable def p697 : PartialMachine 4 := unpackPartial4 1030172039
noncomputable def d697 : SubtreeDB4 := (.node 1030283171 ⟨3,4,false,p754,b754⟩ (.node 1030236866 ⟨3,4,false,p702,b702⟩ (.node 1030209083 ⟨3,4,false,p700,b700⟩ (.node 1030199822 ⟨3,4,false,p699,b699⟩ (.node 1030190561 ⟨3,4,false,p698,b698⟩ .empty .empty) .empty) (.node 1030218344 ⟨3,4,false,p701,b701⟩ .empty .empty)) (.node 1030255388 ⟨3,4,false,p704,b704⟩ (.node 1030246127 ⟨3,4,false,p703,b703⟩ .empty .empty) (.node 1030264649 ⟨3,4,false,p705,b705⟩ .empty .empty))) (.node 1030329476 ⟨3,4,false,p758,b758⟩ (.node 1030301693 ⟨3,4,false,p756,b756⟩ (.node 1030292432 ⟨3,4,false,p755,b755⟩ .empty .empty) (.node 1030310954 ⟨3,4,false,p757,b757⟩ .empty .empty)) (.node 1030347998 ⟨3,4,false,p1032,b1032⟩ (.node 1030338737 ⟨3,4,false,p903,b903⟩ .empty .empty) (.node 1030357259 ⟨3,4,false,p1113,b1113⟩ .empty .empty))))
theorem b697 : SubtreeBound4 4 4 false p697 :=
  checkPartition4_sound d697 _ _ _ _ (by decide +kernel)
noncomputable def p1277 : PartialMachine 4 := unpackPartial4 1459002644
noncomputable def d1277 : SubtreeDB4 := (.node 1459113776 ⟨3,4,false,p2006,b2006⟩ (.node 1459067471 ⟨3,4,false,p1730,b1730⟩ (.node 1459039688 ⟨3,4,false,p1504,b1504⟩ (.node 1459030427 ⟨3,4,false,p1359,b1359⟩ (.node 1459021166 ⟨3,4,false,p1278,b1278⟩ .empty .empty) .empty) (.node 1459048949 ⟨3,4,false,p1585,b1585⟩ .empty .empty)) (.node 1459085993 ⟨3,4,false,p1732,b1732⟩ (.node 1459076732 ⟨3,4,false,p1731,b1731⟩ .empty .empty) (.node 1459095254 ⟨3,4,false,p1861,b1861⟩ .empty .empty))) (.node 1459160081 ⟨3,4,false,p2458,b2458⟩ (.node 1459132298 ⟨3,4,false,p2152,b2152⟩ (.node 1459123037 ⟨3,4,false,p2007,b2007⟩ .empty .empty) (.node 1459141559 ⟨3,4,false,p2233,b2233⟩ .empty .empty)) (.node 1459178603 ⟨3,4,false,p2780,b2780⟩ (.node 1459169342 ⟨3,4,false,p2587,b2587⟩ .empty .empty) (.node 1459187864 ⟨3,4,false,p2893,b2893⟩ .empty .empty))))
theorem b1277 : SubtreeBound4 4 4 false p1277 :=
  checkPartition4_sound d1277 _ _ _ _ (by decide +kernel)
noncomputable def p3038 : PartialMachine 4 := unpackPartial4 1544768765
noncomputable def d3038 : SubtreeDB4 := (.node 1593777977 ⟨3,4,false,p3399,b3399⟩ (.node 1573357472 ⟨3,4,false,p3043,b3043⟩ (.node 1561105169 ⟨3,4,false,p3041,b3041⟩ (.node 1557021068 ⟨3,4,false,p3040,b3040⟩ (.node 1552936967 ⟨3,4,false,p3039,b3039⟩ .empty .empty) .empty) (.node 1565189270 ⟨3,4,false,p3042,b3042⟩ .empty .empty)) (.node 1581525674 ⟨3,4,false,p3285,b3285⟩ (.node 1577441573 ⟨3,4,false,p3172,b3172⟩ .empty .empty) (.node 1585609775 ⟨3,4,false,p3286,b3286⟩ .empty .empty))) (.node 1614198482 ⟨3,4,false,p3723,b3723⟩ (.node 1601946179 ⟨3,4,false,p3529,b3529⟩ (.node 1597862078 ⟨3,4,false,p3528,b3528⟩ .empty .empty) (.node 1606030280 ⟨3,4,false,p3530,b3530⟩ .empty .empty)) (.node 1622366684 ⟨3,4,false,p4109,b4109⟩ (.node 1618282583 ⟨3,4,false,p3948,b3948⟩ .empty .empty) (.node 1626450785 ⟨3,4,false,p4222,b4222⟩ .empty .empty))))
theorem b3038 : SubtreeBound4 4 4 false p3038 :=
  checkPartition4_sound d3038 _ _ _ _ (by decide +kernel)
noncomputable def p4399 : PartialMachine 4 := unpackPartial4 1630534886
noncomputable def d4399 : SubtreeDB4 := (.node 23243597378 ⟨3,4,false,p4552,b4552⟩ (.node 14238154673 ⟨3,4,false,p4404,b4404⟩ (.node 8834889050 ⟨3,4,false,p4402,b4402⟩ (.node 7033800509 ⟨3,4,false,p4401,b4401⟩ (.node 5232711968 ⟨3,4,false,p4400,b4400⟩ .empty .empty) .empty) (.node 10635977591 ⟨3,4,false,p4403,b4403⟩ .empty .empty)) (.node 17840331755 ⟨3,4,false,p4454,b4454⟩ (.node 16039243214 ⟨3,4,false,p4453,b4453⟩ .empty .empty) (.node 19641420296 ⟨3,4,false,p4455,b4455⟩ .empty .empty))) (.node 32249040083 ⟨3,4,false,p4764,b4764⟩ (.node 26845774460 ⟨3,4,false,p4634,b4634⟩ (.node 25044685919 ⟨3,4,false,p4633,b4633⟩ .empty .empty) (.node 28646863001 ⟨3,4,false,p4635,b4635⟩ .empty .empty)) (.node 35851217165 ⟨3,4,false,p4990,b4990⟩ (.node 34050128624 ⟨3,4,false,p4845,b4845⟩ .empty .empty) (.node 37652305706 ⟨3,4,false,p4991,b4991⟩ .empty .empty))))
theorem b4399 : SubtreeBound4 4 4 false p4399 :=
  checkPartition4_sound d4399 _ _ _ _ (by decide +kernel)
noncomputable def p5088 : PartialMachine 4 := unpackPartial4 1716301007
noncomputable def d5088 : SubtreeDB4 := (.node 23329363499 ⟨3,4,false,p5545,b5545⟩ (.node 14323920794 ⟨3,4,false,p5413,b5413⟩ (.node 8920655171 ⟨3,4,false,p5299,b5299⟩ (.node 7119566630 ⟨3,4,false,p5202,b5202⟩ (.node 5318478089 ⟨3,4,false,p5089,b5089⟩ .empty .empty) .empty) (.node 10721743712 ⟨3,4,false,p5412,b5412⟩ .empty .empty)) (.node 17926097876 ⟨3,4,false,p5543,b5543⟩ (.node 16125009335 ⟨3,4,false,p5414,b5414⟩ .empty .empty) (.node 19727186417 ⟨3,4,false,p5544,b5544⟩ .empty .empty))) (.node 32334806204 ⟨3,4,false,p6093,b6093⟩ (.node 26931540581 ⟨3,4,false,p5947,b5947⟩ (.node 25130452040 ⟨3,4,false,p5770,b5770⟩ .empty .empty) (.node 28732629122 ⟨3,4,false,p6092,b6092⟩ .empty .empty)) (.node 35936983286 ⟨3,4,false,p6351,b6351⟩ (.node 34135894745 ⟨3,4,false,p6158,b6158⟩ .empty .empty) (.node 37738071827 ⟨3,4,false,p6352,b6352⟩ .empty .empty))))
theorem b5088 : SubtreeBound4 4 4 false p5088 :=
  checkPartition4_sound d5088 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part053
