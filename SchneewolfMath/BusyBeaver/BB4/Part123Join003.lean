import SchneewolfMath.BusyBeaver.BB4.Part123Join000
import SchneewolfMath.BusyBeaver.BB4.Part123Join001
import SchneewolfMath.BusyBeaver.BB4.Part123Join002
import SchneewolfMath.BusyBeaver.BB4.Part123Tree000
import SchneewolfMath.BusyBeaver.BB4.Part123Tree001
import SchneewolfMath.BusyBeaver.BB4.Part123Tree002
import SchneewolfMath.BusyBeaver.BB4.Part123Tree003
import SchneewolfMath.BusyBeaver.BB4.Part123Tree005
import SchneewolfMath.BusyBeaver.BB4.Part123Tree006
import SchneewolfMath.BusyBeaver.BB4.Part123Tree007
import SchneewolfMath.BusyBeaver.BB4.Part123Tree008
import SchneewolfMath.BusyBeaver.BB4.Part123Tree009
import SchneewolfMath.BusyBeaver.BB4.Part123Tree011
import SchneewolfMath.BusyBeaver.BB4.Part123Tree012
import SchneewolfMath.BusyBeaver.BB4.Part123Tree013
import SchneewolfMath.BusyBeaver.BB4.Part123Tree014
import SchneewolfMath.BusyBeaver.BB4.Part123Tree015
import SchneewolfMath.BusyBeaver.BB4.Part123Tree018
import SchneewolfMath.BusyBeaver.BB4.Part123Tree021
import SchneewolfMath.BusyBeaver.BB4.Part123Tree022
import SchneewolfMath.BusyBeaver.BB4.Part123Tree023
import SchneewolfMath.BusyBeaver.BB4.Part123Tree024
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part123
noncomputable def p1 : PartialMachine 4 := unpackPartial4 77988663
noncomputable def d1 : SubtreeDB4 := (.node 77988915 ⟨3,3,false,p90,b90⟩ (.node 77988810 ⟨3,3,false,p54,b54⟩ (.node 77988747 ⟨3,3,false,p4,b4⟩ (.node 77988726 ⟨3,3,false,p3,b3⟩ (.node 77988705 ⟨3,3,false,p2,b2⟩ .empty .empty) .empty) (.node 77988768 ⟨3,4,false,p5,b5⟩ .empty .empty)) (.node 77988852 ⟨3,3,false,p56,b56⟩ (.node 77988831 ⟨3,3,false,p55,b55⟩ .empty .empty) (.node 77988873 ⟨3,4,false,p57,b57⟩ .empty .empty))) (.node 77989020 ⟨3,3,false,p302,b302⟩ (.node 77988957 ⟨3,3,false,p172,b172⟩ (.node 77988936 ⟨3,3,false,p171,b171⟩ .empty .empty) (.node 77988978 ⟨3,4,false,p173,b173⟩ .empty .empty)) (.node 77989062 ⟨3,3,false,p304,b304⟩ (.node 77989041 ⟨3,3,false,p303,b303⟩ .empty .empty) (.node 77989083 ⟨3,4,false,p305,b305⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 3 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p402 : PartialMachine 4 := unpackPartial4 78183144
noncomputable def d402 : SubtreeDB4 := (.node 78294276 ⟨3,3,false,p475,b475⟩ (.node 78247971 ⟨3,3,false,p455,b455⟩ (.node 78220188 ⟨3,3,false,p405,b405⟩ (.node 78210927 ⟨3,3,false,p404,b404⟩ (.node 78201666 ⟨3,3,false,p403,b403⟩ .empty .empty) .empty) (.node 78229449 ⟨3,4,false,p406,b406⟩ .empty .empty)) (.node 78266493 ⟨3,3,false,p457,b457⟩ (.node 78257232 ⟨3,3,false,p456,b456⟩ .empty .empty) (.node 78275754 ⟨3,4,false,p458,b458⟩ .empty .empty))) (.node 78340581 ⟨3,3,false,p687,b687⟩ (.node 78312798 ⟨3,3,false,p557,b557⟩ (.node 78303537 ⟨3,3,false,p556,b556⟩ .empty .empty) (.node 78322059 ⟨3,4,false,p558,b558⟩ .empty .empty)) (.node 78359103 ⟨3,3,false,p689,b689⟩ (.node 78349842 ⟨3,3,false,p688,b688⟩ .empty .empty) (.node 78368364 ⟨3,4,false,p690,b690⟩ .empty .empty))))
theorem b402 : SubtreeBound4 4 3 false p402 :=
  checkPartition4_sound d402 _ _ _ _ (by decide +kernel)
noncomputable def p788 : PartialMachine 4 := unpackPartial4 78572106
noncomputable def d788 : SubtreeDB4 := (.node 21691634598 ⟨3,4,false,p1005,b1005⟩ (.node 12686191893 ⟨3,4,false,p905,b905⟩ (.node 7282926270 ⟨3,4,false,p839,b839⟩ (.node 5481837729 ⟨3,4,false,p790,b790⟩ (.node 3680749188 ⟨3,4,false,p789,b789⟩ .empty .empty) .empty) (.node 9084014811 ⟨3,4,false,p872,b872⟩ .empty .empty)) (.node 16288368975 ⟨3,4,false,p939,b939⟩ (.node 14487280434 ⟨3,4,false,p906,b906⟩ .empty .empty) (.node 18089457516 ⟨3,4,false,p972,b972⟩ .empty .empty))) (.node 30697077303 ⟨3,4,false,p1425,b1425⟩ (.node 25293811680 ⟨3,4,false,p1263,b1263⟩ (.node 23492723139 ⟨3,4,false,p1198,b1198⟩ .empty .empty) (.node 27094900221 ⟨3,4,false,p1328,b1328⟩ .empty .empty)) (.node 34299254385 ⟨3,4,false,p1427,b1427⟩ (.node 32498165844 ⟨3,4,false,p1426,b1426⟩ .empty .empty) (.node 36100342926 ⟨3,4,false,p1428,b1428⟩ .empty .empty))))
theorem b788 : SubtreeBound4 4 4 false p788 :=
  checkPartition4_sound d788 _ _ _ _ (by decide +kernel)
noncomputable def p1512 : PartialMachine 4 := unpackPartial4 79544511
noncomputable def d1512 : SubtreeDB4 := (.node 1108737963 ⟨3,4,false,p1553,b1553⟩ (.node 679907358 ⟨3,4,false,p1549,b1549⟩ (.node 422608995 ⟨3,4,false,p1515,b1515⟩ (.node 336842874 ⟨3,4,false,p1514,b1514⟩ (.node 251076753 ⟨3,4,false,p1513,b1513⟩ .empty .empty) .empty) (.node 508375116 ⟨3,4,false,p1516,b1516⟩ .empty .empty)) (.node 851439600 ⟨3,4,false,p1551,b1551⟩ (.node 765673479 ⟨3,4,false,p1550,b1550⟩ .empty .empty) (.node 937205721 ⟨3,4,false,p1552,b1552⟩ .empty .empty))) (.node 1537568568 ⟨3,4,false,p1893,b1893⟩ (.node 1280270205 ⟨3,4,false,p1747,b1747⟩ (.node 1194504084 ⟨3,4,false,p1650,b1650⟩ .empty .empty) (.node 1366036326 ⟨3,4,false,p1780,b1780⟩ .empty .empty)) (.node 1709100810 ⟨3,4,false,p1895,b1895⟩ (.node 1623334689 ⟨3,4,false,p1894,b1894⟩ .empty .empty) (.node 1794866931 ⟨3,4,false,p1896,b1896⟩ .empty .empty))))
theorem b1512 : SubtreeBound4 4 4 false p1512 :=
  checkPartition4_sound d1512 _ _ _ _ (by decide +kernel)
noncomputable def p1897 : PartialMachine 4 := unpackPartial4 79933473
noncomputable def d1897 : SubtreeDB4 := (.node 79933725 ⟨3,3,false,p2530,b2530⟩ (.node 79933620 ⟨3,3,false,p2254,b2254⟩ (.node 79933557 ⟨3,3,false,p1980,b1980⟩ (.node 79933536 ⟨3,3,false,p1899,b1899⟩ (.node 79933515 ⟨3,3,false,p1898,b1898⟩ .empty .empty) .empty) (.node 79933578 ⟨3,4,false,p2061,b2061⟩ .empty .empty)) (.node 79933662 ⟨3,3,false,p2336,b2336⟩ (.node 79933641 ⟨3,3,false,p2255,b2255⟩ .empty .empty) (.node 79933683 ⟨3,4,false,p2337,b2337⟩ .empty .empty))) (.node 79933830 ⟨3,3,false,p2982,b2982⟩ (.node 79933767 ⟨3,3,false,p2692,b2692⟩ (.node 79933746 ⟨3,3,false,p2611,b2611⟩ .empty .empty) (.node 79933788 ⟨3,4,false,p2773,b2773⟩ .empty .empty)) (.node 79933872 ⟨3,3,false,p3064,b3064⟩ (.node 79933851 ⟨3,3,false,p2983,b2983⟩ .empty .empty) (.node 79933893 ⟨3,4,false,p3065,b3065⟩ .empty .empty))))
theorem b1897 : SubtreeBound4 4 3 false p1897 :=
  checkPartition4_sound d1897 _ _ _ _ (by decide +kernel)
noncomputable def p3210 : PartialMachine 4 := unpackPartial4 80127954
noncomputable def d3210 : SubtreeDB4 := (.node 80239086 ⟨3,3,false,p3491,b3491⟩ (.node 80192781 ⟨3,3,false,p3311,b3311⟩ (.node 80164998 ⟨3,3,false,p3213,b3213⟩ (.node 80155737 ⟨3,3,false,p3212,b3212⟩ (.node 80146476 ⟨3,3,false,p3211,b3211⟩ .empty .empty) .empty) (.node 80174259 ⟨3,4,false,p3214,b3214⟩ .empty .empty)) (.node 80211303 ⟨3,3,false,p3393,b3393⟩ (.node 80202042 ⟨3,3,false,p3392,b3392⟩ .empty .empty) (.node 80220564 ⟨3,4,false,p3394,b3394⟩ .empty .empty))) (.node 80285391 ⟨3,3,false,p3719,b3719⟩ (.node 80257608 ⟨3,3,false,p3573,b3573⟩ (.node 80248347 ⟨3,3,false,p3572,b3572⟩ .empty .empty) (.node 80266869 ⟨3,4,false,p3574,b3574⟩ .empty .empty)) (.node 80303913 ⟨3,3,false,p3801,b3801⟩ (.node 80294652 ⟨3,3,false,p3800,b3800⟩ .empty .empty) (.node 80313174 ⟨3,4,false,p3802,b3802⟩ .empty .empty))))
theorem b3210 : SubtreeBound4 4 3 false p3210 :=
  checkPartition4_sound d3210 _ _ _ _ (by decide +kernel)
noncomputable def p3932 : PartialMachine 4 := unpackPartial4 80516916
noncomputable def d3932 : SubtreeDB4 := (.node 21693579408 ⟨3,4,false,p4677,b4677⟩ (.node 12688136703 ⟨3,4,false,p4241,b4241⟩ (.node 7284871080 ⟨3,4,false,p4063,b4063⟩ (.node 5483782539 ⟨3,4,false,p3934,b3934⟩ (.node 3682693998 ⟨3,4,false,p3933,b3933⟩ .empty .empty) .empty) (.node 9085959621 ⟨3,4,false,p4160,b4160⟩ .empty .empty)) (.node 16290313785 ⟨3,4,false,p4627,b4627⟩ (.node 14489225244 ⟨3,4,false,p4434,b4434⟩ .empty .empty) (.node 18091402326 ⟨3,4,false,p4628,b4628⟩ .empty .empty))) (.node 30699022113 ⟨3,4,false,p5209,b5209⟩ (.node 25295756490 ⟨3,4,false,p5015,b5015⟩ (.node 23494667949 ⟨3,4,false,p4886,b4886⟩ .empty .empty) (.node 27096845031 ⟨3,4,false,p5112,b5112⟩ .empty .empty)) (.node 34301199195 ⟨3,4,false,p5451,b5451⟩ (.node 32500110654 ⟨3,4,false,p5322,b5322⟩ .empty .empty) (.node 36102287736 ⟨3,4,false,p5452,b5452⟩ .empty .empty))))
theorem b3932 : SubtreeBound4 4 4 false p3932 :=
  checkPartition4_sound d3932 _ _ _ _ (by decide +kernel)
noncomputable def p5536 : PartialMachine 4 := unpackPartial4 81489321
noncomputable def d5536 : SubtreeDB4 := (.node 1110682773 ⟨3,4,false,p5801,b5801⟩ (.node 681852168 ⟨3,4,false,p5797,b5797⟩ (.node 424553805 ⟨3,4,false,p5715,b5715⟩ (.node 338787684 ⟨3,4,false,p5634,b5634⟩ (.node 253021563 ⟨3,4,false,p5537,b5537⟩ .empty .empty) .empty) (.node 510319926 ⟨3,4,false,p5716,b5716⟩ .empty .empty)) (.node 853384410 ⟨3,4,false,p5799,b5799⟩ (.node 767618289 ⟨3,4,false,p5798,b5798⟩ .empty .empty) (.node 939150531 ⟨3,4,false,p5800,b5800⟩ .empty .empty))) (.node 1539513378 ⟨3,4,false,p6285,b6285⟩ (.node 1282215015 ⟨3,4,false,p6139,b6139⟩ (.node 1196448894 ⟨3,4,false,p5978,b5978⟩ .empty .empty) (.node 1367981136 ⟨3,4,false,p6140,b6140⟩ .empty .empty)) (.node 1711045620 ⟨3,4,false,p6287,b6287⟩ (.node 1625279499 ⟨3,4,false,p6286,b6286⟩ .empty .empty) (.node 1796811741 ⟨3,4,false,p6288,b6288⟩ .empty .empty))))
theorem b5536 : SubtreeBound4 4 4 false p5536 :=
  checkPartition4_sound d5536 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part123
