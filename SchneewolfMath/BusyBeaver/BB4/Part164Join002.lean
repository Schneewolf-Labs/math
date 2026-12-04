import SchneewolfMath.BusyBeaver.BB4.Part164Join000
import SchneewolfMath.BusyBeaver.BB4.Part164Join001
import SchneewolfMath.BusyBeaver.BB4.Part164Tree000
import SchneewolfMath.BusyBeaver.BB4.Part164Tree001
import SchneewolfMath.BusyBeaver.BB4.Part164Tree002
import SchneewolfMath.BusyBeaver.BB4.Part164Tree003
import SchneewolfMath.BusyBeaver.BB4.Part164Tree004
import SchneewolfMath.BusyBeaver.BB4.Part164Tree006
import SchneewolfMath.BusyBeaver.BB4.Part164Tree008
import SchneewolfMath.BusyBeaver.BB4.Part164Tree009
import SchneewolfMath.BusyBeaver.BB4.Part164Tree010
import SchneewolfMath.BusyBeaver.BB4.Part164Tree011
import SchneewolfMath.BusyBeaver.BB4.Part164Tree012
import SchneewolfMath.BusyBeaver.BB4.Part164Tree013
import SchneewolfMath.BusyBeaver.BB4.Part164Tree014
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part164
noncomputable def p3 : PartialMachine 4 := unpackPartial4 163272
noncomputable def d3 : SubtreeDB4 := (.node 49172484 ⟨3,3,false,p364,b364⟩ (.node 28751979 ⟨3,3,false,p200,b200⟩ (.node 16499676 ⟨3,3,false,p6,b6⟩ (.node 12415575 ⟨3,3,false,p5,b5⟩ (.node 8331474 ⟨3,3,false,p4,b4⟩ .empty .empty) .empty) (.node 20583777 ⟨3,4,false,p87,b87⟩ .empty .empty)) (.node 36920181 ⟨3,3,false,p202,b202⟩ (.node 32836080 ⟨3,3,false,p201,b201⟩ .empty .empty) (.node 41004282 ⟨3,4,false,p283,b283⟩ .empty .empty))) (.node 69592989 ⟨3,3,false,p608,b608⟩ (.node 57340686 ⟨3,3,false,p366,b366⟩ (.node 53256585 ⟨3,3,false,p365,b365⟩ .empty .empty) (.node 61424787 ⟨3,4,false,p447,b447⟩ .empty .empty)) (.node 77761191 ⟨3,3,false,p610,b610⟩ (.node 73677090 ⟨3,3,false,p609,b609⟩ .empty .empty) (.node 81845292 ⟨3,4,false,p691,b691⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 3 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p822 : PartialMachine 4 := unpackPartial4 163377
noncomputable def d822 : SubtreeDB4 := (.node 2497149 ⟨3,3,false,p1231,b1231⟩ (.node 1524744 ⟨3,3,false,p1035,b1035⟩ (.node 941301 ⟨3,3,false,p825,b825⟩ (.node 746820 ⟨3,3,false,p824,b824⟩ (.node 552339 ⟨3,3,false,p823,b823⟩ .empty .empty) .empty) (.node 1135782 ⟨3,4,false,p906,b906⟩ .empty .empty)) (.node 1913706 ⟨3,3,false,p1117,b1117⟩ (.node 1719225 ⟨3,3,false,p1036,b1036⟩ .empty .empty) (.node 2108187 ⟨3,4,false,p1118,b1118⟩ .empty .empty))) (.node 3469554 ⟨3,3,false,p1587,b1587⟩ (.node 2886111 ⟨3,3,false,p1313,b1313⟩ (.node 2691630 ⟨3,3,false,p1232,b1232⟩ .empty .empty) (.node 3080592 ⟨3,4,false,p1394,b1394⟩ .empty .empty)) (.node 3858516 ⟨3,3,false,p1589,b1589⟩ (.node 3664035 ⟨3,3,false,p1588,b1588⟩ .empty .empty) (.node 4052997 ⟨3,4,false,p1590,b1590⟩ .empty .empty))))
theorem b822 : SubtreeBound4 4 3 false p822 :=
  checkPartition4_sound d822 _ _ _ _ (by decide +kernel)
noncomputable def p1705 : PartialMachine 4 := unpackPartial4 163482
noncomputable def d1705 : SubtreeDB4 := (.node 49172694 ⟨3,3,false,p2258,b2258⟩ (.node 28752189 ⟨3,3,false,p1950,b1950⟩ (.node 16499886 ⟨3,3,false,p1708,b1708⟩ (.node 12415785 ⟨3,3,false,p1707,b1707⟩ (.node 8331684 ⟨3,3,false,p1706,b1706⟩ .empty .empty) .empty) (.node 20583987 ⟨3,4,false,p1789,b1789⟩ .empty .empty)) (.node 36920391 ⟨3,3,false,p2032,b2032⟩ (.node 32836290 ⟨3,3,false,p2031,b2031⟩ .empty .empty) (.node 41004492 ⟨3,4,false,p2113,b2113⟩ .empty .empty))) (.node 69593199 ⟨3,3,false,p2566,b2566⟩ (.node 57340896 ⟨3,3,false,p2340,b2340⟩ (.node 53256795 ⟨3,3,false,p2339,b2339⟩ .empty .empty) (.node 61424997 ⟨3,4,false,p2421,b2421⟩ .empty .empty)) (.node 77761401 ⟨3,3,false,p2568,b2568⟩ (.node 73677300 ⟨3,3,false,p2567,b2567⟩ .empty .empty) (.node 81845502 ⟨3,4,false,p2649,b2649⟩ .empty .empty))))
theorem b1705 : SubtreeBound4 4 3 false p1705 :=
  checkPartition4_sound d1705 _ _ _ _ (by decide +kernel)
noncomputable def p2812 : PartialMachine 4 := unpackPartial4 163587
noncomputable def d2812 : SubtreeDB4 := (.node 2497359 ⟨3,3,false,p3237,b3237⟩ (.node 1524954 ⟨3,3,false,p3057,b3057⟩ (.node 941511 ⟨3,3,false,p2815,b2815⟩ (.node 747030 ⟨3,3,false,p2814,b2814⟩ (.node 552549 ⟨3,3,false,p2813,b2813⟩ .empty .empty) .empty) (.node 1135992 ⟨3,4,false,p2896,b2896⟩ .empty .empty)) (.node 1913916 ⟨3,3,false,p3139,b3139⟩ (.node 1719435 ⟨3,3,false,p3058,b3058⟩ .empty .empty) (.node 2108397 ⟨3,4,false,p3140,b3140⟩ .empty .empty))) (.node 3469764 ⟨3,3,false,p3593,b3593⟩ (.node 2886321 ⟨3,3,false,p3319,b3319⟩ (.node 2691840 ⟨3,3,false,p3318,b3318⟩ .empty .empty) (.node 3080802 ⟨3,4,false,p3400,b3400⟩ .empty .empty)) (.node 3858726 ⟨3,3,false,p3595,b3595⟩ (.node 3664245 ⟨3,3,false,p3594,b3594⟩ .empty .empty) (.node 4053207 ⟨3,4,false,p3596,b3596⟩ .empty .empty))))
theorem b2812 : SubtreeBound4 4 3 false p2812 :=
  checkPartition4_sound d2812 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part164
