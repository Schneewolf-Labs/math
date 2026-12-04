import SchneewolfMath.BusyBeaver.BB4.Part149Join000
import SchneewolfMath.BusyBeaver.BB4.Part149Join001
import SchneewolfMath.BusyBeaver.BB4.Part149Tree000
import SchneewolfMath.BusyBeaver.BB4.Part149Tree001
import SchneewolfMath.BusyBeaver.BB4.Part149Tree002
import SchneewolfMath.BusyBeaver.BB4.Part149Tree003
import SchneewolfMath.BusyBeaver.BB4.Part149Tree004
import SchneewolfMath.BusyBeaver.BB4.Part149Tree006
import SchneewolfMath.BusyBeaver.BB4.Part149Tree007
import SchneewolfMath.BusyBeaver.BB4.Part149Tree008
import SchneewolfMath.BusyBeaver.BB4.Part149Tree009
import SchneewolfMath.BusyBeaver.BB4.Part149Tree010
import SchneewolfMath.BusyBeaver.BB4.Part149Tree011
import SchneewolfMath.BusyBeaver.BB4.Part149Tree012
import SchneewolfMath.BusyBeaver.BB4.Part149Tree013
import SchneewolfMath.BusyBeaver.BB4.Part149Tree015
import SchneewolfMath.BusyBeaver.BB4.Part149Tree016
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part149
noncomputable def p3 : PartialMachine 4 := unpackPartial4 42606
noncomputable def d3 : SubtreeDB4 := (.node 49051818 ⟨3,3,false,p412,b412⟩ (.node 28631313 ⟨3,3,false,p200,b200⟩ (.node 16379010 ⟨3,3,false,p6,b6⟩ (.node 12294909 ⟨3,3,false,p5,b5⟩ (.node 8210808 ⟨3,3,false,p4,b4⟩ .empty .empty) .empty) (.node 20463111 ⟨3,4,false,p87,b87⟩ .empty .empty)) (.node 36799515 ⟨3,3,false,p202,b202⟩ (.node 32715414 ⟨3,3,false,p201,b201⟩ .empty .empty) (.node 40883616 ⟨3,4,false,p283,b283⟩ .empty .empty))) (.node 69472323 ⟨3,3,false,p608,b608⟩ (.node 57220020 ⟨3,3,false,p414,b414⟩ (.node 53135919 ⟨3,3,false,p413,b413⟩ .empty .empty) (.node 61304121 ⟨3,4,false,p495,b495⟩ .empty .empty)) (.node 77640525 ⟨3,3,false,p610,b610⟩ (.node 73556424 ⟨3,3,false,p609,b609⟩ .empty .empty) (.node 81724626 ⟨3,4,false,p691,b691⟩ .empty .empty))))
theorem b3 : SubtreeBound4 4 3 false p3 :=
  checkPartition4_sound d3 _ _ _ _ (by decide +kernel)
noncomputable def p870 : PartialMachine 4 := unpackPartial4 88911
noncomputable def d870 : SubtreeDB4 := (.node 49098123 ⟨3,3,false,p1455,b1455⟩ (.node 28677618 ⟨3,3,false,p1115,b1115⟩ (.node 16425315 ⟨3,3,false,p873,b873⟩ (.node 12341214 ⟨3,3,false,p872,b872⟩ (.node 8257113 ⟨3,3,false,p871,b871⟩ .empty .empty) .empty) (.node 20509416 ⟨3,4,false,p954,b954⟩ .empty .empty)) (.node 36845820 ⟨3,3,false,p1197,b1197⟩ (.node 32761719 ⟨3,3,false,p1116,b1116⟩ .empty .empty) (.node 40929921 ⟨3,4,false,p1278,b1278⟩ .empty .empty))) (.node 69518628 ⟨3,3,false,p1827,b1827⟩ (.node 57266325 ⟨3,3,false,p1537,b1537⟩ (.node 53182224 ⟨3,3,false,p1536,b1536⟩ .empty .empty) (.node 61350426 ⟨3,4,false,p1618,b1618⟩ .empty .empty)) (.node 77686830 ⟨3,3,false,p1829,b1829⟩ (.node 73602729 ⟨3,3,false,p1828,b1828⟩ .empty .empty) (.node 81770931 ⟨3,4,false,p1910,b1910⟩ .empty .empty))))
theorem b870 : SubtreeBound4 4 3 false p870 :=
  checkPartition4_sound d870 _ _ _ _ (by decide +kernel)
noncomputable def p2089 : PartialMachine 4 := unpackPartial4 135216
noncomputable def d2089 : SubtreeDB4 := (.node 49144428 ⟨3,3,false,p2626,b2626⟩ (.node 28723923 ⟨3,3,false,p2302,b2302⟩ (.node 16471620 ⟨3,3,false,p2092,b2092⟩ (.node 12387519 ⟨3,3,false,p2091,b2091⟩ (.node 8303418 ⟨3,3,false,p2090,b2090⟩ .empty .empty) .empty) (.node 20555721 ⟨3,4,false,p2173,b2173⟩ .empty .empty)) (.node 36892125 ⟨3,3,false,p2384,b2384⟩ (.node 32808024 ⟨3,3,false,p2303,b2303⟩ .empty .empty) (.node 40976226 ⟨3,4,false,p2465,b2465⟩ .empty .empty))) (.node 69564933 ⟨3,3,false,p2822,b2822⟩ (.node 57312630 ⟨3,3,false,p2628,b2628⟩ (.node 53228529 ⟨3,3,false,p2627,b2627⟩ .empty .empty) (.node 61396731 ⟨3,4,false,p2709,b2709⟩ .empty .empty)) (.node 77733135 ⟨3,3,false,p2824,b2824⟩ (.node 73649034 ⟨3,3,false,p2823,b2823⟩ .empty .empty) (.node 81817236 ⟨3,4,false,p2905,b2905⟩ .empty .empty))))
theorem b2089 : SubtreeBound4 4 3 false p2089 :=
  checkPartition4_sound d2089 _ _ _ _ (by decide +kernel)
noncomputable def p3084 : PartialMachine 4 := unpackPartial4 181521
noncomputable def d3084 : SubtreeDB4 := (.node 49190733 ⟨3,3,false,p3813,b3813⟩ (.node 28770228 ⟨3,3,false,p3441,b3441⟩ (.node 16517925 ⟨3,3,false,p3167,b3167⟩ (.node 12433824 ⟨3,3,false,p3086,b3086⟩ (.node 8349723 ⟨3,3,false,p3085,b3085⟩ .empty .empty) .empty) (.node 20602026 ⟨3,4,false,p3248,b3248⟩ .empty .empty)) (.node 36938430 ⟨3,3,false,p3523,b3523⟩ (.node 32854329 ⟨3,3,false,p3442,b3442⟩ .empty .empty) (.node 41022531 ⟨3,4,false,p3604,b3604⟩ .empty .empty))) (.node 69611238 ⟨3,3,false,p4105,b4105⟩ (.node 57358935 ⟨3,3,false,p3815,b3815⟩ (.node 53274834 ⟨3,3,false,p3814,b3814⟩ .empty .empty) (.node 61443036 ⟨3,4,false,p3896,b3896⟩ .empty .empty)) (.node 77779440 ⟨3,3,false,p4107,b4107⟩ (.node 73695339 ⟨3,3,false,p4106,b4106⟩ .empty .empty) (.node 81863541 ⟨3,4,false,p4188,b4188⟩ .empty .empty))))
theorem b3084 : SubtreeBound4 4 3 false p3084 :=
  checkPartition4_sound d3084 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part149
