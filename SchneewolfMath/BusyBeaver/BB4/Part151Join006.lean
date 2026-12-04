import SchneewolfMath.BusyBeaver.BB4.Part151Join005
import SchneewolfMath.BusyBeaver.BB4.Part151Tree000
import SchneewolfMath.BusyBeaver.BB4.Part151Tree004
import SchneewolfMath.BusyBeaver.BB4.Part151Tree010
import SchneewolfMath.BusyBeaver.BB4.Part151Tree037
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part151
noncomputable def p0 : PartialMachine 4 := unpackPartial4 5604
noncomputable def d0 : SubtreeDB4 := (.node 2339376 ⟨4,3,false,p6905,b6905⟩ (.node 1366971 ⟨4,3,false,p2677,b2677⟩ (.node 783528 ⟨4,3,false,p1027,b1027⟩ (.node 589047 ⟨4,3,false,p2,b2⟩ (.node 394566 ⟨4,3,false,p1,b1⟩ .empty .empty) .empty) (.node 978009 ⟨4,4,false,p1028,b1028⟩ .empty .empty)) (.node 1755933 ⟨4,3,false,p3895,b3895⟩ (.node 1561452 ⟨4,3,false,p2678,b2678⟩ .empty .empty) (.node 1950414 ⟨4,4,false,p4936,b4936⟩ .empty .empty))) (.node 3311781 ⟨4,3,false,p10909,b10909⟩ (.node 2728338 ⟨4,3,false,p9259,b9259⟩ (.node 2533857 ⟨4,3,false,p8090,b8090⟩ .empty .empty) (.node 2922819 ⟨4,4,false,p9260,b9260⟩ .empty .empty)) (.node 3700743 ⟨4,3,false,p13295,b13295⟩ (.node 3506262 ⟨4,3,false,p12126,b12126⟩ .empty .empty) (.node 3895224 ⟨4,4,false,p14320,b14320⟩ .empty .empty))))
theorem b0 : SubtreeBound4 5 3 false p0 :=
  checkPartition4_sound d0 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part151
