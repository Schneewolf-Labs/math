import SchneewolfMath.BusyBeaver.BB4.Part053Tree024
import SchneewolfMath.BusyBeaver.BB4.Part053Tree025
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part053
noncomputable def p6093 : PartialMachine 4 := unpackPartial4 32334806204
noncomputable def d6093 : SubtreeDB4 := (.node 32334917336 ⟨2,4,false,p6118,b6118⟩ (.node 32334871031 ⟨2,4,false,p6114,b6114⟩ (.node 32334843248 ⟨2,4,false,p6112,b6112⟩ (.node 32334833987 ⟨2,4,false,p6095,b6095⟩ (.node 32334824726 ⟨2,4,false,p6094,b6094⟩ .empty .empty) .empty) (.node 32334852509 ⟨2,4,false,p6113,b6113⟩ .empty .empty)) (.node 32334889553 ⟨2,4,false,p6116,b6116⟩ (.node 32334880292 ⟨2,4,false,p6115,b6115⟩ .empty .empty) (.node 32334898814 ⟨2,4,false,p6117,b6117⟩ .empty .empty))) (.node 32334963641 ⟨2,4,false,p6138,b6138⟩ (.node 32334935858 ⟨2,4,false,p6136,b6136⟩ (.node 32334926597 ⟨2,4,false,p6119,b6119⟩ .empty .empty) (.node 32334945119 ⟨2,4,false,p6137,b6137⟩ .empty .empty)) (.node 32334982163 ⟨2,4,false,p6156,b6156⟩ (.node 32334972902 ⟨2,4,false,p6139,b6139⟩ .empty .empty) (.node 32334991424 ⟨2,4,false,p6157,b6157⟩ .empty .empty))))
theorem b6093 : SubtreeBound4 3 4 false p6093 :=
  checkPartition4_sound d6093 _ _ _ _ (by decide +kernel)
noncomputable def p6158 : PartialMachine 4 := unpackPartial4 34135894745
noncomputable def d6158 : SubtreeDB4 := (.node 34184903957 ⟨2,4,false,p6247,b6247⟩ (.node 34164483452 ⟨2,4,false,p6211,b6211⟩ (.node 34152231149 ⟨2,4,false,p6193,b6193⟩ (.node 34148147048 ⟨2,4,false,p6176,b6176⟩ (.node 34144062947 ⟨2,4,false,p6159,b6159⟩ .empty .empty) .empty) (.node 34156315250 ⟨2,4,false,p6194,b6194⟩ .empty .empty)) (.node 34172651654 ⟨2,4,false,p6245,b6245⟩ (.node 34168567553 ⟨2,4,false,p6228,b6228⟩ .empty .empty) (.node 34176735755 ⟨2,4,false,p6246,b6246⟩ .empty .empty))) (.node 34205324462 ⟨2,4,false,p6315,b6315⟩ (.node 34193072159 ⟨2,4,false,p6281,b6281⟩ (.node 34188988058 ⟨2,4,false,p6264,b6264⟩ .empty .empty) (.node 34197156260 ⟨2,4,false,p6298,b6298⟩ .empty .empty)) (.node 34213492664 ⟨2,4,false,p6349,b6349⟩ (.node 34209408563 ⟨2,4,false,p6332,b6332⟩ .empty .empty) (.node 34217576765 ⟨2,4,false,p6350,b6350⟩ .empty .empty))))
theorem b6158 : SubtreeBound4 3 4 false p6158 :=
  checkPartition4_sound d6158 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part053
