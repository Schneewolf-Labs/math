import SchneewolfMath.BusyBeaver.BB4.Part148Tree043
import SchneewolfMath.BusyBeaver.BB4.Part148Tree044
import SchneewolfMath.BusyBeaver.BB4.Part148Tree045
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part148
noncomputable def p11036 : PartialMachine 4 := unpackPartial4 1368179334
noncomputable def d11036 : SubtreeDB4 := (.node 22981241826 ⟨2,4,false,p11125,b11125⟩ (.node 13975799121 ⟨2,4,false,p11089,b11089⟩ (.node 8572533498 ⟨2,4,false,p11071,b11071⟩ (.node 6771444957 ⟨2,4,false,p11054,b11054⟩ (.node 4970356416 ⟨2,4,false,p11037,b11037⟩ .empty .empty) .empty) (.node 10373622039 ⟨2,4,false,p11088,b11088⟩ .empty .empty)) (.node 17577976203 ⟨2,4,false,p11123,b11123⟩ (.node 15776887662 ⟨2,4,false,p11106,b11106⟩ .empty .empty) (.node 19379064744 ⟨2,4,false,p11124,b11124⟩ .empty .empty))) (.node 31986684531 ⟨2,4,false,p11177,b11177⟩ (.node 26583418908 ⟨2,4,false,p11159,b11159⟩ (.node 24782330367 ⟨2,4,false,p11142,b11142⟩ .empty .empty) (.node 28384507449 ⟨2,4,false,p11176,b11176⟩ .empty .empty)) (.node 35588861613 ⟨2,4,false,p11211,b11211⟩ (.node 33787773072 ⟨2,4,false,p11194,b11194⟩ .empty .empty) (.node 37389950154 ⟨2,4,false,p11212,b11212⟩ .empty .empty))))
theorem b11036 : SubtreeBound4 3 4 false p11036 :=
  checkPartition4_sound d11036 _ _ _ _ (by decide +kernel)
noncomputable def p11215 : PartialMachine 4 := unpackPartial4 1711243818
noncomputable def d11215 : SubtreeDB4 := (.node 1713577590 ⟨2,4,false,p11272,b11272⟩ (.node 1712605185 ⟨2,4,false,p11252,b11252⟩ (.node 1712021742 ⟨2,4,false,p11234,b11234⟩ (.node 1711827261 ⟨2,4,false,p11217,b11217⟩ (.node 1711632780 ⟨2,4,false,p11216,b11216⟩ .empty .empty) .empty) (.node 1712216223 ⟨2,4,false,p11235,b11235⟩ .empty .empty)) (.node 1712994147 ⟨2,4,false,p11270,b11270⟩ (.node 1712799666 ⟨2,4,false,p11253,b11253⟩ .empty .empty) (.node 1713188628 ⟨2,4,false,p11271,b11271⟩ .empty .empty))) (.node 1714549995 ⟨2,4,false,p11324,b11324⟩ (.node 1713966552 ⟨2,4,false,p11290,b11290⟩ (.node 1713772071 ⟨2,4,false,p11273,b11273⟩ .empty .empty) (.node 1714161033 ⟨2,4,false,p11307,b11307⟩ .empty .empty)) (.node 1714938957 ⟨2,4,false,p11326,b11326⟩ (.node 1714744476 ⟨2,4,false,p11325,b11325⟩ .empty .empty) (.node 1715133438 ⟨2,4,false,p11327,b11327⟩ .empty .empty))))
theorem b11215 : SubtreeBound4 3 4 false p11215 :=
  checkPartition4_sound d11215 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part148
