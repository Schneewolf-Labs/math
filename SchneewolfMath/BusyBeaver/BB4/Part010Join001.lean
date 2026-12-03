import SchneewolfMath.BusyBeaver.BB4.Part010Join000
import SchneewolfMath.BusyBeaver.BB4.Part010Tree000
import SchneewolfMath.BusyBeaver.BB4.Part010Tree001
import SchneewolfMath.BusyBeaver.BB4.Part010Tree002
import SchneewolfMath.BusyBeaver.BB4.Part010Tree003
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part010
noncomputable def p9 : PartialMachine 4 := unpackPartial4 1031140034
noncomputable def d9 : SubtreeDB4 := (.node 1031251166 ⟨3,4,false,p18,b18⟩ (.node 1031204861 ⟨3,4,false,p14,b14⟩ (.node 1031177078 ⟨3,4,false,p12,b12⟩ (.node 1031167817 ⟨3,4,false,p11,b11⟩ (.node 1031158556 ⟨3,4,false,p10,b10⟩ .empty .empty) .empty) (.node 1031186339 ⟨3,4,false,p13,b13⟩ .empty .empty)) (.node 1031223383 ⟨3,4,false,p16,b16⟩ (.node 1031214122 ⟨3,4,false,p15,b15⟩ .empty .empty) (.node 1031232644 ⟨3,4,false,p17,b17⟩ .empty .empty))) (.node 1031297471 ⟨3,4,false,p70,b70⟩ (.node 1031269688 ⟨3,4,false,p20,b20⟩ (.node 1031260427 ⟨3,4,false,p19,b19⟩ .empty .empty) (.node 1031278949 ⟨3,4,false,p69,b69⟩ .empty .empty)) (.node 1031315993 ⟨3,4,false,p136,b136⟩ (.node 1031306732 ⟨3,4,false,p71,b71⟩ .empty .empty) (.node 1031325254 ⟨3,4,false,p137,b137⟩ .empty .empty))))
theorem b9 : SubtreeBound4 4 4 false p9 :=
  checkPartition4_sound d9 _ _ _ _ (by decide +kernel)
noncomputable def p315 : PartialMachine 4 := unpackPartial4 1202672276
noncomputable def d315 : SubtreeDB4 := (.node 22815734768 ⟨3,4,false,p324,b324⟩ (.node 13810292063 ⟨3,4,false,p320,b320⟩ (.node 8407026440 ⟨3,4,false,p318,b318⟩ (.node 6605937899 ⟨3,4,false,p317,b317⟩ (.node 4804849358 ⟨3,4,false,p316,b316⟩ .empty .empty) .empty) (.node 10208114981 ⟨3,4,false,p319,b319⟩ .empty .empty)) (.node 17412469145 ⟨3,4,false,p322,b322⟩ (.node 15611380604 ⟨3,4,false,p321,b321⟩ .empty .empty) (.node 19213557686 ⟨3,4,false,p323,b323⟩ .empty .empty))) (.node 31821177473 ⟨3,4,false,p376,b376⟩ (.node 26417911850 ⟨3,4,false,p374,b374⟩ (.node 24616823309 ⟨3,4,false,p373,b373⟩ .empty .empty) (.node 28219000391 ⟨3,4,false,p375,b375⟩ .empty .empty)) (.node 35423354555 ⟨3,4,false,p442,b442⟩ (.node 33622266014 ⟨3,4,false,p377,b377⟩ .empty .empty) (.node 37224443096 ⟨3,4,false,p443,b443⟩ .empty .empty))))
theorem b315 : SubtreeBound4 4 4 false p315 :=
  checkPartition4_sound d315 _ _ _ _ (by decide +kernel)
noncomputable def p574 : PartialMachine 4 := unpackPartial4 1545736760
noncomputable def d574 : SubtreeDB4 := (.node 1594745972 ⟨3,4,false,p583,b583⟩ (.node 1574325467 ⟨3,4,false,p579,b579⟩ (.node 1562073164 ⟨3,4,false,p577,b577⟩ (.node 1557989063 ⟨3,4,false,p576,b576⟩ (.node 1553904962 ⟨3,4,false,p575,b575⟩ .empty .empty) .empty) (.node 1566157265 ⟨3,4,false,p578,b578⟩ .empty .empty)) (.node 1582493669 ⟨3,4,false,p581,b581⟩ (.node 1578409568 ⟨3,4,false,p580,b580⟩ .empty .empty) (.node 1586577770 ⟨3,4,false,p582,b582⟩ .empty .empty))) (.node 1615166477 ⟨3,4,false,p939,b939⟩ (.node 1602914174 ⟨3,4,false,p761,b761⟩ (.node 1598830073 ⟨3,4,false,p648,b648⟩ .empty .empty) (.node 1606998275 ⟨3,4,false,p826,b826⟩ .empty .empty)) (.node 1623334679 ⟨3,4,false,p941,b941⟩ (.node 1619250578 ⟨3,4,false,p940,b940⟩ .empty .empty) (.node 1627418780 ⟨3,4,false,p942,b942⟩ .empty .empty))))
theorem b574 : SubtreeBound4 4 4 false p574 :=
  checkPartition4_sound d574 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part010
