import SchneewolfMath.BusyBeaver.BB4.Part042Join000
import SchneewolfMath.BusyBeaver.BB4.Part042Join001
import SchneewolfMath.BusyBeaver.BB4.Part042Tree000
import SchneewolfMath.BusyBeaver.BB4.Part042Tree001
import SchneewolfMath.BusyBeaver.BB4.Part042Tree002
import SchneewolfMath.BusyBeaver.BB4.Part042Tree003
import SchneewolfMath.BusyBeaver.BB4.Part042Tree004
import SchneewolfMath.BusyBeaver.BB4.Part042Tree005
import SchneewolfMath.BusyBeaver.BB4.Part042Tree006
import SchneewolfMath.BusyBeaver.BB4.Part042Tree007
import SchneewolfMath.BusyBeaver.BB4.Part042Tree010
import SchneewolfMath.BusyBeaver.BB4.Part042Tree011
import SchneewolfMath.BusyBeaver.BB4.Part042Tree012
import SchneewolfMath.BusyBeaver.BB4.Part042Tree014
import SchneewolfMath.BusyBeaver.BB4.Part042Tree015
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part042
noncomputable def p4 : PartialMachine 4 := unpackPartial4 1061054
noncomputable def d4 : SubtreeDB4 := (.node 1030254506 ⟨3,4,false,p13,b13⟩ (.node 601423901 ⟨3,4,false,p9,b9⟩ (.node 344125538 ⟨3,4,false,p7,b7⟩ (.node 258359417 ⟨3,4,false,p6,b6⟩ (.node 172593296 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 429891659 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 772956143 ⟨3,4,false,p11,b11⟩ (.node 687190022 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 858722264 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1459085111 ⟨3,4,false,p81,b81⟩ (.node 1201786748 ⟨3,4,false,p79,b79⟩ (.node 1116020627 ⟨3,4,false,p14,b14⟩ .empty .empty) (.node 1287552869 ⟨3,4,false,p80,b80⟩ .empty .empty)) (.node 1630617353 ⟨3,4,false,p227,b227⟩ (.node 1544851232 ⟨3,4,false,p82,b82⟩ .empty .empty) (.node 1716383474 ⟨3,4,false,p292,b292⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p296 : PartialMachine 4 := unpackPartial4 2033459
noncomputable def d296 : SubtreeDB4 := (.node 1031226911 ⟨3,4,false,p305,b305⟩ (.node 602396306 ⟨3,4,false,p301,b301⟩ (.node 345097943 ⟨3,4,false,p299,b299⟩ (.node 259331822 ⟨3,4,false,p298,b298⟩ (.node 173565701 ⟨3,4,false,p297,b297⟩ .empty .empty) .empty) (.node 430864064 ⟨3,4,false,p300,b300⟩ .empty .empty)) (.node 773928548 ⟨3,4,false,p303,b303⟩ (.node 688162427 ⟨3,4,false,p302,b302⟩ .empty .empty) (.node 859694669 ⟨3,4,false,p304,b304⟩ .empty .empty))) (.node 1460057516 ⟨3,4,false,p437,b437⟩ (.node 1202759153 ⟨3,4,false,p371,b371⟩ (.node 1116993032 ⟨3,4,false,p306,b306⟩ .empty .empty) (.node 1288525274 ⟨3,4,false,p436,b436⟩ .empty .empty)) (.node 1631589758 ⟨3,4,false,p615,b615⟩ (.node 1545823637 ⟨3,4,false,p438,b438⟩ .empty .empty) (.node 1717355879 ⟨3,4,false,p616,b616⟩ .empty .empty))))
theorem b296 : SubtreeBound4 4 4 false p296 :=
  checkPartition4_sound d296 _ _ _ _ (by decide +kernel)
noncomputable def p618 : PartialMachine 4 := unpackPartial4 2616902
noncomputable def d618 : SubtreeDB4 := (.node 51626114 ⟨3,3,false,p707,b707⟩ (.node 31205609 ⟨3,3,false,p655,b655⟩ (.node 18953306 ⟨3,3,false,p621,b621⟩ (.node 14869205 ⟨3,3,false,p620,b620⟩ (.node 10785104 ⟨3,3,false,p619,b619⟩ .empty .empty) .empty) (.node 23037407 ⟨3,4,false,p622,b622⟩ .empty .empty)) (.node 39373811 ⟨3,3,false,p657,b657⟩ (.node 35289710 ⟨3,3,false,p656,b656⟩ .empty .empty) (.node 43457912 ⟨3,4,false,p658,b658⟩ .empty .empty))) (.node 72046619 ⟨3,3,false,p823,b823⟩ (.node 59794316 ⟨3,3,false,p709,b709⟩ (.node 55710215 ⟨3,3,false,p708,b708⟩ .empty .empty) (.node 63878417 ⟨3,4,false,p710,b710⟩ .empty .empty)) (.node 80214821 ⟨3,3,false,p905,b905⟩ (.node 76130720 ⟨3,3,false,p824,b824⟩ .empty .empty) (.node 84298922 ⟨3,4,false,p906,b906⟩ .empty .empty))))
theorem b618 : SubtreeBound4 4 3 false p618 :=
  checkPartition4_sound d618 _ _ _ _ (by decide +kernel)
noncomputable def p1036 : PartialMachine 4 := unpackPartial4 3005864
noncomputable def d1036 : SubtreeDB4 := (.node 1032199316 ⟨3,4,false,p1269,b1269⟩ (.node 603368711 ⟨3,4,false,p1105,b1105⟩ (.node 346070348 ⟨3,4,false,p1103,b1103⟩ (.node 260304227 ⟨3,4,false,p1102,b1102⟩ (.node 174538106 ⟨3,4,false,p1037,b1037⟩ .empty .empty) .empty) (.node 431836469 ⟨3,4,false,p1104,b1104⟩ .empty .empty)) (.node 774900953 ⟨3,4,false,p1155,b1155⟩ (.node 689134832 ⟨3,4,false,p1154,b1154⟩ .empty .empty) (.node 860667074 ⟨3,4,false,p1204,b1204⟩ .empty .empty))) (.node 1461029921 ⟨3,4,false,p1433,b1433⟩ (.node 1203731558 ⟨3,4,false,p1431,b1431⟩ (.node 1117965437 ⟨3,4,false,p1334,b1334⟩ .empty .empty) (.node 1289497679 ⟨3,4,false,p1432,b1432⟩ .empty .empty)) (.node 1632562163 ⟨3,4,false,p1563,b1563⟩ (.node 1546796042 ⟨3,4,false,p1562,b1562⟩ .empty .empty) (.node 1718328284 ⟨3,4,false,p1708,b1708⟩ .empty .empty))))
theorem b1036 : SubtreeBound4 4 4 false p1036 :=
  checkPartition4_sound d1036 _ _ _ _ (by decide +kernel)
noncomputable def p1838 : PartialMachine 4 := unpackPartial4 3589307
noncomputable def d1838 : SubtreeDB4 := (.node 3589559 ⟨3,3,false,p2199,b2199⟩ (.node 3589454 ⟨3,3,false,p2019,b2019⟩ (.node 3589391 ⟨3,3,false,p1921,b1921⟩ (.node 3589370 ⟨3,3,false,p1920,b1920⟩ (.node 3589349 ⟨3,3,false,p1839,b1839⟩ .empty .empty) .empty) (.node 3589412 ⟨3,4,false,p1922,b1922⟩ .empty .empty)) (.node 3589496 ⟨3,3,false,p2021,b2021⟩ (.node 3589475 ⟨3,3,false,p2020,b2020⟩ .empty .empty) (.node 3589517 ⟨3,4,false,p2102,b2102⟩ .empty .empty))) (.node 3589664 ⟨3,3,false,p2651,b2651⟩ (.node 3589601 ⟨3,3,false,p2361,b2361⟩ (.node 3589580 ⟨3,3,false,p2280,b2280⟩ .empty .empty) (.node 3589622 ⟨3,4,false,p2442,b2442⟩ .empty .empty)) (.node 3589706 ⟨3,3,false,p2653,b2653⟩ (.node 3589685 ⟨3,3,false,p2652,b2652⟩ .empty .empty) (.node 3589727 ⟨3,4,false,p2734,b2734⟩ .empty .empty))))
theorem b1838 : SubtreeBound4 4 3 false p1838 :=
  checkPartition4_sound d1838 _ _ _ _ (by decide +kernel)
noncomputable def p2880 : PartialMachine 4 := unpackPartial4 3978269
noncomputable def d2880 : SubtreeDB4 := (.node 1033171721 ⟨3,4,false,p3065,b3065⟩ (.node 604341116 ⟨3,4,false,p3061,b3061⟩ (.node 347042753 ⟨3,4,false,p2947,b2947⟩ (.node 261276632 ⟨3,4,false,p2946,b2946⟩ (.node 175510511 ⟨3,4,false,p2881,b2881⟩ .empty .empty) .empty) (.node 432808874 ⟨3,4,false,p2996,b2996⟩ .empty .empty)) (.node 775873358 ⟨3,4,false,p3063,b3063⟩ (.node 690107237 ⟨3,4,false,p3062,b3062⟩ .empty .empty) (.node 861639479 ⟨3,4,false,p3064,b3064⟩ .empty .empty))) (.node 1462002326 ⟨3,4,false,p3597,b3597⟩ (.node 1204703963 ⟨3,4,false,p3307,b3307⟩ (.node 1118937842 ⟨3,4,false,p3258,b3258⟩ .empty .empty) (.node 1290470084 ⟨3,4,false,p3452,b3452⟩ .empty .empty)) (.node 1633534568 ⟨3,4,false,p3807,b3807⟩ (.node 1547768447 ⟨3,4,false,p3598,b3598⟩ .empty .empty) (.node 1719300689 ⟨3,4,false,p3808,b3808⟩ .empty .empty))))
theorem b2880 : SubtreeBound4 4 4 false p2880 :=
  checkPartition4_sound d2880 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part042
