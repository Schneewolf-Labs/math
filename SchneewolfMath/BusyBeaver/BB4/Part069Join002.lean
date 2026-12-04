import SchneewolfMath.BusyBeaver.BB4.Part069Join000
import SchneewolfMath.BusyBeaver.BB4.Part069Join001
import SchneewolfMath.BusyBeaver.BB4.Part069Tree000
import SchneewolfMath.BusyBeaver.BB4.Part069Tree001
import SchneewolfMath.BusyBeaver.BB4.Part069Tree002
import SchneewolfMath.BusyBeaver.BB4.Part069Tree003
import SchneewolfMath.BusyBeaver.BB4.Part069Tree004
import SchneewolfMath.BusyBeaver.BB4.Part069Tree005
import SchneewolfMath.BusyBeaver.BB4.Part069Tree008
import SchneewolfMath.BusyBeaver.BB4.Part069Tree010
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part069
noncomputable def p4 : PartialMachine 4 := unpackPartial4 638135
noncomputable def d4 : SubtreeDB4 := (.node 1029831587 ⟨3,4,false,p13,b13⟩ (.node 601000982 ⟨3,4,false,p9,b9⟩ (.node 343702619 ⟨3,4,false,p7,b7⟩ (.node 257936498 ⟨3,4,false,p6,b6⟩ (.node 172170377 ⟨3,4,false,p5,b5⟩ .empty .empty) .empty) (.node 429468740 ⟨3,4,false,p8,b8⟩ .empty .empty)) (.node 772533224 ⟨3,4,false,p11,b11⟩ (.node 686767103 ⟨3,4,false,p10,b10⟩ .empty .empty) (.node 858299345 ⟨3,4,false,p12,b12⟩ .empty .empty))) (.node 1458662192 ⟨3,4,false,p177,b177⟩ (.node 1201363829 ⟨3,4,false,p175,b175⟩ (.node 1115597708 ⟨3,4,false,p14,b14⟩ .empty .empty) (.node 1287129950 ⟨3,4,false,p176,b176⟩ .empty .empty)) (.node 1630194434 ⟨3,4,false,p211,b211⟩ (.node 1544428313 ⟨3,4,false,p178,b178⟩ .empty .empty) (.node 1715960555 ⟨3,4,false,p212,b212⟩ .empty .empty))))
theorem b4 : SubtreeBound4 4 4 false p4 :=
  checkPartition4_sound d4 _ _ _ _ (by decide +kernel)
noncomputable def p216 : PartialMachine 4 := unpackPartial4 684440
noncomputable def d216 : SubtreeDB4 := (.node 1029877892 ⟨3,4,false,p225,b225⟩ (.node 601047287 ⟨3,4,false,p221,b221⟩ (.node 343748924 ⟨3,4,false,p219,b219⟩ (.node 257982803 ⟨3,4,false,p218,b218⟩ (.node 172216682 ⟨3,4,false,p217,b217⟩ .empty .empty) .empty) (.node 429515045 ⟨3,4,false,p220,b220⟩ .empty .empty)) (.node 772579529 ⟨3,4,false,p223,b223⟩ (.node 686813408 ⟨3,4,false,p222,b222⟩ .empty .empty) (.node 858345650 ⟨3,4,false,p224,b224⟩ .empty .empty))) (.node 1458708497 ⟨3,4,false,p341,b341⟩ (.node 1201410134 ⟨3,4,false,p339,b339⟩ (.node 1115644013 ⟨3,4,false,p226,b226⟩ .empty .empty) (.node 1287176255 ⟨3,4,false,p340,b340⟩ .empty .empty)) (.node 1630240739 ⟨3,4,false,p343,b343⟩ (.node 1544474618 ⟨3,4,false,p342,b342⟩ .empty .empty) (.node 1716006860 ⟨3,4,false,p344,b344⟩ .empty .empty))))
theorem b216 : SubtreeBound4 4 4 false p216 :=
  checkPartition4_sound d216 _ _ _ _ (by decide +kernel)
noncomputable def p346 : PartialMachine 4 := unpackPartial4 712223
noncomputable def d346 : SubtreeDB4 := (.node 49721435 ⟨3,3,false,p595,b595⟩ (.node 29300930 ⟨3,3,false,p511,b511⟩ (.node 17048627 ⟨3,3,false,p429,b429⟩ (.node 12964526 ⟨3,3,false,p428,b428⟩ (.node 8880425 ⟨3,3,false,p347,b347⟩ .empty .empty) .empty) (.node 21132728 ⟨3,4,false,p430,b430⟩ .empty .empty)) (.node 37469132 ⟨3,3,false,p513,b513⟩ (.node 33385031 ⟨3,3,false,p512,b512⟩ .empty .empty) (.node 41553233 ⟨3,4,false,p514,b514⟩ .empty .empty))) (.node 70141940 ⟨3,3,false,p807,b807⟩ (.node 57889637 ⟨3,3,false,p677,b677⟩ (.node 53805536 ⟨3,3,false,p676,b676⟩ .empty .empty) (.node 61973738 ⟨3,4,false,p678,b678⟩ .empty .empty)) (.node 78310142 ⟨3,3,false,p809,b809⟩ (.node 74226041 ⟨3,3,false,p808,b808⟩ .empty .empty) (.node 82394243 ⟨3,4,false,p810,b810⟩ .empty .empty))))
theorem b346 : SubtreeBound4 4 3 false p346 :=
  checkPartition4_sound d346 _ _ _ _ (by decide +kernel)
noncomputable def p988 : PartialMachine 4 := unpackPartial4 730745
noncomputable def d988 : SubtreeDB4 := (.node 1029924197 ⟨3,4,false,p1317,b1317⟩ (.node 601093592 ⟨3,4,false,p1185,b1185⟩ (.node 343795229 ⟨3,4,false,p1183,b1183⟩ (.node 258029108 ⟨3,4,false,p1182,b1182⟩ (.node 172262987 ⟨3,4,false,p989,b989⟩ .empty .empty) .empty) (.node 429561350 ⟨3,4,false,p1184,b1184⟩ .empty .empty)) (.node 772625834 ⟨3,4,false,p1235,b1235⟩ (.node 686859713 ⟨3,4,false,p1234,b1234⟩ .empty .empty) (.node 858391955 ⟨3,4,false,p1284,b1284⟩ .empty .empty))) (.node 1458754802 ⟨3,4,false,p1497,b1497⟩ (.node 1201456439 ⟨3,4,false,p1495,b1495⟩ (.node 1115690318 ⟨3,4,false,p1318,b1318⟩ .empty .empty) (.node 1287222560 ⟨3,4,false,p1496,b1496⟩ .empty .empty)) (.node 1630287044 ⟨3,4,false,p1755,b1755⟩ (.node 1544520923 ⟨3,4,false,p1626,b1626⟩ .empty .empty) (.node 1716053165 ⟨3,4,false,p1900,b1900⟩ .empty .empty))))
theorem b988 : SubtreeBound4 4 4 false p988 :=
  checkPartition4_sound d988 _ _ _ _ (by decide +kernel)
noncomputable def p2016 : PartialMachine 4 := unpackPartial4 777050
noncomputable def d2016 : SubtreeDB4 := (.node 1029970502 ⟨3,4,false,p2137,b2137⟩ (.node 601139897 ⟨3,4,false,p2133,b2133⟩ (.node 343841534 ⟨3,4,false,p2067,b2067⟩ (.node 258075413 ⟨3,4,false,p2066,b2066⟩ (.node 172309292 ⟨3,4,false,p2017,b2017⟩ .empty .empty) .empty) (.node 429607655 ⟨3,4,false,p2100,b2100⟩ .empty .empty)) (.node 772672139 ⟨3,4,false,p2135,b2135⟩ (.node 686906018 ⟨3,4,false,p2134,b2134⟩ .empty .empty) (.node 858438260 ⟨3,4,false,p2136,b2136⟩ .empty .empty))) (.node 1458801107 ⟨3,4,false,p2669,b2669⟩ (.node 1201502744 ⟨3,4,false,p2411,b2411⟩ (.node 1115736623 ⟨3,4,false,p2282,b2282⟩ .empty .empty) (.node 1287268865 ⟨3,4,false,p2540,b2540⟩ .empty .empty)) (.node 1630333349 ⟨3,4,false,p2671,b2671⟩ (.node 1544567228 ⟨3,4,false,p2670,b2670⟩ .empty .empty) (.node 1716099470 ⟨3,4,false,p2672,b2672⟩ .empty .empty))))
theorem b2016 : SubtreeBound4 4 4 false p2016 :=
  checkPartition4_sound d2016 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part069
