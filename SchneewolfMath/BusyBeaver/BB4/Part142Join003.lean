import SchneewolfMath.BusyBeaver.BB4.Part142Join000
import SchneewolfMath.BusyBeaver.BB4.Part142Join001
import SchneewolfMath.BusyBeaver.BB4.Part142Join002
import SchneewolfMath.BusyBeaver.BB4.Part142Tree000
import SchneewolfMath.BusyBeaver.BB4.Part142Tree002
import SchneewolfMath.BusyBeaver.BB4.Part142Tree004
import SchneewolfMath.BusyBeaver.BB4.Part142Tree005
import SchneewolfMath.BusyBeaver.BB4.Part142Tree007
import SchneewolfMath.BusyBeaver.BB4.Part142Tree010
import SchneewolfMath.BusyBeaver.BB4.Part142Tree014
import SchneewolfMath.BusyBeaver.BB4.Part142Tree018
import SchneewolfMath.BusyBeaver.BB4.Part142Tree022
import SchneewolfMath.BusyBeaver.BB4.Part142Tree023
import SchneewolfMath.BusyBeaver.BB4.Part142Tree025
import SchneewolfMath.BusyBeaver.BB4.Part142Tree026
import SchneewolfMath.BusyBeaver.BB4.Part142Tree028
import SchneewolfMath.BusyBeaver.BB4.Part142Tree029
import SchneewolfMath.BusyBeaver.BB4.Part142Tree030
import SchneewolfMath.BusyBeaver.BB4.Part142Tree032
import SchneewolfMath.BusyBeaver.BB4.Part142Tree033
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def p1 : PartialMachine 4 := unpackPartial4 175425849
noncomputable def d1 : SubtreeDB4 := (.node 175426101 ⟨3,4,false,p58,b58⟩ (.node 175425996 ⟨3,4,false,p54,b54⟩ (.node 175425933 ⟨3,4,false,p4,b4⟩ (.node 175425912 ⟨3,4,false,p3,b3⟩ (.node 175425891 ⟨3,4,false,p2,b2⟩ .empty .empty) .empty) (.node 175425954 ⟨3,4,false,p53,b53⟩ .empty .empty)) (.node 175426038 ⟨3,4,false,p56,b56⟩ (.node 175426017 ⟨3,4,false,p55,b55⟩ .empty .empty) (.node 175426059 ⟨3,4,false,p57,b57⟩ .empty .empty))) (.node 175426206 ⟨3,4,false,p574,b574⟩ (.node 175426143 ⟨3,4,false,p268,b268⟩ (.node 175426122 ⟨3,4,false,p187,b187⟩ .empty .empty) (.node 175426164 ⟨3,4,false,p429,b429⟩ .empty .empty)) (.node 175426248 ⟨3,4,false,p576,b576⟩ (.node 175426227 ⟨3,4,false,p575,b575⟩ .empty .empty) (.node 175426269 ⟨3,4,false,p577,b577⟩ .empty .empty))))
theorem b1 : SubtreeBound4 4 4 false p1 :=
  checkPartition4_sound d1 _ _ _ _ (by decide +kernel)
noncomputable def p578 : PartialMachine 4 := unpackPartial4 261191970
noncomputable def d578 : SubtreeDB4 := (.node 261303102 ⟨3,4,false,p635,b635⟩ (.node 261256797 ⟨3,4,false,p631,b631⟩ (.node 261229014 ⟨3,4,false,p581,b581⟩ (.node 261219753 ⟨3,4,false,p580,b580⟩ (.node 261210492 ⟨3,4,false,p579,b579⟩ .empty .empty) .empty) (.node 261238275 ⟨3,4,false,p630,b630⟩ .empty .empty)) (.node 261275319 ⟨3,4,false,p633,b633⟩ (.node 261266058 ⟨3,4,false,p632,b632⟩ .empty .empty) (.node 261284580 ⟨3,4,false,p634,b634⟩ .empty .empty))) (.node 261349407 ⟨3,4,false,p1183,b1183⟩ (.node 261321624 ⟨3,4,false,p877,b877⟩ (.node 261312363 ⟨3,4,false,p828,b828⟩ .empty .empty) (.node 261330885 ⟨3,4,false,p1022,b1022⟩ .empty .empty)) (.node 261367929 ⟨3,4,false,p1185,b1185⟩ (.node 261358668 ⟨3,4,false,p1184,b1184⟩ .empty .empty) (.node 261377190 ⟨3,4,false,p1186,b1186⟩ .empty .empty))))
theorem b578 : SubtreeBound4 4 4 false p578 :=
  checkPartition4_sound d578 _ _ _ _ (by decide +kernel)
noncomputable def p1187 : PartialMachine 4 := unpackPartial4 346958091
noncomputable def d1187 : SubtreeDB4 := (.node 395967303 ⟨3,4,false,p1196,b1196⟩ (.node 375546798 ⟨3,4,false,p1192,b1192⟩ (.node 363294495 ⟨3,4,false,p1190,b1190⟩ (.node 359210394 ⟨3,4,false,p1189,b1189⟩ (.node 355126293 ⟨3,4,false,p1188,b1188⟩ .empty .empty) .empty) (.node 367378596 ⟨3,4,false,p1191,b1191⟩ .empty .empty)) (.node 383715000 ⟨3,4,false,p1194,b1194⟩ (.node 379630899 ⟨3,4,false,p1193,b1193⟩ .empty .empty) (.node 387799101 ⟨3,4,false,p1195,b1195⟩ .empty .empty))) (.node 416387808 ⟨3,4,false,p1440,b1440⟩ (.node 404135505 ⟨3,4,false,p1358,b1358⟩ (.node 400051404 ⟨3,4,false,p1357,b1357⟩ .empty .empty) (.node 408219606 ⟨3,4,false,p1439,b1439⟩ .empty .empty)) (.node 424556010 ⟨3,4,false,p1442,b1442⟩ (.node 420471909 ⟨3,4,false,p1441,b1441⟩ .empty .empty) (.node 428640111 ⟨3,4,false,p1443,b1443⟩ .empty .empty))))
theorem b1187 : SubtreeBound4 4 4 false p1187 :=
  checkPartition4_sound d1187 _ _ _ _ (by decide +kernel)
noncomputable def p1444 : PartialMachine 4 := unpackPartial4 432724212
noncomputable def d1444 : SubtreeDB4 := (.node 22045786704 ⟨3,4,false,p1485,b1485⟩ (.node 13040343999 ⟨3,4,false,p1481,b1481⟩ (.node 7637078376 ⟨3,4,false,p1447,b1447⟩ (.node 5835989835 ⟨3,4,false,p1446,b1446⟩ (.node 4034901294 ⟨3,4,false,p1445,b1445⟩ .empty .empty) .empty) (.node 9438166917 ⟨3,4,false,p1480,b1480⟩ .empty .empty)) (.node 16642521081 ⟨3,4,false,p1483,b1483⟩ (.node 14841432540 ⟨3,4,false,p1482,b1482⟩ .empty .empty) (.node 18443609622 ⟨3,4,false,p1484,b1484⟩ .empty .empty))) (.node 31051229409 ⟨3,4,false,p1889,b1889⟩ (.node 25647963786 ⟨3,4,false,p1743,b1743⟩ (.node 23846875245 ⟨3,4,false,p1662,b1662⟩ .empty .empty) (.node 27449052327 ⟨3,4,false,p1888,b1888⟩ .empty .empty)) (.node 34653406491 ⟨3,4,false,p1891,b1891⟩ (.node 32852317950 ⟨3,4,false,p1890,b1890⟩ .empty .empty) (.node 36454495032 ⟨3,4,false,p1892,b1892⟩ .empty .empty))))
theorem b1444 : SubtreeBound4 4 4 false p1444 :=
  checkPartition4_sound d1444 _ _ _ _ (by decide +kernel)
noncomputable def p1897 : PartialMachine 4 := unpackPartial4 1033087059
noncomputable def d1897 : SubtreeDB4 := (.node 1033087311 ⟨3,4,false,p2882,b2882⟩ (.node 1033087206 ⟨3,4,false,p2590,b2590⟩ (.node 1033087143 ⟨3,4,false,p2172,b2172⟩ (.node 1033087122 ⟨3,4,false,p2011,b2011⟩ (.node 1033087101 ⟨3,4,false,p1898,b1898⟩ .empty .empty) .empty) (.node 1033087164 ⟨3,4,false,p2381,b2381⟩ .empty .empty)) (.node 1033087248 ⟨3,4,false,p2672,b2672⟩ (.node 1033087227 ⟨3,4,false,p2591,b2591⟩ .empty .empty) (.node 1033087269 ⟨3,4,false,p2769,b2769⟩ .empty .empty))) (.node 1033087416 ⟨3,4,false,p3702,b3702⟩ (.node 1033087353 ⟨3,4,false,p3252,b3252⟩ (.node 1033087332 ⟨3,4,false,p3043,b3043⟩ .empty .empty) (.node 1033087374 ⟨3,4,false,p3509,b3509⟩ .empty .empty)) (.node 1033087458 ⟨3,4,false,p3800,b3800⟩ (.node 1033087437 ⟨3,4,false,p3703,b3703⟩ .empty .empty) (.node 1033087479 ⟨3,4,false,p3913,b3913⟩ .empty .empty))))
theorem b1897 : SubtreeBound4 4 4 false p1897 :=
  checkPartition4_sound d1897 _ _ _ _ (by decide +kernel)
noncomputable def p4042 : PartialMachine 4 := unpackPartial4 1118853180
noncomputable def d4042 : SubtreeDB4 := (.node 1118964312 ⟨3,4,false,p4771,b4771⟩ (.node 1118918007 ⟨3,4,false,p4527,b4527⟩ (.node 1118890224 ⟨3,4,false,p4285,b4285⟩ (.node 1118880963 ⟨3,4,false,p4156,b4156⟩ (.node 1118871702 ⟨3,4,false,p4043,b4043⟩ .empty .empty) .empty) (.node 1118899485 ⟨3,4,false,p4382,b4382⟩ .empty .empty)) (.node 1118936529 ⟨3,4,false,p4625,b4625⟩ (.node 1118927268 ⟨3,4,false,p4624,b4624⟩ .empty .empty) (.node 1118945790 ⟨3,4,false,p4658,b4658⟩ .empty .empty))) (.node 1119010617 ⟨3,4,false,p5511,b5511⟩ (.node 1118982834 ⟨3,4,false,p5077,b5077⟩ (.node 1118973573 ⟨3,4,false,p4964,b4964⟩ .empty .empty) (.node 1118992095 ⟨3,4,false,p5334,b5334⟩ .empty .empty)) (.node 1119029139 ⟨3,4,false,p5609,b5609⟩ (.node 1119019878 ⟨3,4,false,p5608,b5608⟩ .empty .empty) (.node 1119038400 ⟨3,4,false,p5706,b5706⟩ .empty .empty))))
theorem b4042 : SubtreeBound4 4 4 false p4042 :=
  checkPartition4_sound d4042 _ _ _ _ (by decide +kernel)
noncomputable def p5835 : PartialMachine 4 := unpackPartial4 1204619301
noncomputable def d5835 : SubtreeDB4 := (.node 1253628513 ⟨3,4,false,p6308,b6308⟩ (.node 1233208008 ⟨3,4,false,p6064,b6064⟩ (.node 1220955705 ⟨3,4,false,p5950,b5950⟩ (.node 1216871604 ⟨3,4,false,p5837,b5837⟩ (.node 1212787503 ⟨3,4,false,p5836,b5836⟩ .empty .empty) .empty) (.node 1225039806 ⟨3,4,false,p5951,b5951⟩ .empty .empty)) (.node 1241376210 ⟨3,4,false,p6258,b6258⟩ (.node 1237292109 ⟨3,4,false,p6161,b6161⟩ .empty .empty) (.node 1245460311 ⟨3,4,false,p6259,b6259⟩ .empty .empty))) (.node 1274049018 ⟨3,4,false,p6792,b6792⟩ (.node 1261796715 ⟨3,4,false,p6502,b6502⟩ (.node 1257712614 ⟨3,4,false,p6501,b6501⟩ .empty .empty) (.node 1265880816 ⟨3,4,false,p6647,b6647⟩ .empty .empty)) (.node 1282217220 ⟨3,4,false,p7002,b7002⟩ (.node 1278133119 ⟨3,4,false,p6905,b6905⟩ .empty .empty) (.node 1286301321 ⟨3,4,false,p7003,b7003⟩ .empty .empty))))
theorem b5835 : SubtreeBound4 4 4 false p5835 :=
  checkPartition4_sound d5835 _ _ _ _ (by decide +kernel)
noncomputable def p7084 : PartialMachine 4 := unpackPartial4 1290385422
noncomputable def d7084 : SubtreeDB4 := (.node 22903447914 ⟨3,4,false,p7525,b7525⟩ (.node 13898005209 ⟨3,4,false,p7393,b7393⟩ (.node 8494739586 ⟨3,4,false,p7279,b7279⟩ (.node 6693651045 ⟨3,4,false,p7214,b7214⟩ (.node 4892562504 ⟨3,4,false,p7085,b7085⟩ .empty .empty) .empty) (.node 10295828127 ⟨3,4,false,p7392,b7392⟩ .empty .empty)) (.node 17500182291 ⟨3,4,false,p7491,b7491⟩ (.node 15699093750 ⟨3,4,false,p7442,b7442⟩ .empty .empty) (.node 19301270832 ⟨3,4,false,p7524,b7524⟩ .empty .empty))) (.node 31908890619 ⟨3,4,false,p8073,b8073⟩ (.node 26505624996 ⟨3,4,false,p7927,b7927⟩ (.node 24704536455 ⟨3,4,false,p7750,b7750⟩ .empty .empty) (.node 28306713537 ⟨3,4,false,p8072,b8072⟩ .empty .empty)) (.node 35511067701 ⟨3,4,false,p8267,b8267⟩ (.node 33709979160 ⟨3,4,false,p8170,b8170⟩ .empty .empty) (.node 37312156242 ⟨3,4,false,p8348,b8348⟩ .empty .empty))))
theorem b7084 : SubtreeBound4 4 4 false p7084 :=
  checkPartition4_sound d7084 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part142
