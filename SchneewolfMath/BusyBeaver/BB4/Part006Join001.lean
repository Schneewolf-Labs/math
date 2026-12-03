import SchneewolfMath.BusyBeaver.BB4.Part006Join000
import SchneewolfMath.BusyBeaver.BB4.Part006Tree000
import SchneewolfMath.BusyBeaver.BB4.Part006Tree001
import SchneewolfMath.BusyBeaver.BB4.Part006Tree002
import SchneewolfMath.BusyBeaver.BB4.Part006Tree003
import SchneewolfMath.BusyBeaver.BB4.Part006Tree004
import SchneewolfMath.BusyBeaver.BB4.Part006Tree005
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part006
noncomputable def p9 : PartialMachine 4 := unpackPartial4 1030167629
noncomputable def d9 : SubtreeDB4 := (.node 1030278761 ⟨3,4,false,p18,b18⟩ (.node 1030232456 ⟨3,4,false,p14,b14⟩ (.node 1030204673 ⟨3,4,false,p12,b12⟩ (.node 1030195412 ⟨3,4,false,p11,b11⟩ (.node 1030186151 ⟨3,4,false,p10,b10⟩ .empty .empty) .empty) (.node 1030213934 ⟨3,4,false,p13,b13⟩ .empty .empty)) (.node 1030250978 ⟨3,4,false,p16,b16⟩ (.node 1030241717 ⟨3,4,false,p15,b15⟩ .empty .empty) (.node 1030260239 ⟨3,4,false,p17,b17⟩ .empty .empty))) (.node 1030325066 ⟨3,4,false,p22,b22⟩ (.node 1030297283 ⟨3,4,false,p20,b20⟩ (.node 1030288022 ⟨3,4,false,p19,b19⟩ .empty .empty) (.node 1030306544 ⟨3,4,false,p21,b21⟩ .empty .empty)) (.node 1030343588 ⟨3,4,false,p168,b168⟩ (.node 1030334327 ⟨3,4,false,p87,b87⟩ .empty .empty) (.node 1030352849 ⟨3,4,false,p233,b233⟩ .empty .empty))))
theorem b9 : SubtreeBound4 4 4 false p9 :=
  checkPartition4_sound d9 _ _ _ _ (by decide +kernel)
noncomputable def p365 : PartialMachine 4 := unpackPartial4 1458998234
noncomputable def d365 : SubtreeDB4 := (.node 23072060726 ⟨3,4,false,p374,b374⟩ (.node 14066618021 ⟨3,4,false,p370,b370⟩ (.node 8663352398 ⟨3,4,false,p368,b368⟩ (.node 6862263857 ⟨3,4,false,p367,b367⟩ (.node 5061175316 ⟨3,4,false,p366,b366⟩ .empty .empty) .empty) (.node 10464440939 ⟨3,4,false,p369,b369⟩ .empty .empty)) (.node 17668795103 ⟨3,4,false,p372,b372⟩ (.node 15867706562 ⟨3,4,false,p371,b371⟩ .empty .empty) (.node 19469883644 ⟨3,4,false,p373,b373⟩ .empty .empty))) (.node 32077503431 ⟨3,4,false,p714,b714⟩ (.node 26674237808 ⟨3,4,false,p440,b440⟩ (.node 24873149267 ⟨3,4,false,p439,b439⟩ .empty .empty) (.node 28475326349 ⟨3,4,false,p569,b569⟩ .empty .empty)) (.node 35679680513 ⟨3,4,false,p780,b780⟩ (.node 33878591972 ⟨3,4,false,p715,b715⟩ .empty .empty) (.node 37480769054 ⟨3,4,false,p781,b781⟩ .empty .empty))))
theorem b365 : SubtreeBound4 4 4 false p365 :=
  checkPartition4_sound d365 _ _ _ _ (by decide +kernel)
noncomputable def p782 : PartialMachine 4 := unpackPartial4 1544764355
noncomputable def d782 : SubtreeDB4 := (.node 1593773567 ⟨3,4,false,p791,b791⟩ (.node 1573353062 ⟨3,4,false,p787,b787⟩ (.node 1561100759 ⟨3,4,false,p785,b785⟩ (.node 1557016658 ⟨3,4,false,p784,b784⟩ (.node 1552932557 ⟨3,4,false,p783,b783⟩ .empty .empty) .empty) (.node 1565184860 ⟨3,4,false,p786,b786⟩ .empty .empty)) (.node 1581521264 ⟨3,4,false,p789,b789⟩ (.node 1577437163 ⟨3,4,false,p788,b788⟩ .empty .empty) (.node 1585605365 ⟨3,4,false,p790,b790⟩ .empty .empty))) (.node 1614194072 ⟨3,4,false,p1067,b1067⟩ (.node 1601941769 ⟨3,4,false,p873,b873⟩ (.node 1597857668 ⟨3,4,false,p872,b872⟩ .empty .empty) (.node 1606025870 ⟨3,4,false,p874,b874⟩ .empty .empty)) (.node 1622362274 ⟨3,4,false,p1133,b1133⟩ (.node 1618278173 ⟨3,4,false,p1132,b1132⟩ .empty .empty) (.node 1626446375 ⟨3,4,false,p1182,b1182⟩ .empty .empty))))
theorem b782 : SubtreeBound4 4 4 false p782 :=
  checkPartition4_sound d782 _ _ _ _ (by decide +kernel)
noncomputable def p1183 : PartialMachine 4 := unpackPartial4 1630530476
noncomputable def d1183 : SubtreeDB4 := (.node 23243592968 ⟨3,4,false,p1192,b1192⟩ (.node 14238150263 ⟨3,4,false,p1188,b1188⟩ (.node 8834884640 ⟨3,4,false,p1186,b1186⟩ (.node 7033796099 ⟨3,4,false,p1185,b1185⟩ (.node 5232707558 ⟨3,4,false,p1184,b1184⟩ .empty .empty) .empty) (.node 10635973181 ⟨3,4,false,p1187,b1187⟩ .empty .empty)) (.node 17840327345 ⟨3,4,false,p1190,b1190⟩ (.node 16039238804 ⟨3,4,false,p1189,b1189⟩ .empty .empty) (.node 19641415886 ⟨3,4,false,p1191,b1191⟩ .empty .empty))) (.node 32249035673 ⟨3,4,false,p1372,b1372⟩ (.node 26845770050 ⟨3,4,false,p1258,b1258⟩ (.node 25044681509 ⟨3,4,false,p1257,b1257⟩ .empty .empty) (.node 28646858591 ⟨3,4,false,p1259,b1259⟩ .empty .empty)) (.node 35851212755 ⟨3,4,false,p1422,b1422⟩ (.node 34050124214 ⟨3,4,false,p1373,b1373⟩ .empty .empty) (.node 37652301296 ⟨3,4,false,p1423,b1423⟩ .empty .empty))))
theorem b1183 : SubtreeBound4 4 4 false p1183 :=
  checkPartition4_sound d1183 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part006
