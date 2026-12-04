import SchneewolfMath.BusyBeaver.BB4.Part071Tree020
import SchneewolfMath.BusyBeaver.BB4.Part071Tree021
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part071
noncomputable def p5081 : PartialMachine 4 := unpackPartial4 37051945064
noncomputable def d5081 : SubtreeDB4 := (.node 37051945316 ⟨2,4,false,p5170,b5170⟩ (.node 37051945211 ⟨2,4,false,p5134,b5134⟩ (.node 37051945148 ⟨2,4,false,p5100,b5100⟩ (.node 37051945127 ⟨2,4,false,p5099,b5099⟩ (.node 37051945106 ⟨2,4,false,p5082,b5082⟩ .empty .empty) .empty) (.node 37051945169 ⟨2,4,false,p5117,b5117⟩ .empty .empty)) (.node 37051945253 ⟨2,4,false,p5152,b5152⟩ (.node 37051945232 ⟨2,4,false,p5135,b5135⟩ .empty .empty) (.node 37051945274 ⟨2,4,false,p5169,b5169⟩ .empty .empty))) (.node 37051945421 ⟨2,4,false,p5238,b5238⟩ (.node 37051945358 ⟨2,4,false,p5204,b5204⟩ (.node 37051945337 ⟨2,4,false,p5187,b5187⟩ .empty .empty) (.node 37051945379 ⟨2,4,false,p5221,b5221⟩ .empty .empty)) (.node 37051945463 ⟨2,4,false,p5256,b5256⟩ (.node 37051945442 ⟨2,4,false,p5239,b5239⟩ .empty .empty) (.node 37051945484 ⟨2,4,false,p5273,b5273⟩ .empty .empty))))
theorem b5081 : SubtreeBound4 3 4 false p5081 :=
  checkPartition4_sound d5081 _ _ _ _ (by decide +kernel)
noncomputable def p5274 : PartialMachine 4 := unpackPartial4 37137711185
noncomputable def d5274 : SubtreeDB4 := (.node 37137822317 ⟨2,4,false,p5363,b5363⟩ (.node 37137776012 ⟨2,4,false,p5327,b5327⟩ (.node 37137748229 ⟨2,4,false,p5293,b5293⟩ (.node 37137738968 ⟨2,4,false,p5292,b5292⟩ (.node 37137729707 ⟨2,4,false,p5275,b5275⟩ .empty .empty) .empty) (.node 37137757490 ⟨2,4,false,p5310,b5310⟩ .empty .empty)) (.node 37137794534 ⟨2,4,false,p5345,b5345⟩ (.node 37137785273 ⟨2,4,false,p5344,b5344⟩ .empty .empty) (.node 37137803795 ⟨2,4,false,p5362,b5362⟩ .empty .empty))) (.node 37137868622 ⟨2,4,false,p5415,b5415⟩ (.node 37137840839 ⟨2,4,false,p5381,b5381⟩ (.node 37137831578 ⟨2,4,false,p5364,b5364⟩ .empty .empty) (.node 37137850100 ⟨2,4,false,p5398,b5398⟩ .empty .empty)) (.node 37137887144 ⟨2,4,false,p5433,b5433⟩ (.node 37137877883 ⟨2,4,false,p5432,b5432⟩ .empty .empty) (.node 37137896405 ⟨2,4,false,p5450,b5450⟩ .empty .empty))))
theorem b5274 : SubtreeBound4 3 4 false p5274 :=
  checkPartition4_sound d5274 _ _ _ _ (by decide +kernel)
noncomputable def p5451 : PartialMachine 4 := unpackPartial4 37223477306
noncomputable def d5451 : SubtreeDB4 := (.node 37272486518 ⟨2,4,false,p5508,b5508⟩ (.node 37252066013 ⟨2,4,false,p5472,b5472⟩ (.node 37239813710 ⟨2,4,false,p5470,b5470⟩ (.node 37235729609 ⟨2,4,false,p5469,b5469⟩ (.node 37231645508 ⟨2,4,false,p5452,b5452⟩ .empty .empty) .empty) (.node 37243897811 ⟨2,4,false,p5471,b5471⟩ .empty .empty)) (.node 37260234215 ⟨2,4,false,p5506,b5506⟩ (.node 37256150114 ⟨2,4,false,p5489,b5489⟩ .empty .empty) (.node 37264318316 ⟨2,4,false,p5507,b5507⟩ .empty .empty))) (.node 37292907023 ⟨2,4,false,p5544,b5544⟩ (.node 37280654720 ⟨2,4,false,p5542,b5542⟩ (.node 37276570619 ⟨2,4,false,p5525,b5525⟩ .empty .empty) (.node 37284738821 ⟨2,4,false,p5543,b5543⟩ .empty .empty)) (.node 37301075225 ⟨2,4,false,p5578,b5578⟩ (.node 37296991124 ⟨2,4,false,p5561,b5561⟩ .empty .empty) (.node 37305159326 ⟨2,4,false,p5579,b5579⟩ .empty .empty))))
theorem b5451 : SubtreeBound4 3 4 false p5451 :=
  checkPartition4_sound d5451 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part071
