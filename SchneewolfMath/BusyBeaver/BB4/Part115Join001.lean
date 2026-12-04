import SchneewolfMath.BusyBeaver.BB4.Part115Tree009
import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part115
noncomputable def p2316 : PartialMachine 4 := unpackPartial4 1327140126
noncomputable def d2316 : SubtreeDB4 := (.node 22940202618 ⟨2,4,false,p2373,b2373⟩ (.node 13934759913 ⟨2,4,false,p2337,b2337⟩ (.node 8531494290 ⟨2,4,false,p2335,b2335⟩ (.node 6730405749 ⟨2,4,false,p2334,b2334⟩ (.node 4929317208 ⟨2,4,false,p2317,b2317⟩ .empty .empty) .empty) (.node 10332582831 ⟨2,4,false,p2336,b2336⟩ .empty .empty)) (.node 17536936995 ⟨2,4,false,p2371,b2371⟩ (.node 15735848454 ⟨2,4,false,p2354,b2354⟩ .empty .empty) (.node 19338025536 ⟨2,4,false,p2372,b2372⟩ .empty .empty))) (.node 31945645323 ⟨2,4,false,p2393,b2393⟩ (.node 26542379700 ⟨2,4,false,p2391,b2391⟩ (.node 24741291159 ⟨2,4,false,p2390,b2390⟩ .empty .empty) (.node 28343468241 ⟨2,4,false,p2392,b2392⟩ .empty .empty)) (.node 35547822405 ⟨2,4,false,p2427,b2427⟩ (.node 33746733864 ⟨2,4,false,p2410,b2410⟩ .empty .empty) (.node 37348910946 ⟨2,4,false,p2428,b2428⟩ .empty .empty))))
theorem b2316 : SubtreeBound4 3 4 false p2316 :=
  checkPartition4_sound d2316 _ _ _ _ (by decide +kernel)
end SchneewolfMath.BusyBeaver.BB4.Part115
