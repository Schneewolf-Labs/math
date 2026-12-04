import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part186
noncomputable def c810M : Machine 4 := unpackMachine4 21821223217
noncomputable def c810tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfdf0f40fd33f43f100c3c3103c4c3d
noncomputable def c810tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfe3ff7ffd0f0bcfe
noncomputable def c810t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c810tl c810tr
noncomputable def c810S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c810t⟩
theorem c810tl_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tl.values = true := by
  decide +kernel
theorem c810tr_closed : every (GhostNGram.checkLocal c810M c810S 1) c810tr.values = true := by
  decide +kernel
theorem c810t_closed : every (GhostNGram.checkLocal c810M c810S 1) c810t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c810tl c810tr (by decide +kernel) c810tl_closed c810tr_closed
noncomputable def c810 : VerifiedNonhalting4 := ⟨c810M,
  GhostNGram.check_neverHalts c810M c810S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c810t_closed)⟩
noncomputable def c811M : Machine 4 := unpackMachine4 23485223217
noncomputable def c811tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f4f3d30f7c3dfcf40f1f3c7c3100c0330fcc7ff1
noncomputable def c811tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3c33ffbffe0ffccfef3fbffd0ff4ffd0f083fe
noncomputable def c811t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c811tl c811tr
noncomputable def c811S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c811t⟩
theorem c811tl_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tl.values = true := by
  decide +kernel
theorem c811tr_closed : every (GhostNGram.checkLocal c811M c811S 1) c811tr.values = true := by
  decide +kernel
theorem c811t_closed : every (GhostNGram.checkLocal c811M c811S 1) c811t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c811tl c811tr (by decide +kernel) c811tl_closed c811tr_closed
noncomputable def c811 : VerifiedNonhalting4 := ⟨c811M,
  GhostNGram.check_neverHalts c811M c811S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c811t_closed)⟩
noncomputable def c812M : Machine 4 := unpackMachine4 24125223217
noncomputable def c812tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfd0ff7c3d03f4cfd03c43f100c03f0f0c4c3d
noncomputable def c812tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfffffffffe0fcc3fff3f83fefff43c233f8ffe
noncomputable def c812t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c812tl c812tr
noncomputable def c812S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c812t⟩
theorem c812tl_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tl.values = true := by
  decide +kernel
theorem c812tr_closed : every (GhostNGram.checkLocal c812M c812S 1) c812tr.values = true := by
  decide +kernel
theorem c812t_closed : every (GhostNGram.checkLocal c812M c812S 1) c812t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c812tl c812tr (by decide +kernel) c812tl_closed c812tr_closed
noncomputable def c812 : VerifiedNonhalting4 := ⟨c812M,
  GhostNGram.check_neverHalts c812M c812S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c812t_closed)⟩
noncomputable def c813M : Machine 4 := unpackMachine4 24765223217
noncomputable def c813tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfd33f4f3d30f7c3dfcf40f1f3c7c3100c0330fcc7ff1
noncomputable def c813tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffff83c30ffccfef3fbffd0ff4ffd0f08ffe
noncomputable def c813t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c813tl c813tr
noncomputable def c813S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c813t⟩
theorem c813tl_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tl.values = true := by
  decide +kernel
theorem c813tr_closed : every (GhostNGram.checkLocal c813M c813S 1) c813tr.values = true := by
  decide +kernel
theorem c813t_closed : every (GhostNGram.checkLocal c813M c813S 1) c813t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c813tl c813tr (by decide +kernel) c813tl_closed c813tr_closed
noncomputable def c813 : VerifiedNonhalting4 := ⟨c813M,
  GhostNGram.check_neverHalts c813M c813S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c813t_closed)⟩
noncomputable def c814M : Machine 4 := unpackMachine4 25405223217
noncomputable def c814tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7c3d03f4cfd03c43f100c03f0f0c4c3d
noncomputable def c814tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff0fcc3ff3ffccfe3ff7ffd0f0bcfe
noncomputable def c814t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c814tl c814tr
noncomputable def c814S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c814t⟩
theorem c814tl_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tl.values = true := by
  decide +kernel
theorem c814tr_closed : every (GhostNGram.checkLocal c814M c814S 1) c814tr.values = true := by
  decide +kernel
theorem c814t_closed : every (GhostNGram.checkLocal c814M c814S 1) c814t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c814tl c814tr (by decide +kernel) c814tl_closed c814tr_closed
noncomputable def c814 : VerifiedNonhalting4 := ⟨c814M,
  GhostNGram.check_neverHalts c814M c814S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c814t_closed)⟩
noncomputable def c815M : Machine 4 := unpackMachine4 1283631297
noncomputable def c815t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c230383ce03c4cf100c303003300fd
noncomputable def c815S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c815t⟩
theorem c815t_closed : every (GhostNGram.checkLocal c815M c815S 1) c815t.values = true := by
  decide +kernel
noncomputable def c815 : VerifiedNonhalting4 := ⟨c815M,
  GhostNGram.check_neverHalts c815M c815S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c815t_closed)⟩
noncomputable def c816M : Machine 4 := unpackMachine4 2563631297
noncomputable def c816tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f70f133c403d00c703100c303003300f1
noncomputable def c816tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce003cfc230383ce33083c230080c2c30b3c2
noncomputable def c816t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c816tl c816tr
noncomputable def c816S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c816t⟩
theorem c816tl_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tl.values = true := by
  decide +kernel
theorem c816tr_closed : every (GhostNGram.checkLocal c816M c816S 1) c816tr.values = true := by
  decide +kernel
theorem c816t_closed : every (GhostNGram.checkLocal c816M c816S 1) c816t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c816tl c816tr (by decide +kernel) c816tl_closed c816tr_closed
noncomputable def c816 : VerifiedNonhalting4 := ⟨c816M,
  GhostNGram.check_neverHalts c816M c816S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c816t_closed)⟩
noncomputable def c817M : Machine 4 := unpackMachine4 3843631297
noncomputable def c817tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd33c403dc0f703103c40cc00c303000c70f1
noncomputable def c817tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce003cfc230383ce33083c230080c2c30b3c2
noncomputable def c817t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c817tl c817tr
noncomputable def c817S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c817t⟩
theorem c817tl_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tl.values = true := by
  decide +kernel
theorem c817tr_closed : every (GhostNGram.checkLocal c817M c817S 1) c817tr.values = true := by
  decide +kernel
theorem c817t_closed : every (GhostNGram.checkLocal c817M c817S 1) c817t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c817tl c817tr (by decide +kernel) c817tl_closed c817tr_closed
noncomputable def c817 : VerifiedNonhalting4 := ⟨c817M,
  GhostNGram.check_neverHalts c817M c817S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c817t_closed)⟩
noncomputable def c818M : Machine 4 := unpackMachine4 7683631297
noncomputable def c818t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c3c230383ce03c4cf100c303003300fd
noncomputable def c818S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c818t⟩
theorem c818t_closed : every (GhostNGram.checkLocal c818M c818S 1) c818t.values = true := by
  decide +kernel
noncomputable def c818 : VerifiedNonhalting4 := ⟨c818M,
  GhostNGram.check_neverHalts c818M c818S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c818t_closed)⟩
noncomputable def c819M : Machine 4 := unpackMachine4 8963631297
noncomputable def c819tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303d03f70f133c403d00c703100c303003300f1
noncomputable def c819tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce003cfc230383ce33083c230080c2c30b3c2
noncomputable def c819t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c819tl c819tr
noncomputable def c819S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c819t⟩
theorem c819tl_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tl.values = true := by
  decide +kernel
theorem c819tr_closed : every (GhostNGram.checkLocal c819M c819S 1) c819tr.values = true := by
  decide +kernel
theorem c819t_closed : every (GhostNGram.checkLocal c819M c819S 1) c819t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c819tl c819tr (by decide +kernel) c819tl_closed c819tr_closed
noncomputable def c819 : VerifiedNonhalting4 := ⟨c819M,
  GhostNGram.check_neverHalts c819M c819S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c819t_closed)⟩
noncomputable def c820M : Machine 4 := unpackMachine4 10243631297
noncomputable def c820tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd33c403dc0f703103c40cc00c303000c70f1
noncomputable def c820tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3800f3f08c0e0f38cc20f080c2c008c02c30b3c2
noncomputable def c820t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c820tl c820tr
noncomputable def c820S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c820t⟩
theorem c820tl_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tl.values = true := by
  decide +kernel
theorem c820tr_closed : every (GhostNGram.checkLocal c820M c820S 1) c820tr.values = true := by
  decide +kernel
theorem c820t_closed : every (GhostNGram.checkLocal c820M c820S 1) c820t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c820tl c820tr (by decide +kernel) c820tl_closed c820tr_closed
noncomputable def c820 : VerifiedNonhalting4 := ⟨c820M,
  GhostNGram.check_neverHalts c820M c820S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c820t_closed)⟩
noncomputable def c821M : Machine 4 := unpackMachine4 14083631297
noncomputable def c821t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce00fc0fd0f08c0e03300f100c303030c0cf1
noncomputable def c821S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c821t⟩
theorem c821t_closed : every (GhostNGram.checkLocal c821M c821S 1) c821t.values = true := by
  decide +kernel
noncomputable def c821 : VerifiedNonhalting4 := ⟨c821M,
  GhostNGram.check_neverHalts c821M c821S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c821t_closed)⟩
noncomputable def c822M : Machine 4 := unpackMachine4 16643631297
noncomputable def c822tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4cf1c0f703100c303003300f1
noncomputable def c822tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f30383cecf3b3c23008cc20f08fc2
noncomputable def c822t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c822tl c822tr
noncomputable def c822S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c822t⟩
theorem c822tl_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tl.values = true := by
  decide +kernel
theorem c822tr_closed : every (GhostNGram.checkLocal c822M c822S 1) c822tr.values = true := by
  decide +kernel
theorem c822t_closed : every (GhostNGram.checkLocal c822M c822S 1) c822t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c822tl c822tr (by decide +kernel) c822tl_closed c822tr_closed
noncomputable def c822 : VerifiedNonhalting4 := ⟨c822M,
  GhostNGram.check_neverHalts c822M c822S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c822t_closed)⟩
noncomputable def c823M : Machine 4 := unpackMachine4 21763631297
noncomputable def c823t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c230383ce03c4cf100c303003300fd
noncomputable def c823S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c823t⟩
theorem c823t_closed : every (GhostNGram.checkLocal c823M c823S 1) c823t.values = true := by
  decide +kernel
noncomputable def c823 : VerifiedNonhalting4 := ⟨c823M,
  GhostNGram.check_neverHalts c823M c823S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c823t_closed)⟩
noncomputable def c824M : Machine 4 := unpackMachine4 23043631297
noncomputable def c824tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f4cf100f703dc0c40f100c303003330f1
noncomputable def c824tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e0f3b3ce0f0b3c2030b0c23308fc2
noncomputable def c824t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c824tl c824tr
noncomputable def c824S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c824t⟩
theorem c824tl_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tl.values = true := by
  decide +kernel
theorem c824tr_closed : every (GhostNGram.checkLocal c824M c824S 1) c824tr.values = true := by
  decide +kernel
theorem c824t_closed : every (GhostNGram.checkLocal c824M c824S 1) c824t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c824tl c824tr (by decide +kernel) c824tl_closed c824tr_closed
noncomputable def c824 : VerifiedNonhalting4 := ⟨c824M,
  GhostNGram.check_neverHalts c824M c824S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c824t_closed)⟩
noncomputable def c825M : Machine 4 := unpackMachine4 387631397
noncomputable def c825tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc03c70cccc300cc0f333f0003333000c3030c3c300c
noncomputable def c825tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3033c0c0030f38fce300cc0e3c383fd3fc40fd0f08cce
noncomputable def c825t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c825tl c825tr
noncomputable def c825S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c825t⟩
theorem c825tl_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tl.values = true := by
  decide +kernel
theorem c825tr_closed : every (GhostNGram.checkLocal c825M c825S 1) c825tr.values = true := by
  decide +kernel
theorem c825t_closed : every (GhostNGram.checkLocal c825M c825S 1) c825t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c825tl c825tr (by decide +kernel) c825tl_closed c825tr_closed
noncomputable def c825 : VerifiedNonhalting4 := ⟨c825M,
  GhostNGram.check_neverHalts c825M c825S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c825t_closed)⟩
noncomputable def c826M : Machine 4 := unpackMachine4 579631397
noncomputable def c826tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f103f3000f103330cff00033003cc333c0cf30303c0cc30000c0c03030cc0c3f0
noncomputable def c826tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf030300c030303f383f0e00f3800030f03803c20c03800fd0cfc43ff1033f4330e
noncomputable def c826t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15601) c826tl c826tr
noncomputable def c826S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c826t⟩
theorem c826tl_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tl.values = true := by
  decide +kernel
theorem c826tr_closed : every (GhostNGram.checkLocal c826M c826S 2) c826tr.values = true := by
  decide +kernel
theorem c826t_closed : every (GhostNGram.checkLocal c826M c826S 2) c826t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15601) c826tl c826tr (by decide +kernel) c826tl_closed c826tr_closed
noncomputable def c826 : VerifiedNonhalting4 := ⟨c826M,
  GhostNGram.check_neverHalts c826M c826S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c826t_closed)⟩
noncomputable def c827M : Machine 4 := unpackMachine4 1027631397
noncomputable def c827tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x33cc03c70cccc300cc0f330f0cfc333000c303003c300c
noncomputable def c827tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3333cccfce33383ce30cc3c230380fd0fc4ff10ff4f0e
noncomputable def c827t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c827tl c827tr
noncomputable def c827S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c827t⟩
theorem c827tl_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tl.values = true := by
  decide +kernel
theorem c827tr_closed : every (GhostNGram.checkLocal c827M c827S 1) c827tr.values = true := by
  decide +kernel
theorem c827t_closed : every (GhostNGram.checkLocal c827M c827S 1) c827t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c827tl c827tr (by decide +kernel) c827tl_closed c827tr_closed
noncomputable def c827 : VerifiedNonhalting4 := ⟨c827M,
  GhostNGram.check_neverHalts c827M c827S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c827t_closed)⟩
noncomputable def c828M : Machine 4 := unpackMachine4 1219631397
noncomputable def c828tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f10cfc40fcc0333003cc003c4c3f033fc0c0f0000c0c030333c000cc
noncomputable def c828tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f303fcc0f3303f380333033cc330e0fc3803c2003f40cfd0c03803ce
noncomputable def c828t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c828tl c828tr
noncomputable def c828S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c828t⟩
theorem c828tl_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tl.values = true := by
  decide +kernel
theorem c828tr_closed : every (GhostNGram.checkLocal c828M c828S 2) c828tr.values = true := by
  decide +kernel
theorem c828t_closed : every (GhostNGram.checkLocal c828M c828S 2) c828t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c828tl c828tr (by decide +kernel) c828tl_closed c828tr_closed
noncomputable def c828 : VerifiedNonhalting4 := ⟨c828M,
  GhostNGram.check_neverHalts c828M c828S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c828t_closed)⟩
noncomputable def c829M : Machine 4 := unpackMachine4 1283631497
noncomputable def c829t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c230383ce03c4cf100c303003f00fd
noncomputable def c829S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c829t⟩
theorem c829t_closed : every (GhostNGram.checkLocal c829M c829S 1) c829t.values = true := by
  decide +kernel
noncomputable def c829 : VerifiedNonhalting4 := ⟨c829M,
  GhostNGram.check_neverHalts c829M c829S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c829t_closed)⟩
noncomputable def c830M : Machine 4 := unpackMachine4 2563631497
noncomputable def c830tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c4cf1c0f703100c303003f00f1
noncomputable def c830tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30383cecf3b3c23008cc20f08fc2
noncomputable def c830t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c830tl c830tr
noncomputable def c830S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c830t⟩
theorem c830tl_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tl.values = true := by
  decide +kernel
theorem c830tr_closed : every (GhostNGram.checkLocal c830M c830S 1) c830tr.values = true := by
  decide +kernel
theorem c830t_closed : every (GhostNGram.checkLocal c830M c830S 1) c830t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c830tl c830tr (by decide +kernel) c830tl_closed c830tr_closed
noncomputable def c830 : VerifiedNonhalting4 := ⟨c830M,
  GhostNGram.check_neverHalts c830M c830S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c830t_closed)⟩
noncomputable def c831M : Machine 4 := unpackMachine4 3843631497
noncomputable def c831tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fd33c403dc0f703103c40fc00c303000c70f1
noncomputable def c831tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ce303cfc230383ce33083c230080c2c30b3c2
noncomputable def c831t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c831tl c831tr
noncomputable def c831S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c831t⟩
theorem c831tl_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tl.values = true := by
  decide +kernel
theorem c831tr_closed : every (GhostNGram.checkLocal c831M c831S 1) c831tr.values = true := by
  decide +kernel
theorem c831t_closed : every (GhostNGram.checkLocal c831M c831S 1) c831t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c831tl c831tr (by decide +kernel) c831tl_closed c831tr_closed
noncomputable def c831 : VerifiedNonhalting4 := ⟨c831M,
  GhostNGram.check_neverHalts c831M c831S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c831t_closed)⟩
noncomputable def c832M : Machine 4 := unpackMachine4 8963631497
noncomputable def c832tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f4cf100f703dc0c40f100c303003f30f1
noncomputable def c832tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f30383cecf3b3c23008cc20f08fc2
noncomputable def c832t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c832tl c832tr
noncomputable def c832S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c832t⟩
theorem c832tl_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tl.values = true := by
  decide +kernel
theorem c832tr_closed : every (GhostNGram.checkLocal c832M c832S 1) c832tr.values = true := by
  decide +kernel
theorem c832t_closed : every (GhostNGram.checkLocal c832M c832S 1) c832t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c832tl c832tr (by decide +kernel) c832tl_closed c832tr_closed
noncomputable def c832 : VerifiedNonhalting4 := ⟨c832M,
  GhostNGram.check_neverHalts c832M c832S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c832t_closed)⟩
noncomputable def c833M : Machine 4 := unpackMachine4 10243631497
noncomputable def c833t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ce303c3c20038c0e03c4cf100c303003f00fd
noncomputable def c833S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c833t⟩
theorem c833t_closed : every (GhostNGram.checkLocal c833M c833S 1) c833t.values = true := by
  decide +kernel
noncomputable def c833 : VerifiedNonhalting4 := ⟨c833M,
  GhostNGram.check_neverHalts c833M c833S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c833t_closed)⟩
noncomputable def c834M : Machine 4 := unpackMachine4 14083631497
noncomputable def c834tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd33c7cf103f70fc03c7c3000c303003f30f1
noncomputable def c834tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fce30fc3cecf38fceff08c0e0f0b3c23f0bc0e
noncomputable def c834t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c834tl c834tr
noncomputable def c834S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c834t⟩
theorem c834tl_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tl.values = true := by
  decide +kernel
theorem c834tr_closed : every (GhostNGram.checkLocal c834M c834S 1) c834tr.values = true := by
  decide +kernel
theorem c834t_closed : every (GhostNGram.checkLocal c834M c834S 1) c834t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c834tl c834tr (by decide +kernel) c834tl_closed c834tr_closed
noncomputable def c834 : VerifiedNonhalting4 := ⟨c834M,
  GhostNGram.check_neverHalts c834M c834S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c834t_closed)⟩
noncomputable def c835M : Machine 4 := unpackMachine4 16643631497
noncomputable def c835tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd300b03d33c7cf103f703103c40fc00c3030c3f30f1
noncomputable def c835tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff38c3f0f3b3ce3f38fc2ff083c2330bcc2cf08c0e
noncomputable def c835t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c835tl c835tr
noncomputable def c835S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c835t⟩
theorem c835tl_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tl.values = true := by
  decide +kernel
theorem c835tr_closed : every (GhostNGram.checkLocal c835M c835S 1) c835tr.values = true := by
  decide +kernel
theorem c835t_closed : every (GhostNGram.checkLocal c835M c835S 1) c835t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c835tl c835tr (by decide +kernel) c835tl_closed c835tr_closed
noncomputable def c835 : VerifiedNonhalting4 := ⟨c835M,
  GhostNGram.check_neverHalts c835M c835S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c835t_closed)⟩
noncomputable def c836M : Machine 4 := unpackMachine4 20483631497
noncomputable def c836t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3c230383ce03c4cf100c303003f00fd
noncomputable def c836S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c836t⟩
theorem c836t_closed : every (GhostNGram.checkLocal c836M c836S 1) c836t.values = true := by
  decide +kernel
noncomputable def c836 : VerifiedNonhalting4 := ⟨c836M,
  GhostNGram.check_neverHalts c836M c836S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c836t_closed)⟩
noncomputable def c837M : Machine 4 := unpackMachine4 21763631497
noncomputable def c837t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc3c230383ce03c4cf100c303003f00fd
noncomputable def c837S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c837t⟩
theorem c837t_closed : every (GhostNGram.checkLocal c837M c837S 1) c837t.values = true := by
  decide +kernel
noncomputable def c837 : VerifiedNonhalting4 := ⟨c837M,
  GhostNGram.check_neverHalts c837M c837S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c837t_closed)⟩
noncomputable def c838M : Machine 4 := unpackMachine4 387631597
noncomputable def c838tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcff00f1c3f333c03f03fcc0f30f0cfc033000c3030ccc033c
noncomputable def c838tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0c0c30f38fce330cc0e3c383fd3fc40fd0f08cce
noncomputable def c838t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3313) c838tl c838tr
noncomputable def c838S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c838t⟩
theorem c838tl_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tl.values = true := by
  decide +kernel
theorem c838tr_closed : every (GhostNGram.checkLocal c838M c838S 1) c838tr.values = true := by
  decide +kernel
theorem c838t_closed : every (GhostNGram.checkLocal c838M c838S 1) c838t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3313) c838tl c838tr (by decide +kernel) c838tl_closed c838tr_closed
noncomputable def c838 : VerifiedNonhalting4 := ⟨c838M,
  GhostNGram.check_neverHalts c838M c838S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c838t_closed)⟩
noncomputable def c839M : Machine 4 := unpackMachine4 579631597
noncomputable def c839tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30f10f3c40ffc033f003fc003c4c3f033fc0cc30000c0c03033cc000fc
noncomputable def c839tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c303f0c0c0303f38000303c0c3c0e0fc3803c2003f40cfd0c03803ce
noncomputable def c839t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c839tl c839tr
noncomputable def c839S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 2 3 2 0xc0), c839t⟩
theorem c839tl_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tl.values = true := by
  decide +kernel
theorem c839tr_closed : every (GhostNGram.checkLocal c839M c839S 2) c839tr.values = true := by
  decide +kernel
theorem c839t_closed : every (GhostNGram.checkLocal c839M c839S 2) c839t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c839tl c839tr (by decide +kernel) c839tl_closed c839tr_closed
noncomputable def c839 : VerifiedNonhalting4 := ⟨c839M,
  GhostNGram.check_neverHalts c839M c839S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c839t_closed)⟩
noncomputable def c840M : Machine 4 := unpackMachine4 1027631597
noncomputable def c840tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c43fccff00f1c0f00fc00c30300fc30fc
noncomputable def c840tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fccfce33cc3f33038cce03f43fd0f083ce
noncomputable def c840t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c840tl c840tr
noncomputable def c840S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c840t⟩
theorem c840tl_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tl.values = true := by
  decide +kernel
theorem c840tr_closed : every (GhostNGram.checkLocal c840M c840S 1) c840tr.values = true := by
  decide +kernel
theorem c840t_closed : every (GhostNGram.checkLocal c840M c840S 1) c840t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c840tl c840tr (by decide +kernel) c840tl_closed c840tr_closed
noncomputable def c840 : VerifiedNonhalting4 := ⟨c840M,
  GhostNGram.check_neverHalts c840M c840S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c840t_closed)⟩
noncomputable def c841M : Machine 4 := unpackMachine4 1219631597
noncomputable def c841t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f303fcc03c20c03803ce003c430f1000c0c030003f000fd
noncomputable def c841S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c841t⟩
theorem c841t_closed : every (GhostNGram.checkLocal c841M c841S 2) c841t.values = true := by
  decide +kernel
noncomputable def c841 : VerifiedNonhalting4 := ⟨c841M,
  GhostNGram.check_neverHalts c841M c841S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c841t_closed)⟩
noncomputable def c842M : Machine 4 := unpackMachine4 77231217
noncomputable def c842t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00f3c23f08c0e03f70fd00c00f1c3c43c2
noncomputable def c842S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c842t⟩
theorem c842t_closed : every (GhostNGram.checkLocal c842M c842S 1) c842t.values = true := by
  decide +kernel
noncomputable def c842 : VerifiedNonhalting4 := ⟨c842M,
  GhostNGram.check_neverHalts c842M c842S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c842t_closed)⟩
noncomputable def c843M : Machine 4 := unpackMachine4 141231217
noncomputable def c843tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40f100c0031c0c70f1
noncomputable def c843tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc00cfc230383c2030b0c2330b3c2
noncomputable def c843t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c843tl c843tr
noncomputable def c843S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c843t⟩
theorem c843tl_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tl.values = true := by
  decide +kernel
theorem c843tr_closed : every (GhostNGram.checkLocal c843M c843S 1) c843tr.values = true := by
  decide +kernel
theorem c843t_closed : every (GhostNGram.checkLocal c843M c843S 1) c843t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c843tl c843tr (by decide +kernel) c843tl_closed c843tr_closed
noncomputable def c843 : VerifiedNonhalting4 := ⟨c843M,
  GhostNGram.check_neverHalts c843M c843S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c843t_closed)⟩
noncomputable def c844M : Machine 4 := unpackMachine4 205231217
noncomputable def c844tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd00f703d03f40f100c0031c0c70f1
noncomputable def c844tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3003cf08fc23038cc230080c2c3083c2
noncomputable def c844t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c844tl c844tr
noncomputable def c844S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c844t⟩
theorem c844tl_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tl.values = true := by
  decide +kernel
theorem c844tr_closed : every (GhostNGram.checkLocal c844M c844S 1) c844tr.values = true := by
  decide +kernel
theorem c844t_closed : every (GhostNGram.checkLocal c844M c844S 1) c844t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c844tl c844tr (by decide +kernel) c844tl_closed c844tr_closed
noncomputable def c844 : VerifiedNonhalting4 := ⟨c844M,
  GhostNGram.check_neverHalts c844M c844S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c844t_closed)⟩
noncomputable def c845M : Machine 4 := unpackMachine4 269231217
noncomputable def c845t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c00f3c23f08c0e03f70fd00c00f1c3c43c2
noncomputable def c845S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c845t⟩
theorem c845t_closed : every (GhostNGram.checkLocal c845M c845S 1) c845t.values = true := by
  decide +kernel
noncomputable def c845 : VerifiedNonhalting4 := ⟨c845M,
  GhostNGram.check_neverHalts c845M c845S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c845t_closed)⟩
noncomputable def c846M : Machine 4 := unpackMachine4 397231217
noncomputable def c846t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30030f08c0e03c403030c00fd
noncomputable def c846S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c846t⟩
theorem c846t_closed : every (GhostNGram.checkLocal c846M c846S 1) c846t.values = true := by
  decide +kernel
noncomputable def c846 : VerifiedNonhalting4 := ⟨c846M,
  GhostNGram.check_neverHalts c846M c846S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c846t_closed)⟩
noncomputable def c847M : Machine 4 := unpackMachine4 1741231217
noncomputable def c847t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf30380cec00c0fd00c0c3103c43c2
noncomputable def c847S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c847t⟩
theorem c847t_closed : every (GhostNGram.checkLocal c847M c847S 1) c847t.values = true := by
  decide +kernel
noncomputable def c847 : VerifiedNonhalting4 := ⟨c847M,
  GhostNGram.check_neverHalts c847M c847S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c847t_closed)⟩
noncomputable def c848M : Machine 4 := unpackMachine4 14541231217
noncomputable def c848t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc0e033b00303c40fd00c0c3030c43c2
noncomputable def c848S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c848t⟩
theorem c848t_closed : every (GhostNGram.checkLocal c848M c848S 1) c848t.values = true := by
  decide +kernel
noncomputable def c848 : VerifiedNonhalting4 := ⟨c848M,
  GhostNGram.check_neverHalts c848M c848S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c848t_closed)⟩
noncomputable def c849M : Machine 4 := unpackMachine4 525231217
noncomputable def c849t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b003cf08cc20f08fc2c3f703d03f40f100c3031c3c4c02
noncomputable def c849S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c849t⟩
theorem c849t_closed : every (GhostNGram.checkLocal c849M c849S 1) c849t.values = true := by
  decide +kernel
noncomputable def c849 : VerifiedNonhalting4 := ⟨c849M,
  GhostNGram.check_neverHalts c849M c849S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c849t_closed)⟩
noncomputable def c850M : Machine 4 := unpackMachine4 1869231217
noncomputable def c850t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c3c200c00f103f4c0e
noncomputable def c850S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c850t⟩
theorem c850t_closed : every (GhostNGram.checkLocal c850M c850S 1) c850t.values = true := by
  decide +kernel
noncomputable def c850 : VerifiedNonhalting4 := ⟨c850M,
  GhostNGram.check_neverHalts c850M c850S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c850t_closed)⟩
noncomputable def c851M : Machine 4 := unpackMachine4 8269231217
noncomputable def c851t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f003300c3c200c00f103f4c0e
noncomputable def c851S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c851t⟩
theorem c851t_closed : every (GhostNGram.checkLocal c851M c851S 1) c851t.values = true := by
  decide +kernel
noncomputable def c851 : VerifiedNonhalting4 := ⟨c851M,
  GhostNGram.check_neverHalts c851M c851S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c851t_closed)⟩
noncomputable def c852M : Machine 4 := unpackMachine4 14669231217
noncomputable def c852t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f303b003300c0fd00c0c3003c43c2
noncomputable def c852S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c852t⟩
theorem c852t_closed : every (GhostNGram.checkLocal c852M c852S 1) c852t.values = true := by
  decide +kernel
noncomputable def c852 : VerifiedNonhalting4 := ⟨c852M,
  GhostNGram.check_neverHalts c852M c852S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c852t_closed)⟩
noncomputable def c853M : Machine 4 := unpackMachine4 21069231217
noncomputable def c853tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20fc40fd0ff4ff000c00f033c00f1
noncomputable def c853tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff03fc3fcc033338fcec00c03f
noncomputable def c853t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c853tl c853tr
noncomputable def c853S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c853t⟩
theorem c853tl_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tl.values = true := by
  decide +kernel
theorem c853tr_closed : every (GhostNGram.checkLocal c853M c853S 1) c853tr.values = true := by
  decide +kernel
theorem c853t_closed : every (GhostNGram.checkLocal c853M c853S 1) c853t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c853tl c853tr (by decide +kernel) c853tl_closed c853tr_closed
noncomputable def c853 : VerifiedNonhalting4 := ⟨c853M,
  GhostNGram.check_neverHalts c853M c853S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c853t_closed)⟩
noncomputable def c854M : Machine 4 := unpackMachine4 717231217
noncomputable def c854t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ec0cc3c2cf08fc2c3c40fd00c0c3003c70fd
noncomputable def c854S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c854t⟩
theorem c854t_closed : every (GhostNGram.checkLocal c854M c854S 1) c854t.values = true := by
  decide +kernel
noncomputable def c854 : VerifiedNonhalting4 := ⟨c854M,
  GhostNGram.check_neverHalts c854M c854S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c854t_closed)⟩
noncomputable def c855M : Machine 4 := unpackMachine4 2061231217
noncomputable def c855t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0cc00f0338fc2303b0ce0f080fdc3f40f100c0c31c3c73c2
noncomputable def c855S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c855t⟩
theorem c855t_closed : every (GhostNGram.checkLocal c855M c855S 1) c855t.values = true := by
  decide +kernel
noncomputable def c855 : VerifiedNonhalting4 := ⟨c855M,
  GhostNGram.check_neverHalts c855M c855S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c855t_closed)⟩
noncomputable def c856M : Machine 4 := unpackMachine4 14861231217
noncomputable def c856t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fc33b033303b3c23f080cec3f70f103f4c3100c0c3003c43c2
noncomputable def c856S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c856t⟩
theorem c856t_closed : every (GhostNGram.checkLocal c856M c856S 1) c856t.values = true := by
  decide +kernel
noncomputable def c856 : VerifiedNonhalting4 := ⟨c856M,
  GhostNGram.check_neverHalts c856M c856S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c856t_closed)⟩
noncomputable def c857M : Machine 4 := unpackMachine4 845231217
noncomputable def c857t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b033cf08cc20f08fc2c3f703d03f40f100c3031c3c4c02
noncomputable def c857S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c857t⟩
theorem c857t_closed : every (GhostNGram.checkLocal c857M c857S 1) c857t.values = true := by
  decide +kernel
noncomputable def c857 : VerifiedNonhalting4 := ⟨c857M,
  GhostNGram.check_neverHalts c857M c857S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c857t_closed)⟩
noncomputable def c858M : Machine 4 := unpackMachine4 909231217
noncomputable def c858t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc33f0ccc0e3f0bfc2c0cf0fd0f0b0f100c00f103f73c2
noncomputable def c858S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c858t⟩
theorem c858t_closed : every (GhostNGram.checkLocal c858M c858S 1) c858t.values = true := by
  decide +kernel
noncomputable def c858 : VerifiedNonhalting4 := ⟨c858M,
  GhostNGram.check_neverHalts c858M c858S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c858t_closed)⟩
noncomputable def c859M : Machine 4 := unpackMachine4 2317231217
noncomputable def c859t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300f333b0333f083c2cf08c0e0ff40fdc3f40f100c0cf0c3c73fd
noncomputable def c859S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c859t⟩
theorem c859t_closed : every (GhostNGram.checkLocal c859M c859S 1) c859t.values = true := by
  decide +kernel
noncomputable def c859 : VerifiedNonhalting4 := ⟨c859M,
  GhostNGram.check_neverHalts c859M c859S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c859t_closed)⟩
noncomputable def c860M : Machine 4 := unpackMachine4 15117231217
noncomputable def c860t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fcccec0ccfc20f0b3c230383fd03f70fd03c403030c0cf0c3c73fd
noncomputable def c860S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c860t⟩
theorem c860t_closed : every (GhostNGram.checkLocal c860M c860S 1) c860t.values = true := by
  decide +kernel
noncomputable def c860 : VerifiedNonhalting4 := ⟨c860M,
  GhostNGram.check_neverHalts c860M c860S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c860t_closed)⟩
noncomputable def c861M : Machine 4 := unpackMachine4 1165231217
noncomputable def c861t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303b033cf08cc20f08fc2c3f703d03f40f100c3031c3c4c02
noncomputable def c861S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c861t⟩
theorem c861t_closed : every (GhostNGram.checkLocal c861M c861S 1) c861t.values = true := by
  decide +kernel
noncomputable def c861 : VerifiedNonhalting4 := ⟨c861M,
  GhostNGram.check_neverHalts c861M c861S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c861t_closed)⟩
noncomputable def c862M : Machine 4 := unpackMachine4 8909231217
noncomputable def c862tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0e33383fd0f08c0e3cc00f100c0c300cc00fd
noncomputable def c862tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfcf3f00fcc3f0cf33cf3f3c0cf333c3ccff3
noncomputable def c862t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4046) c862tl c862tr
noncomputable def c862S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c862t⟩
theorem c862tl_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tl.values = true := by
  decide +kernel
theorem c862tr_closed : every (GhostNGram.checkLocal c862M c862S 1) c862tr.values = true := by
  decide +kernel
theorem c862t_closed : every (GhostNGram.checkLocal c862M c862S 1) c862t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4046) c862tl c862tr (by decide +kernel) c862tl_closed c862tr_closed
noncomputable def c862 : VerifiedNonhalting4 := ⟨c862M,
  GhostNGram.check_neverHalts c862M c862S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c862t_closed)⟩
noncomputable def c863M : Machine 4 := unpackMachine4 21709231217
noncomputable def c863tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c20fc40fd0ff4ff000c0cf00fc00f1
noncomputable def c863tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff0ff0ffccf33338fcec0cf03f
noncomputable def c863t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c863tl c863tr
noncomputable def c863S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c863t⟩
theorem c863tl_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tl.values = true := by
  decide +kernel
theorem c863tr_closed : every (GhostNGram.checkLocal c863M c863S 1) c863tr.values = true := by
  decide +kernel
theorem c863t_closed : every (GhostNGram.checkLocal c863M c863S 1) c863t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c863tl c863tr (by decide +kernel) c863tl_closed c863tr_closed
noncomputable def c863 : VerifiedNonhalting4 := ⟨c863M,
  GhostNGram.check_neverHalts c863M c863S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c863t_closed)⟩
noncomputable def c864M : Machine 4 := unpackMachine4 83631297
noncomputable def c864t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f08c0e03c403000300fd
noncomputable def c864S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c864t⟩
theorem c864t_closed : every (GhostNGram.checkLocal c864M c864S 1) c864t.values = true := by
  decide +kernel
noncomputable def c864 : VerifiedNonhalting4 := ⟨c864M,
  GhostNGram.check_neverHalts c864M c864S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c864t_closed)⟩
noncomputable def c865M : Machine 4 := unpackMachine4 275631297
noncomputable def c865t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f08c0e03c403000300fd
noncomputable def c865S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c865t⟩
theorem c865t_closed : every (GhostNGram.checkLocal c865M c865S 1) c865t.values = true := by
  decide +kernel
noncomputable def c865 : VerifiedNonhalting4 := ⟨c865M,
  GhostNGram.check_neverHalts c865M c865S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c865t_closed)⟩
noncomputable def c866M : Machine 4 := unpackMachine4 595631297
noncomputable def c866t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f08c0e03c403000300fd
noncomputable def c866S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c866t⟩
theorem c866t_closed : every (GhostNGram.checkLocal c866M c866S 1) c866t.values = true := by
  decide +kernel
noncomputable def c866 : VerifiedNonhalting4 := ⟨c866M,
  GhostNGram.check_neverHalts c866M c866S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c866t_closed)⟩
noncomputable def c867M : Machine 4 := unpackMachine4 723631297
noncomputable def c867t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3c230380f100c0c3000300fd
noncomputable def c867S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c867t⟩
theorem c867t_closed : every (GhostNGram.checkLocal c867M c867S 1) c867t.values = true := by
  decide +kernel
noncomputable def c867 : VerifiedNonhalting4 := ⟨c867M,
  GhostNGram.check_neverHalts c867M c867S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c867t_closed)⟩
noncomputable def c868M : Machine 4 := unpackMachine4 915631297
noncomputable def c868t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33303803330cc0fd00c000c03c43c2
noncomputable def c868S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c868t⟩
theorem c868t_closed : every (GhostNGram.checkLocal c868M c868S 1) c868t.values = true := by
  decide +kernel
noncomputable def c868 : VerifiedNonhalting4 := ⟨c868M,
  GhostNGram.check_neverHalts c868M c868S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c868t_closed)⟩
noncomputable def c869M : Machine 4 := unpackMachine4 1235631297
noncomputable def c869t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fccfce3038cce00cc0fd0ff430c00c000c03c43c2
noncomputable def c869S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c869t⟩
theorem c869t_closed : every (GhostNGram.checkLocal c869M c869S 1) c869t.values = true := by
  decide +kernel
noncomputable def c869 : VerifiedNonhalting4 := ⟨c869M,
  GhostNGram.check_neverHalts c869M c869S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c869t_closed)⟩
noncomputable def c870M : Machine 4 := unpackMachine4 83631397
noncomputable def c870t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f08c0e03c403000300fd
noncomputable def c870S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c870t⟩
theorem c870t_closed : every (GhostNGram.checkLocal c870M c870S 1) c870t.values = true := by
  decide +kernel
noncomputable def c870 : VerifiedNonhalting4 := ⟨c870M,
  GhostNGram.check_neverHalts c870M c870S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c870t_closed)⟩
noncomputable def c871M : Machine 4 := unpackMachine4 147631397
noncomputable def c871tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfdc3f70f100f703d00c703100c000cc0300f1
noncomputable def c871tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cc0e000f0030f0b3c2030b0c23308fc2
noncomputable def c871t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c871tl c871tr
noncomputable def c871S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c871t⟩
theorem c871tl_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tl.values = true := by
  decide +kernel
theorem c871tr_closed : every (GhostNGram.checkLocal c871M c871S 1) c871tr.values = true := by
  decide +kernel
theorem c871t_closed : every (GhostNGram.checkLocal c871M c871S 1) c871t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c871tl c871tr (by decide +kernel) c871tl_closed c871tr_closed
noncomputable def c871 : VerifiedNonhalting4 := ⟨c871M,
  GhostNGram.check_neverHalts c871M c871S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c871t_closed)⟩
noncomputable def c872M : Machine 4 := unpackMachine4 211631397
noncomputable def c872tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f400200f703d03f703103c700c00c000c00c70f1
noncomputable def c872tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300cfc2303800333083c230080c2c30b3c2
noncomputable def c872t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c872tl c872tr
noncomputable def c872S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c872t⟩
theorem c872tl_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tl.values = true := by
  decide +kernel
theorem c872tr_closed : every (GhostNGram.checkLocal c872M c872S 1) c872tr.values = true := by
  decide +kernel
theorem c872t_closed : every (GhostNGram.checkLocal c872M c872S 1) c872t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c872tl c872tr (by decide +kernel) c872tl_closed c872tr_closed
noncomputable def c872 : VerifiedNonhalting4 := ⟨c872M,
  GhostNGram.check_neverHalts c872M c872S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c872t_closed)⟩
noncomputable def c873M : Machine 4 := unpackMachine4 275631397
noncomputable def c873t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f08c0e03c403000300fd
noncomputable def c873S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c873t⟩
theorem c873t_closed : every (GhostNGram.checkLocal c873M c873S 1) c873t.values = true := by
  decide +kernel
noncomputable def c873 : VerifiedNonhalting4 := ⟨c873M,
  GhostNGram.check_neverHalts c873M c873S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c873t_closed)⟩
noncomputable def c874M : Machine 4 := unpackMachine4 403631397
noncomputable def c874t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f08c0e03c403000300fd
noncomputable def c874S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c874t⟩
theorem c874t_closed : every (GhostNGram.checkLocal c874M c874S 1) c874t.values = true := by
  decide +kernel
noncomputable def c874 : VerifiedNonhalting4 := ⟨c874M,
  GhostNGram.check_neverHalts c874M c874S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c874t_closed)⟩
noncomputable def c875M : Machine 4 := unpackMachine4 467631397
noncomputable def c875tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c430ccc300313cc000c00c0330ccc300c
noncomputable def c875tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f703d0cf733d33c73f1ccc40f1c3c403d
noncomputable def c875tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3121) c875tll c875tlr
noncomputable def c875trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc20f0b3c23c080c20ff73fd300b0c2
noncomputable def c875trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300cfce000f00333383ce3c380cec33b3ce
noncomputable def c875tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c875trl c875trr
noncomputable def c875t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c875tl c875tr
noncomputable def c875S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c875t⟩
theorem c875tll_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tll.values = true := by
  decide +kernel
theorem c875tlr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tlr.values = true := by
  decide +kernel
theorem c875tl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3121) c875tll c875tlr (by decide +kernel) c875tll_closed c875tlr_closed
theorem c875trl_closed : every (GhostNGram.checkLocal c875M c875S 1) c875trl.values = true := by
  decide +kernel
theorem c875trr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875trr.values = true := by
  decide +kernel
theorem c875tr_closed : every (GhostNGram.checkLocal c875M c875S 1) c875tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c875trl c875trr (by decide +kernel) c875trl_closed c875trr_closed
theorem c875t_closed : every (GhostNGram.checkLocal c875M c875S 1) c875t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c875tl c875tr (by decide +kernel) c875tl_closed c875tr_closed
noncomputable def c875 : VerifiedNonhalting4 := ⟨c875M,
  GhostNGram.check_neverHalts c875M c875S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c875t_closed)⟩
noncomputable def c876M : Machine 4 := unpackMachine4 531631397
noncomputable def c876tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330c00c400cc03030c0cc333000c303030c0f30
noncomputable def c876tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x333d03f403dc0f433dc3c4cf10cc733103c73f1
noncomputable def c876tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c876tll c876tlr
noncomputable def c876trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c2cf080c2c308cc2c008c020ff73fd0008f02
noncomputable def c876trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3003300f3ce3f380033c38cce003b00e30383ce
noncomputable def c876tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c876trl c876trr
noncomputable def c876t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c876tl c876tr
noncomputable def c876S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c876t⟩
theorem c876tll_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tll.values = true := by
  decide +kernel
theorem c876tlr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tlr.values = true := by
  decide +kernel
theorem c876tl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c876tll c876tlr (by decide +kernel) c876tll_closed c876tlr_closed
theorem c876trl_closed : every (GhostNGram.checkLocal c876M c876S 1) c876trl.values = true := by
  decide +kernel
theorem c876trr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876trr.values = true := by
  decide +kernel
theorem c876tr_closed : every (GhostNGram.checkLocal c876M c876S 1) c876tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c876trl c876trr (by decide +kernel) c876trl_closed c876trr_closed
theorem c876t_closed : every (GhostNGram.checkLocal c876M c876S 1) c876t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c876tl c876tr (by decide +kernel) c876tl_closed c876tr_closed
noncomputable def c876 : VerifiedNonhalting4 := ⟨c876M,
  GhostNGram.check_neverHalts c876M c876S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c876t_closed)⟩
noncomputable def c877M : Machine 4 := unpackMachine4 595631397
noncomputable def c877t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x30f08c0e03c403000300fd
noncomputable def c877S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c877t⟩
theorem c877t_closed : every (GhostNGram.checkLocal c877M c877S 1) c877t.values = true := by
  decide +kernel
noncomputable def c877 : VerifiedNonhalting4 := ⟨c877M,
  GhostNGram.check_neverHalts c877M c877S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c877t_closed)⟩
noncomputable def c878M : Machine 4 := unpackMachine4 723631397
noncomputable def c878t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc3c230380f100c0c3000300fd
noncomputable def c878S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c878t⟩
theorem c878t_closed : every (GhostNGram.checkLocal c878M c878S 1) c878t.values = true := by
  decide +kernel
noncomputable def c878 : VerifiedNonhalting4 := ⟨c878M,
  GhostNGram.check_neverHalts c878M c878S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c878t_closed)⟩
noncomputable def c879M : Machine 4 := unpackMachine4 787631397
noncomputable def c879t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3380330f08c0e3c38f3103c400c00c033030c40fd
noncomputable def c879S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c879t⟩
theorem c879t_closed : every (GhostNGram.checkLocal c879M c879S 1) c879t.values = true := by
  decide +kernel
noncomputable def c879 : VerifiedNonhalting4 := ⟨c879M,
  GhostNGram.check_neverHalts c879M c879S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c879t_closed)⟩
noncomputable def c880M : Machine 4 := unpackMachine4 851631397
noncomputable def c880tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc02f00b03d03f70fdc0c40f100c000cc0330f1
noncomputable def c880tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc033c0ccc333f0bfc2f3083c2cf08c0e
noncomputable def c880t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c880tl c880tr
noncomputable def c880S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c880t⟩
theorem c880tl_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tl.values = true := by
  decide +kernel
theorem c880tr_closed : every (GhostNGram.checkLocal c880M c880S 1) c880tr.values = true := by
  decide +kernel
theorem c880t_closed : every (GhostNGram.checkLocal c880M c880S 1) c880t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c880tl c880tr (by decide +kernel) c880tl_closed c880tr_closed
noncomputable def c880 : VerifiedNonhalting4 := ⟨c880M,
  GhostNGram.check_neverHalts c880M c880S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c880t_closed)⟩
noncomputable def c881M : Machine 4 := unpackMachine4 915631397
noncomputable def c881t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33303803330cc0fd00c000c03c43c2
noncomputable def c881S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c881t⟩
theorem c881t_closed : every (GhostNGram.checkLocal c881M c881S 1) c881t.values = true := by
  decide +kernel
noncomputable def c881 : VerifiedNonhalting4 := ⟨c881M,
  GhostNGram.check_neverHalts c881M c881S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c881t_closed)⟩
noncomputable def c882M : Machine 4 := unpackMachine4 1043631397
noncomputable def c882t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380333c383c23038cce03f40f10fc400c00c00f00c303fd
noncomputable def c882S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c882t⟩
theorem c882t_closed : every (GhostNGram.checkLocal c882M c882S 1) c882t.values = true := by
  decide +kernel
noncomputable def c882 : VerifiedNonhalting4 := ⟨c882M,
  GhostNGram.check_neverHalts c882M c882S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c882t_closed)⟩
noncomputable def c883M : Machine 4 := unpackMachine4 1107631397
noncomputable def c883t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x330f08c0e03c403000300fd
noncomputable def c883S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c883t⟩
theorem c883t_closed : every (GhostNGram.checkLocal c883M c883S 1) c883t.values = true := by
  decide +kernel
noncomputable def c883 : VerifiedNonhalting4 := ⟨c883M,
  GhostNGram.check_neverHalts c883M c883S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c883t_closed)⟩
noncomputable def c884M : Machine 4 := unpackMachine4 1171631397
noncomputable def c884tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc430ccc330313cc000c00c0330ccc300c
noncomputable def c884tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd0cf733d03f403dc3c4cf1cfc703d
noncomputable def c884tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c884tll c884tlr
noncomputable def c884trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30383c2cf08fc2030b0c2cff4c023c08cc2
noncomputable def c884trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc333f38033c0cc3ce033b0ce333b3ce
noncomputable def c884tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c884trl c884trr
noncomputable def c884t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c884tl c884tr
noncomputable def c884S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c884t⟩
theorem c884tll_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tll.values = true := by
  decide +kernel
theorem c884tlr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tlr.values = true := by
  decide +kernel
theorem c884tl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c884tll c884tlr (by decide +kernel) c884tll_closed c884tlr_closed
theorem c884trl_closed : every (GhostNGram.checkLocal c884M c884S 1) c884trl.values = true := by
  decide +kernel
theorem c884trr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884trr.values = true := by
  decide +kernel
theorem c884tr_closed : every (GhostNGram.checkLocal c884M c884S 1) c884tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c884trl c884trr (by decide +kernel) c884trl_closed c884trr_closed
theorem c884t_closed : every (GhostNGram.checkLocal c884M c884S 1) c884t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c884tl c884tr (by decide +kernel) c884tl_closed c884tr_closed
noncomputable def c884 : VerifiedNonhalting4 := ⟨c884M,
  GhostNGram.check_neverHalts c884M c884S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c884t_closed)⟩
noncomputable def c885M : Machine 4 := unpackMachine4 1235631397
noncomputable def c885t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33f38f0e33380330f080fd0ff430c00c000c03c4c0e
noncomputable def c885S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c885t⟩
theorem c885t_closed : every (GhostNGram.checkLocal c885M c885S 1) c885t.values = true := by
  decide +kernel
noncomputable def c885 : VerifiedNonhalting4 := ⟨c885M,
  GhostNGram.check_neverHalts c885M c885S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c885t_closed)⟩
noncomputable def c886M : Machine 4 := unpackMachine4 83631497
noncomputable def c886tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x33c40c3c003c430f130fc0cff0000c0c03003cc0003c
noncomputable def c886tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0300f380fce0c00c300e003f40cfd00f083f0e
noncomputable def c886t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c886tl c886tr
noncomputable def c886S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c886t⟩
theorem c886tl_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tl.values = true := by
  decide +kernel
theorem c886tr_closed : every (GhostNGram.checkLocal c886M c886S 2) c886tr.values = true := by
  decide +kernel
theorem c886t_closed : every (GhostNGram.checkLocal c886M c886S 2) c886t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c886tl c886tr (by decide +kernel) c886tl_closed c886tr_closed
noncomputable def c886 : VerifiedNonhalting4 := ⟨c886M,
  GhostNGram.check_neverHalts c886M c886S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c886t_closed)⟩
noncomputable def c887M : Machine 4 := unpackMachine4 275631497
noncomputable def c887t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc00cc03303b3c23f08003c3f70f103f703c00c003c03c43c2
noncomputable def c887S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c887t⟩
theorem c887t_closed : every (GhostNGram.checkLocal c887M c887S 1) c887t.values = true := by
  decide +kernel
noncomputable def c887 : VerifiedNonhalting4 := ⟨c887M,
  GhostNGram.check_neverHalts c887M c887S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c887t_closed)⟩
noncomputable def c888M : Machine 4 := unpackMachine4 723631497
noncomputable def c888t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cfc33303bcfd0f0bc0e03f7c3c03c403c00c3c3030f0cfd
noncomputable def c888S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c888t⟩
theorem c888t_closed : every (GhostNGram.checkLocal c888M c888S 1) c888t.values = true := by
  decide +kernel
noncomputable def c888 : VerifiedNonhalting4 := ⟨c888M,
  GhostNGram.check_neverHalts c888M c888S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c888t_closed)⟩
noncomputable def c889M : Machine 4 := unpackMachine4 915631497
noncomputable def c889t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc0e30cc0fd00c003c03c43c2
noncomputable def c889S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c889t⟩
theorem c889t_closed : every (GhostNGram.checkLocal c889M c889S 1) c889t.values = true := by
  decide +kernel
noncomputable def c889 : VerifiedNonhalting4 := ⟨c889M,
  GhostNGram.check_neverHalts c889M c889S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c889t_closed)⟩
noncomputable def c890M : Machine 4 := unpackMachine4 83631597
noncomputable def c890t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc30f08c0e03c403000f00fd
noncomputable def c890S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c890t⟩
theorem c890t_closed : every (GhostNGram.checkLocal c890M c890S 1) c890t.values = true := by
  decide +kernel
noncomputable def c890 : VerifiedNonhalting4 := ⟨c890M,
  GhostNGram.check_neverHalts c890M c890S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c890t_closed)⟩
noncomputable def c891M : Machine 4 := unpackMachine4 147631597
noncomputable def c891tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfdc3c403dc0f703100c003cc0f00f1
noncomputable def c891tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc330380c3c30f3c23008cc20f08fc2
noncomputable def c891t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c891tl c891tr
noncomputable def c891S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c891t⟩
theorem c891tl_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tl.values = true := by
  decide +kernel
theorem c891tr_closed : every (GhostNGram.checkLocal c891M c891S 1) c891tr.values = true := by
  decide +kernel
theorem c891t_closed : every (GhostNGram.checkLocal c891M c891S 1) c891t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c891tl c891tr (by decide +kernel) c891tl_closed c891tr_closed
noncomputable def c891 : VerifiedNonhalting4 := ⟨c891M,
  GhostNGram.check_neverHalts c891M c891S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c891t_closed)⟩
noncomputable def c892M : Machine 4 := unpackMachine4 211631597
noncomputable def c892t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c00e30380fd00c003c03c43c2
noncomputable def c892S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c892t⟩
theorem c892t_closed : every (GhostNGram.checkLocal c892M c892S 1) c892t.values = true := by
  decide +kernel
noncomputable def c892 : VerifiedNonhalting4 := ⟨c892M,
  GhostNGram.check_neverHalts c892M c892S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c892t_closed)⟩
noncomputable def c893M : Machine 4 := unpackMachine4 403631597
noncomputable def c893t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc30f08c0e3c380f100c033000f00fd
noncomputable def c893S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c893t⟩
theorem c893t_closed : every (GhostNGram.checkLocal c893M c893S 1) c893t.values = true := by
  decide +kernel
noncomputable def c893 : VerifiedNonhalting4 := ⟨c893M,
  GhostNGram.check_neverHalts c893M c893S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c893t_closed)⟩
noncomputable def c894M : Machine 4 := unpackMachine4 467631597
noncomputable def c894tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcc433cccf30313cc003c00c0330ccc303c
noncomputable def c894tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f703d0cf733d33c73f13cc40f1c3c403d
noncomputable def c894tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c894tll c894tlr
noncomputable def c894trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc20f0b3c23c080c20ff73fd300b0c2
noncomputable def c894trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x330cfce030f0c333383ce3c380cec33b3ce
noncomputable def c894tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c894trl c894trr
noncomputable def c894t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c894tl c894tr
noncomputable def c894S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c894t⟩
theorem c894tll_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tll.values = true := by
  decide +kernel
theorem c894tlr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tlr.values = true := by
  decide +kernel
theorem c894tl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c894tll c894tlr (by decide +kernel) c894tll_closed c894tlr_closed
theorem c894trl_closed : every (GhostNGram.checkLocal c894M c894S 1) c894trl.values = true := by
  decide +kernel
theorem c894trr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894trr.values = true := by
  decide +kernel
theorem c894tr_closed : every (GhostNGram.checkLocal c894M c894S 1) c894tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c894trl c894trr (by decide +kernel) c894trl_closed c894trr_closed
theorem c894t_closed : every (GhostNGram.checkLocal c894M c894S 1) c894t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c894tl c894tr (by decide +kernel) c894tl_closed c894tr_closed
noncomputable def c894 : VerifiedNonhalting4 := ⟨c894M,
  GhostNGram.check_neverHalts c894M c894S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c894t_closed)⟩
noncomputable def c895M : Machine 4 := unpackMachine4 531631597
noncomputable def c895t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30c3c230380fd00c003c03c4302
noncomputable def c895S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c895t⟩
theorem c895t_closed : every (GhostNGram.checkLocal c895M c895S 1) c895t.values = true := by
  decide +kernel
noncomputable def c895 : VerifiedNonhalting4 := ⟨c895M,
  GhostNGram.check_neverHalts c895M c895S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c895t_closed)⟩
noncomputable def c896M : Machine 4 := unpackMachine4 595631597
noncomputable def c896t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cf0e000c30303f43c200c003c03c4c0e
noncomputable def c896S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c896t⟩
theorem c896t_closed : every (GhostNGram.checkLocal c896M c896S 1) c896t.values = true := by
  decide +kernel
noncomputable def c896 : VerifiedNonhalting4 := ⟨c896M,
  GhostNGram.check_neverHalts c896M c896S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c896t_closed)⟩
noncomputable def c897M : Machine 4 := unpackMachine4 787631597
noncomputable def c897tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4c0230f7c3d03f40f1c3c703c00c003cc0c703d
noncomputable def c897tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf3f3ccc0e03cf0f3cf08fc2330bcc20f0bfc2
noncomputable def c897t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c897tl c897tr
noncomputable def c897S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c897t⟩
theorem c897tl_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tl.values = true := by
  decide +kernel
theorem c897tr_closed : every (GhostNGram.checkLocal c897M c897S 1) c897tr.values = true := by
  decide +kernel
theorem c897t_closed : every (GhostNGram.checkLocal c897M c897S 1) c897t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c897tl c897tr (by decide +kernel) c897tl_closed c897tr_closed
noncomputable def c897 : VerifiedNonhalting4 := ⟨c897M,
  GhostNGram.check_neverHalts c897M c897S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c897t_closed)⟩
noncomputable def c898M : Machine 4 := unpackMachine4 851631597
noncomputable def c898t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f08c0e03c403000f00fd
noncomputable def c898S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c898t⟩
theorem c898t_closed : every (GhostNGram.checkLocal c898M c898S 1) c898t.values = true := by
  decide +kernel
noncomputable def c898 : VerifiedNonhalting4 := ⟨c898M,
  GhostNGram.check_neverHalts c898M c898S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c898t_closed)⟩
noncomputable def c899M : Machine 4 := unpackMachine4 1043631597
noncomputable def c899t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f380f33c383c23038cce03f40f10fc403c00c03f00cf03fd
noncomputable def c899S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c899t⟩
theorem c899t_closed : every (GhostNGram.checkLocal c899M c899S 1) c899t.values = true := by
  decide +kernel
noncomputable def c899 : VerifiedNonhalting4 := ⟨c899M,
  GhostNGram.check_neverHalts c899M c899S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c899t_closed)⟩
noncomputable def c900M : Machine 4 := unpackMachine4 1107631597
noncomputable def c900t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfce03ccf0e0f08c0e33383f103f433c00c003c03c43fd
noncomputable def c900S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c900t⟩
theorem c900t_closed : every (GhostNGram.checkLocal c900M c900S 1) c900t.values = true := by
  decide +kernel
noncomputable def c900 : VerifiedNonhalting4 := ⟨c900M,
  GhostNGram.check_neverHalts c900M c900S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c900t_closed)⟩
noncomputable def c901M : Machine 4 := unpackMachine4 1171631597
noncomputable def c901t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf30f08c0e03c403000f00fd
noncomputable def c901S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c901t⟩
theorem c901t_closed : every (GhostNGram.checkLocal c901M c901S 1) c901t.values = true := by
  decide +kernel
noncomputable def c901 : VerifiedNonhalting4 := ⟨c901M,
  GhostNGram.check_neverHalts c901M c901S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c901t_closed)⟩
noncomputable def c902M : Machine 4 := unpackMachine4 1235631597
noncomputable def c902t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf30fcccce3038f0e3f380fd0ff433c00c003c03c43c2
noncomputable def c902S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c902t⟩
theorem c902t_closed : every (GhostNGram.checkLocal c902M c902S 1) c902t.values = true := by
  decide +kernel
noncomputable def c902 : VerifiedNonhalting4 := ⟨c902M,
  GhostNGram.check_neverHalts c902M c902S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c902t_closed)⟩
noncomputable def c903M : Machine 4 := unpackMachine4 1309231217
noncomputable def c903t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303800f03f403003c43c2
noncomputable def c903S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c903t⟩
theorem c903t_closed : every (GhostNGram.checkLocal c903M c903S 1) c903t.values = true := by
  decide +kernel
noncomputable def c903 : VerifiedNonhalting4 := ⟨c903M,
  GhostNGram.check_neverHalts c903M c903S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c903t_closed)⟩
noncomputable def c904M : Machine 4 := unpackMachine4 5213231217
noncomputable def c904t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303800303f403003c43c2
noncomputable def c904S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c904t⟩
theorem c904t_closed : every (GhostNGram.checkLocal c904M c904S 1) c904t.values = true := by
  decide +kernel
noncomputable def c904 : VerifiedNonhalting4 := ⟨c904M,
  GhostNGram.check_neverHalts c904M c904S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c904t_closed)⟩
noncomputable def c905M : Machine 4 := unpackMachine4 5533231217
noncomputable def c905t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303800303f403003c43c2
noncomputable def c905S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c905t⟩
theorem c905t_closed : every (GhostNGram.checkLocal c905M c905S 1) c905t.values = true := by
  decide +kernel
noncomputable def c905 : VerifiedNonhalting4 := ⟨c905M,
  GhostNGram.check_neverHalts c905M c905S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c905t_closed)⟩
noncomputable def c906M : Machine 4 := unpackMachine4 5853231217
noncomputable def c906t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cc0e00cc0fd00c0c3003c43c2
noncomputable def c906S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c906t⟩
theorem c906t_closed : every (GhostNGram.checkLocal c906M c906S 1) c906t.values = true := by
  decide +kernel
noncomputable def c906 : VerifiedNonhalting4 := ⟨c906M,
  GhostNGram.check_neverHalts c906M c906S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c906t_closed)⟩
noncomputable def c907M : Machine 4 := unpackMachine4 6173231217
noncomputable def c907t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc3c3f3003c0333338fce03cc3c203f43fd03c403003c03f00fc4c0e
noncomputable def c907S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c907t⟩
theorem c907t_closed : every (GhostNGram.checkLocal c907M c907S 1) c907t.values = true := by
  decide +kernel
noncomputable def c907 : VerifiedNonhalting4 := ⟨c907M,
  GhostNGram.check_neverHalts c907M c907S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c907t_closed)⟩
noncomputable def c908M : Machine 4 := unpackMachine4 7709231217
noncomputable def c908t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303800f03f403003c43c2
noncomputable def c908S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c908t⟩
theorem c908t_closed : every (GhostNGram.checkLocal c908M c908S 1) c908t.values = true := by
  decide +kernel
noncomputable def c908 : VerifiedNonhalting4 := ⟨c908M,
  GhostNGram.check_neverHalts c908M c908S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c908t_closed)⟩
noncomputable def c909M : Machine 4 := unpackMachine4 8989231217
noncomputable def c909t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf00f08300e0c30b30020030b30c2003f4003d300f4c031000c00031003c43002
noncomputable def c909S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0xcc3300), c909t⟩
theorem c909t_closed : every (GhostNGram.checkLocal c909M c909S 2) c909t.values = true := by
  decide +kernel
noncomputable def c909 : VerifiedNonhalting4 := ⟨c909M,
  GhostNGram.check_neverHalts c909M c909S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c909t_closed)⟩
noncomputable def c910M : Machine 4 := unpackMachine4 10269231217
noncomputable def c910tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xb03d03f70fd03c70f100c0031c0c403d
noncomputable def c910tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc03cfc2303800f33083c230080c2c30b3c2
noncomputable def c910t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c910tl c910tr
noncomputable def c910S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c910t⟩
theorem c910tl_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tl.values = true := by
  decide +kernel
theorem c910tr_closed : every (GhostNGram.checkLocal c910M c910S 1) c910tr.values = true := by
  decide +kernel
theorem c910t_closed : every (GhostNGram.checkLocal c910M c910S 1) c910t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c910tl c910tr (by decide +kernel) c910tl_closed c910tr_closed
noncomputable def c910 : VerifiedNonhalting4 := ⟨c910M,
  GhostNGram.check_neverHalts c910M c910S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c910t_closed)⟩
noncomputable def c911M : Machine 4 := unpackMachine4 11933231217
noncomputable def c911t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf303800303f403003c43c2
noncomputable def c911S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c911t⟩
theorem c911t_closed : every (GhostNGram.checkLocal c911M c911S 1) c911t.values = true := by
  decide +kernel
noncomputable def c911 : VerifiedNonhalting4 := ⟨c911M,
  GhostNGram.check_neverHalts c911M c911S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c911t_closed)⟩
noncomputable def c912M : Machine 4 := unpackMachine4 12573231217
noncomputable def c912t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c30f3f38f0e33380330f080fd0ff40f100c00f00fc4c0e
noncomputable def c912S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c912t⟩
theorem c912t_closed : every (GhostNGram.checkLocal c912M c912S 1) c912t.values = true := by
  decide +kernel
noncomputable def c912 : VerifiedNonhalting4 := ⟨c912M,
  GhostNGram.check_neverHalts c912M c912S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c912t_closed)⟩
noncomputable def c913M : Machine 4 := unpackMachine4 15773231217
noncomputable def c913t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30300fcc0e3c380ce03c40fd00c0c313cc43c2
noncomputable def c913S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c913t⟩
theorem c913t_closed : every (GhostNGram.checkLocal c913M c913S 1) c913t.values = true := by
  decide +kernel
noncomputable def c913 : VerifiedNonhalting4 := ⟨c913M,
  GhostNGram.check_neverHalts c913M c913S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c913t_closed)⟩
noncomputable def c914M : Machine 4 := unpackMachine4 16413231217
noncomputable def c914tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff43f13fc40fd3cc40f100c00f030c4cf1
noncomputable def c914tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f3f3833300fccce3038f0e03383ce
noncomputable def c914t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c914tl c914tr
noncomputable def c914S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c914t⟩
theorem c914tl_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tl.values = true := by
  decide +kernel
theorem c914tr_closed : every (GhostNGram.checkLocal c914M c914S 1) c914tr.values = true := by
  decide +kernel
theorem c914t_closed : every (GhostNGram.checkLocal c914M c914S 1) c914t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c914tl c914tr (by decide +kernel) c914tl_closed c914tr_closed
noncomputable def c914 : VerifiedNonhalting4 := ⟨c914M,
  GhostNGram.check_neverHalts c914M c914S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c914t_closed)⟩
noncomputable def c915M : Machine 4 := unpackMachine4 18653231217
noncomputable def c915t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff0cfc0e30cc03f0f08cfdf3f40f100c3c3003f4c0e
noncomputable def c915S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c915t⟩
theorem c915t_closed : every (GhostNGram.checkLocal c915M c915S 1) c915t.values = true := by
  decide +kernel
noncomputable def c915 : VerifiedNonhalting4 := ⟨c915M,
  GhostNGram.check_neverHalts c915M c915S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c915t_closed)⟩
noncomputable def c916M : Machine 4 := unpackMachine4 20509231217
noncomputable def c916t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f0cfccce3038f0e3f380fd0ff40f100c00f00fc43c2
noncomputable def c916S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c916t⟩
theorem c916t_closed : every (GhostNGram.checkLocal c916M c916S 1) c916t.values = true := by
  decide +kernel
noncomputable def c916 : VerifiedNonhalting4 := ⟨c916M,
  GhostNGram.check_neverHalts c916M c916S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c916t_closed)⟩
noncomputable def c917M : Machine 4 := unpackMachine4 21789231217
noncomputable def c917t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x303803f03f403003c43c2
noncomputable def c917S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c917t⟩
theorem c917t_closed : every (GhostNGram.checkLocal c917M c917S 1) c917t.values = true := by
  decide +kernel
noncomputable def c917 : VerifiedNonhalting4 := ⟨c917M,
  GhostNGram.check_neverHalts c917M c917S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c917t_closed)⟩
noncomputable def c918M : Machine 4 := unpackMachine4 23069231217
noncomputable def c918tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc02c0f40fdc3f70f100c303103c403d
noncomputable def c918tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0fcc0e00ff3c2c308cc20f08fc2
noncomputable def c918t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c918tl c918tr
noncomputable def c918S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c918t⟩
theorem c918tl_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tl.values = true := by
  decide +kernel
theorem c918tr_closed : every (GhostNGram.checkLocal c918M c918S 1) c918tr.values = true := by
  decide +kernel
theorem c918t_closed : every (GhostNGram.checkLocal c918M c918S 1) c918t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c918tl c918tr (by decide +kernel) c918tl_closed c918tr_closed
noncomputable def c918 : VerifiedNonhalting4 := ⟨c918M,
  GhostNGram.check_neverHalts c918M c918S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c918t_closed)⟩
noncomputable def c919M : Machine 4 := unpackMachine4 24733231217
noncomputable def c919t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3038f0e030c0fd00c033003c43c2
noncomputable def c919S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c919t⟩
theorem c919t_closed : every (GhostNGram.checkLocal c919M c919S 1) c919t.values = true := by
  decide +kernel
noncomputable def c919 : VerifiedNonhalting4 := ⟨c919M,
  GhostNGram.check_neverHalts c919M c919S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c919t_closed)⟩
noncomputable def c920M : Machine 4 := unpackMachine4 25373231217
noncomputable def c920t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc33f3f38f0e33380f30f080fd0ff40f100c03f00fc4c0e
noncomputable def c920S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c920t⟩
theorem c920t_closed : every (GhostNGram.checkLocal c920M c920S 1) c920t.values = true := by
  decide +kernel
noncomputable def c920 : VerifiedNonhalting4 := ⟨c920M,
  GhostNGram.check_neverHalts c920M c920S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c920t_closed)⟩
noncomputable def c921M : Machine 4 := unpackMachine4 35631217
noncomputable def c921t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ef3f43c230f80fd00c3c3003c4cfd
noncomputable def c921S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c921t⟩
theorem c921t_closed : every (GhostNGram.checkLocal c921M c921S 1) c921t.values = true := by
  decide +kernel
noncomputable def c921 : VerifiedNonhalting4 := ⟨c921M,
  GhostNGram.check_neverHalts c921M c921S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c921t_closed)⟩
noncomputable def c922M : Machine 4 := unpackMachine4 2669231217
noncomputable def c922tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3008cc2c0f40fdc3f70f133c703100c303003c7cf1
noncomputable def c922tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333fccf3ffbffef00cc3e0ff8fc20f0b3c2ff0b3fe
noncomputable def c922t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c922tl c922tr
noncomputable def c922S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c922t⟩
theorem c922tl_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tl.values = true := by
  decide +kernel
theorem c922tr_closed : every (GhostNGram.checkLocal c922M c922S 1) c922tr.values = true := by
  decide +kernel
theorem c922t_closed : every (GhostNGram.checkLocal c922M c922S 1) c922t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c922tl c922tr (by decide +kernel) c922tl_closed c922tr_closed
noncomputable def c922 : VerifiedNonhalting4 := ⟨c922M,
  GhostNGram.check_neverHalts c922M c922S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c922t_closed)⟩
noncomputable def c923M : Machine 4 := unpackMachine4 3949231217
noncomputable def c923tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f080fdc3f43c2c3c4cf100c303003c7cf1
noncomputable def c923tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc03f00cccfcff8ffec0f8c3e0ffbffe
noncomputable def c923t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c923tl c923tr
noncomputable def c923S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c923t⟩
theorem c923tl_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tl.values = true := by
  decide +kernel
theorem c923tr_closed : every (GhostNGram.checkLocal c923M c923S 1) c923tr.values = true := by
  decide +kernel
theorem c923t_closed : every (GhostNGram.checkLocal c923M c923S 1) c923t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c923tl c923tr (by decide +kernel) c923tl_closed c923tr_closed
noncomputable def c923 : VerifiedNonhalting4 := ⟨c923M,
  GhostNGram.check_neverHalts c923M c923S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c923t_closed)⟩
noncomputable def c924M : Machine 4 := unpackMachine4 5229231217
noncomputable def c924tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33c23f080fdc3f43c2c3c4cf100c303003c7cf1
noncomputable def c924tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33fc03c03cccf3ffbffe30f83fecff8003
noncomputable def c924t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16322) c924tl c924tr
noncomputable def c924S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c924t⟩
theorem c924tl_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tl.values = true := by
  decide +kernel
theorem c924tr_closed : every (GhostNGram.checkLocal c924M c924S 1) c924tr.values = true := by
  decide +kernel
theorem c924t_closed : every (GhostNGram.checkLocal c924M c924S 1) c924t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16322) c924tl c924tr (by decide +kernel) c924tl_closed c924tr_closed
noncomputable def c924 : VerifiedNonhalting4 := ⟨c924M,
  GhostNGram.check_neverHalts c924M c924S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c924t_closed)⟩
noncomputable def c925M : Machine 4 := unpackMachine4 9069231217
noncomputable def c925tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f70fd3cf433dccf7f3df3c70f133c703100c303003c703d
noncomputable def c925tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffffb3fe3ffbc0330f8fc2ff083c2330bcc2cf083fe
noncomputable def c925t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c925tl c925tr
noncomputable def c925S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c925t⟩
theorem c925tl_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tl.values = true := by
  decide +kernel
theorem c925tr_closed : every (GhostNGram.checkLocal c925M c925S 1) c925tr.values = true := by
  decide +kernel
theorem c925t_closed : every (GhostNGram.checkLocal c925M c925S 1) c925t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c925tl c925tr (by decide +kernel) c925tl_closed c925tr_closed
noncomputable def c925 : VerifiedNonhalting4 := ⟨c925M,
  GhostNGram.check_neverHalts c925M c925S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c925t_closed)⟩
noncomputable def c926M : Machine 4 := unpackMachine4 11629231217
noncomputable def c926tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32816af9bdef6e00090dd6dc00025b75b701abe007bdb800000000601ab400001806af8000f6e1abe0f7bdb8
noncomputable def c926tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x66800058e3357bdef3c4000006530200016de4c08cd5807bcf13356000f2840003adbcc9000ceb6db94cd58f7bcf1
noncomputable def c926tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 805320341) c926tll c926tlr
noncomputable def c926trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x66806eb570000eb4246c0030dd6837000db75a0dc066edd65ee019a3de6ab8066ef79aae019a37597b8cd58000403
noncomputable def c926trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x336bbdedd9ccda807b767336a3dedd9ccd5ef6ee5b019bbdbad5ccd5806ee5b33563dbb96ccda8003767
noncomputable def c926tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27530816343) c926trl c926trr
noncomputable def c926t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27515132590) c926tl c926tr
noncomputable def c926S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1bdec7bdbadb00f7b7586eb6f6e1edc01b80018000), (unpackWindows 4 3 5 0x19a66ac0030000), c926t⟩
theorem c926tll_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tll.values = true := by
  decide +kernel
theorem c926tlr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tlr.values = true := by
  decide +kernel
theorem c926tl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 805320341) c926tll c926tlr (by decide +kernel) c926tll_closed c926tlr_closed
theorem c926trl_closed : every (GhostNGram.checkLocal c926M c926S 2) c926trl.values = true := by
  decide +kernel
theorem c926trr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926trr.values = true := by
  decide +kernel
theorem c926tr_closed : every (GhostNGram.checkLocal c926M c926S 2) c926tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27530816343) c926trl c926trr (by decide +kernel) c926trl_closed c926trr_closed
theorem c926t_closed : every (GhostNGram.checkLocal c926M c926S 2) c926t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27515132590) c926tl c926tr (by decide +kernel) c926tl_closed c926tr_closed
noncomputable def c926 : VerifiedNonhalting4 := ⟨c926M,
  GhostNGram.check_neverHalts c926M c926S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c926t_closed)⟩
noncomputable def c927M : Machine 4 := unpackMachine4 15469231217
noncomputable def c927tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc02f0080fdc0f7c3dc3f70f133c703100c303003c7cf1
noncomputable def c927tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfff3ffffecff8ffef00ffc230fb3c2f3083c23f083fe
noncomputable def c927t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c927tl c927tr
noncomputable def c927S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c927t⟩
theorem c927tl_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tl.values = true := by
  decide +kernel
theorem c927tr_closed : every (GhostNGram.checkLocal c927M c927S 1) c927tr.values = true := by
  decide +kernel
theorem c927t_closed : every (GhostNGram.checkLocal c927M c927S 1) c927t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c927tl c927tr (by decide +kernel) c927tl_closed c927tr_closed
noncomputable def c927 : VerifiedNonhalting4 := ⟨c927M,
  GhostNGram.check_neverHalts c927M c927S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c927t_closed)⟩
noncomputable def c928M : Machine 4 := unpackMachine4 16749231217
noncomputable def c928t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff00ccff3ffbc3e0ffbffe0f0bcf103f40f100c303033c4c3e
noncomputable def c928S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c928t⟩
theorem c928t_closed : every (GhostNGram.checkLocal c928M c928S 1) c928t.values = true := by
  decide +kernel
noncomputable def c928 : VerifiedNonhalting4 := ⟨c928M,
  GhostNGram.check_neverHalts c928M c928S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c928t_closed)⟩
noncomputable def c929M : Machine 4 := unpackMachine4 18029231217
noncomputable def c929t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfff0fccfffff83fe3ffbc030f0bcf103f40f100c303033c4c3e
noncomputable def c929S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c929t⟩
theorem c929t_closed : every (GhostNGram.checkLocal c929M c929S 1) c929t.values = true := by
  decide +kernel
noncomputable def c929 : VerifiedNonhalting4 := ⟨c929M,
  GhostNGram.check_neverHalts c929M c929S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c929t_closed)⟩
noncomputable def c930M : Machine 4 := unpackMachine4 21869231217
noncomputable def c930tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd33c7cf100c303003c40fd
noncomputable def c930tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffffef00fc3ff3f83fe30fbc3e33f8ffe
noncomputable def c930t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c930tl c930tr
noncomputable def c930S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c930t⟩
theorem c930tl_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tl.values = true := by
  decide +kernel
theorem c930tr_closed : every (GhostNGram.checkLocal c930M c930S 1) c930tr.values = true := by
  decide +kernel
theorem c930t_closed : every (GhostNGram.checkLocal c930M c930S 1) c930t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c930tl c930tr (by decide +kernel) c930tl_closed c930tr_closed
noncomputable def c930 : VerifiedNonhalting4 := ⟨c930M,
  GhostNGram.check_neverHalts c930M c930S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c930t_closed)⟩
noncomputable def c931M : Machine 4 := unpackMachine4 23149231217
noncomputable def c931t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcfffff83fe3ffbc030f0bcf103f40f100c303033c4c3e
noncomputable def c931S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c931t⟩
theorem c931t_closed : every (GhostNGram.checkLocal c931M c931S 1) c931t.values = true := by
  decide +kernel
noncomputable def c931 : VerifiedNonhalting4 := ⟨c931M,
  GhostNGram.check_neverHalts c931M c931S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c931t_closed)⟩
noncomputable def c932M : Machine 4 := unpackMachine4 173231217
noncomputable def c932t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00ffc230fb3c2f3083c23f08c0203f70fdc3c4030c0c40f1c0f4cc2
noncomputable def c932S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c932t⟩
theorem c932t_closed : every (GhostNGram.checkLocal c932M c932S 1) c932t.values = true := by
  decide +kernel
noncomputable def c932 : VerifiedNonhalting4 := ⟨c932M,
  GhostNGram.check_neverHalts c932M c932S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c932t_closed)⟩
noncomputable def c933M : Machine 4 := unpackMachine4 237231217
noncomputable def c933tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc00b03d03f70fd03c70f100c0031c0c403d
noncomputable def c933tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00cfc2ff08c3ef3083c2030b0c2330b3c2
noncomputable def c933t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c933tl c933tr
noncomputable def c933S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c933t⟩
theorem c933tl_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tl.values = true := by
  decide +kernel
theorem c933tr_closed : every (GhostNGram.checkLocal c933M c933S 1) c933tr.values = true := by
  decide +kernel
theorem c933t_closed : every (GhostNGram.checkLocal c933M c933S 1) c933t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c933tl c933tr (by decide +kernel) c933tl_closed c933tr_closed
noncomputable def c933 : VerifiedNonhalting4 := ⟨c933M,
  GhostNGram.check_neverHalts c933M c933S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c933t_closed)⟩
noncomputable def c934M : Machine 4 := unpackMachine4 301231217
noncomputable def c934t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3003f00cc3e3f0bfc2000f0fd0f0b0f100c00f103f73c2
noncomputable def c934S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c934t⟩
theorem c934t_closed : every (GhostNGram.checkLocal c934M c934S 1) c934t.values = true := by
  decide +kernel
noncomputable def c934 : VerifiedNonhalting4 := ⟨c934M,
  GhostNGram.check_neverHalts c934M c934S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c934t_closed)⟩
noncomputable def c935M : Machine 4 := unpackMachine4 429231257
noncomputable def c935t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c033f08c3e0f08c02330b3c203f70f1c0f703100c0c0c03c70fd
noncomputable def c935S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c935t⟩
theorem c935t_closed : every (GhostNGram.checkLocal c935M c935S 1) c935t.values = true := by
  decide +kernel
noncomputable def c935 : VerifiedNonhalting4 := ⟨c935M,
  GhostNGram.check_neverHalts c935M c935S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c935t_closed)⟩
noncomputable def c936M : Machine 4 := unpackMachine4 429231277
noncomputable def c936tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f403dc0f40fdc0c40f100c0c0c00c70f1
noncomputable def c936tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c03cf08fc230f8cc230080c2c3083c2
noncomputable def c936t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c936tl c936tr
noncomputable def c936S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c936t⟩
theorem c936tl_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tl.values = true := by
  decide +kernel
theorem c936tr_closed : every (GhostNGram.checkLocal c936M c936S 1) c936tr.values = true := by
  decide +kernel
theorem c936t_closed : every (GhostNGram.checkLocal c936M c936S 1) c936t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c936tl c936tr (by decide +kernel) c936tl_closed c936tr_closed
noncomputable def c936 : VerifiedNonhalting4 := ⟨c936M,
  GhostNGram.check_neverHalts c936M c936S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c936t_closed)⟩
noncomputable def c937M : Machine 4 := unpackMachine4 429231297
noncomputable def c937t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c030f08c3ec00c0f100c0c3030300fd
noncomputable def c937S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c937t⟩
theorem c937t_closed : every (GhostNGram.checkLocal c937M c937S 1) c937t.values = true := by
  decide +kernel
noncomputable def c937 : VerifiedNonhalting4 := ⟨c937M,
  GhostNGram.check_neverHalts c937M c937S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c937t_closed)⟩
noncomputable def c938M : Machine 4 := unpackMachine4 429231337
noncomputable def c938t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf00c3c230f80f100c000c30300fd
noncomputable def c938S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c938t⟩
theorem c938t_closed : every (GhostNGram.checkLocal c938M c938S 1) c938t.values = true := by
  decide +kernel
noncomputable def c938 : VerifiedNonhalting4 := ⟨c938M,
  GhostNGram.check_neverHalts c938M c938S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c938t_closed)⟩
noncomputable def c939M : Machine 4 := unpackMachine4 429231357
noncomputable def c939t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00cfc230f83c23008cc2cf080fd00f703d03c40303033031c3c70fd
noncomputable def c939S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c939t⟩
theorem c939t_closed : every (GhostNGram.checkLocal c939M c939S 1) c939t.values = true := by
  decide +kernel
noncomputable def c939 : VerifiedNonhalting4 := ⟨c939M,
  GhostNGram.check_neverHalts c939M c939S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c939t_closed)⟩
noncomputable def c940M : Machine 4 := unpackMachine4 429231377
noncomputable def c940tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd000b03dc3c403d03f4031c0c700c00c000c30300f1
noncomputable def c940tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300fc0300fb03e30f83c2cf0b0c230080c23308fc2
noncomputable def c940t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c940tl c940tr
noncomputable def c940S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c940t⟩
theorem c940tl_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tl.values = true := by
  decide +kernel
theorem c940tr_closed : every (GhostNGram.checkLocal c940M c940S 1) c940tr.values = true := by
  decide +kernel
theorem c940t_closed : every (GhostNGram.checkLocal c940M c940S 1) c940t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c940tl c940tr (by decide +kernel) c940tl_closed c940tr_closed
noncomputable def c940 : VerifiedNonhalting4 := ⟨c940M,
  GhostNGram.check_neverHalts c940M c940S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c940t_closed)⟩
noncomputable def c941M : Machine 4 := unpackMachine4 429231437
noncomputable def c941t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0fbc03f3f43c230f80f103f4c3c00c3c30f0f0cfd
noncomputable def c941S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c941t⟩
theorem c941t_closed : every (GhostNGram.checkLocal c941M c941S 1) c941t.values = true := by
  decide +kernel
noncomputable def c941 : VerifiedNonhalting4 := ⟨c941M,
  GhostNGram.check_neverHalts c941M c941S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c941t_closed)⟩
noncomputable def c942M : Machine 4 := unpackMachine4 429231477
noncomputable def c942tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fdc3c703d03f703100c0c3cf0f00f1
noncomputable def c942tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033f0bfc230f83c2f008cc2f30b3c2
noncomputable def c942t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c942tl c942tr
noncomputable def c942S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c942t⟩
theorem c942tl_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tl.values = true := by
  decide +kernel
theorem c942tr_closed : every (GhostNGram.checkLocal c942M c942S 1) c942tr.values = true := by
  decide +kernel
theorem c942t_closed : every (GhostNGram.checkLocal c942M c942S 1) c942t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c942tl c942tr (by decide +kernel) c942tl_closed c942tr_closed
noncomputable def c942 : VerifiedNonhalting4 := ⟨c942M,
  GhostNGram.check_neverHalts c942M c942S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c942t_closed)⟩
noncomputable def c943M : Machine 4 := unpackMachine4 429231497
noncomputable def c943t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030f08c3e03c403030f00fd
noncomputable def c943S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c943t⟩
theorem c943t_closed : every (GhostNGram.checkLocal c943M c943S 1) c943t.values = true := by
  decide +kernel
noncomputable def c943 : VerifiedNonhalting4 := ⟨c943M,
  GhostNGram.check_neverHalts c943M c943S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c943t_closed)⟩
noncomputable def c944M : Machine 4 := unpackMachine4 429231557
noncomputable def c944t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c030f08c3e03c403030f00fd
noncomputable def c944S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c944t⟩
theorem c944t_closed : every (GhostNGram.checkLocal c944M c944S 1) c944t.values = true := by
  decide +kernel
noncomputable def c944 : VerifiedNonhalting4 := ⟨c944M,
  GhostNGram.check_neverHalts c944M c944S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c944t_closed)⟩
noncomputable def c945M : Machine 4 := unpackMachine4 493231217
noncomputable def c945tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30fd30f7c3d03f70f100c303103c703d
noncomputable def c945tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c033f0bfc230f83c2f008cc2f30b3c2
noncomputable def c945t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c945tl c945tr
noncomputable def c945S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c945t⟩
theorem c945tl_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tl.values = true := by
  decide +kernel
theorem c945tr_closed : every (GhostNGram.checkLocal c945M c945S 1) c945tr.values = true := by
  decide +kernel
theorem c945t_closed : every (GhostNGram.checkLocal c945M c945S 1) c945t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c945tl c945tr (by decide +kernel) c945tl_closed c945tr_closed
noncomputable def c945 : VerifiedNonhalting4 := ⟨c945M,
  GhostNGram.check_neverHalts c945M c945S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c945t_closed)⟩
noncomputable def c946M : Machine 4 := unpackMachine4 557231217
noncomputable def c946t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc0303f403003c43c2
noncomputable def c946S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c946t⟩
theorem c946t_closed : every (GhostNGram.checkLocal c946M c946S 1) c946t.values = true := by
  decide +kernel
noncomputable def c946 : VerifiedNonhalting4 := ⟨c946M,
  GhostNGram.check_neverHalts c946M c946S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c946t_closed)⟩
noncomputable def c947M : Machine 4 := unpackMachine4 14701231217
noncomputable def c947t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ffc3f30fbc3ef00ccfdf3f40f100c3c3003f43c2
noncomputable def c947S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c947t⟩
theorem c947t_closed : every (GhostNGram.checkLocal c947M c947S 1) c947t.values = true := by
  decide +kernel
noncomputable def c947 : VerifiedNonhalting4 := ⟨c947M,
  GhostNGram.check_neverHalts c947M c947S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c947t_closed)⟩
noncomputable def c948M : Machine 4 := unpackMachine4 749231217
noncomputable def c948t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cc3c230fbc3e03f4cfd00c3c3003c7cfd
noncomputable def c948S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c948t⟩
theorem c948t_closed : every (GhostNGram.checkLocal c948M c948S 1) c948t.values = true := by
  decide +kernel
noncomputable def c948 : VerifiedNonhalting4 := ⟨c948M,
  GhostNGram.check_neverHalts c948M c948S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c948t_closed)⟩
noncomputable def c949M : Machine 4 := unpackMachine4 14893231217
noncomputable def c949t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0cfc3f33f8c3ef0fbcfef3f40fd33f7c3100c3c3003c43c2
noncomputable def c949S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c949t⟩
theorem c949t_closed : every (GhostNGram.checkLocal c949M c949S 1) c949t.values = true := by
  decide +kernel
noncomputable def c949 : VerifiedNonhalting4 := ⟨c949M,
  GhostNGram.check_neverHalts c949M c949S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c949t_closed)⟩
noncomputable def c950M : Machine 4 := unpackMachine4 877231217
noncomputable def c950tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30080fdc3f70f100c303103c703d
noncomputable def c950tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0cffc230fb3c2330bcc20f08fc2
noncomputable def c950t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c950tl c950tr
noncomputable def c950S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c950t⟩
theorem c950tl_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tl.values = true := by
  decide +kernel
theorem c950tr_closed : every (GhostNGram.checkLocal c950M c950S 1) c950tr.values = true := by
  decide +kernel
theorem c950t_closed : every (GhostNGram.checkLocal c950M c950S 1) c950t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c950tl c950tr (by decide +kernel) c950tl_closed c950tr_closed
noncomputable def c950 : VerifiedNonhalting4 := ⟨c950M,
  GhostNGram.check_neverHalts c950M c950S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c950t_closed)⟩
noncomputable def c951M : Machine 4 := unpackMachine4 941231217
noncomputable def c951t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30fbc3303f403003c43c2
noncomputable def c951S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c951t⟩
theorem c951t_closed : every (GhostNGram.checkLocal c951M c951S 1) c951t.values = true := by
  decide +kernel
noncomputable def c951 : VerifiedNonhalting4 := ⟨c951M,
  GhostNGram.check_neverHalts c951M c951S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c951t_closed)⟩
noncomputable def c952M : Machine 4 := unpackMachine4 1069231237
noncomputable def c952t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30fbc330f0b3c23f0b0f103f4ccc00c300c03c70fd
noncomputable def c952S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c952t⟩
theorem c952t_closed : every (GhostNGram.checkLocal c952M c952S 1) c952t.values = true := by
  decide +kernel
noncomputable def c952 : VerifiedNonhalting4 := ⟨c952M,
  GhostNGram.check_neverHalts c952M c952S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c952t_closed)⟩
noncomputable def c953M : Machine 4 := unpackMachine4 1069231257
noncomputable def c953t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c333f08c3e0f08c02330b3c203f70f1c0f703100c0ccc03c70fd
noncomputable def c953S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c953t⟩
theorem c953t_closed : every (GhostNGram.checkLocal c953M c953S 1) c953t.values = true := by
  decide +kernel
noncomputable def c953 : VerifiedNonhalting4 := ⟨c953M,
  GhostNGram.check_neverHalts c953M c953S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c953t_closed)⟩
noncomputable def c954M : Machine 4 := unpackMachine4 1069231277
noncomputable def c954t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ccc3e30cc03ecf08fc2c0fb0fdc3c40fd333003003330cc03c43c2
noncomputable def c954S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c954t⟩
theorem c954t_closed : every (GhostNGram.checkLocal c954M c954S 1) c954t.values = true := by
  decide +kernel
noncomputable def c954 : VerifiedNonhalting4 := ⟨c954M,
  GhostNGram.check_neverHalts c954M c954S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c954t_closed)⟩
noncomputable def c955M : Machine 4 := unpackMachine4 1069231337
noncomputable def c955tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33f403c20ff3000f1003f430cc0f330030c000c00c3003c3033cc
noncomputable def c955tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33ffccff333c3ccfcf33c0ccfc330f0f8333e0fcf8f333
noncomputable def c955t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c955tl c955tr
noncomputable def c955S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 2 3 2 0xc0), c955t⟩
theorem c955tl_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tl.values = true := by
  decide +kernel
theorem c955tr_closed : every (GhostNGram.checkLocal c955M c955S 2) c955tr.values = true := by
  decide +kernel
theorem c955t_closed : every (GhostNGram.checkLocal c955M c955S 2) c955t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c955tl c955tr (by decide +kernel) c955tl_closed c955tr_closed
noncomputable def c955 : VerifiedNonhalting4 := ⟨c955M,
  GhostNGram.check_neverHalts c955M c955S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c955t_closed)⟩
noncomputable def c956M : Machine 4 := unpackMachine4 1069231357
noncomputable def c956tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf703d0cf40f100c0cccc0c70f1
noncomputable def c956tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfc230f83c2c3f4c02330b3c2
noncomputable def c956t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c956tl c956tr
noncomputable def c956S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c956t⟩
theorem c956tl_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tl.values = true := by
  decide +kernel
theorem c956tr_closed : every (GhostNGram.checkLocal c956M c956S 1) c956tr.values = true := by
  decide +kernel
theorem c956t_closed : every (GhostNGram.checkLocal c956M c956S 1) c956t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c956tl c956tr (by decide +kernel) c956tl_closed c956tr_closed
noncomputable def c956 : VerifiedNonhalting4 := ⟨c956M,
  GhostNGram.check_neverHalts c956M c956S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c956t_closed)⟩
noncomputable def c957M : Machine 4 := unpackMachine4 1069231437
noncomputable def c957t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3ef0cc3c233f7cfd30fbcfc03c7c3c00c3c3033f00fd
noncomputable def c957S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c957t⟩
theorem c957t_closed : every (GhostNGram.checkLocal c957M c957S 1) c957t.values = true := by
  decide +kernel
noncomputable def c957 : VerifiedNonhalting4 := ⟨c957M,
  GhostNGram.check_neverHalts c957M c957S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c957t_closed)⟩
noncomputable def c958M : Machine 4 := unpackMachine4 1069231457
noncomputable def c958tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f703df0f40fdc0c40f100c0cfcf3f30f1
noncomputable def c958tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c333f0bfc230f83c2f008cc2f30b3c2
noncomputable def c958t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c958tl c958tr
noncomputable def c958S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c958t⟩
theorem c958tl_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tl.values = true := by
  decide +kernel
theorem c958tr_closed : every (GhostNGram.checkLocal c958M c958S 1) c958tr.values = true := by
  decide +kernel
theorem c958t_closed : every (GhostNGram.checkLocal c958M c958S 1) c958t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c958tl c958tr (by decide +kernel) c958tl_closed c958tr_closed
noncomputable def c958 : VerifiedNonhalting4 := ⟨c958M,
  GhostNGram.check_neverHalts c958M c958S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c958t_closed)⟩
noncomputable def c959M : Machine 4 := unpackMachine4 1069231477
noncomputable def c959t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f08c3ef0f80f100c0cfcf3f00fd
noncomputable def c959S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c959t⟩
theorem c959t_closed : every (GhostNGram.checkLocal c959M c959S 1) c959t.values = true := by
  decide +kernel
noncomputable def c959 : VerifiedNonhalting4 := ⟨c959M,
  GhostNGram.check_neverHalts c959M c959S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c959t_closed)⟩
noncomputable def c960M : Machine 4 := unpackMachine4 1133231217
noncomputable def c960t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c330f08c3ef0f8cfd00c00f103f7cfd
noncomputable def c960S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c960t⟩
theorem c960t_closed : every (GhostNGram.checkLocal c960M c960S 1) c960t.values = true := by
  decide +kernel
noncomputable def c960 : VerifiedNonhalting4 := ⟨c960M,
  GhostNGram.check_neverHalts c960M c960S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c960t_closed)⟩
noncomputable def c961M : Machine 4 := unpackMachine4 15277231217
noncomputable def c961t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33f0fccfe30fbc3ef3f8cfdf3f40f100c3c3003f43c2
noncomputable def c961S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c961t⟩
theorem c961t_closed : every (GhostNGram.checkLocal c961M c961S 1) c961t.values = true := by
  decide +kernel
noncomputable def c961 : VerifiedNonhalting4 := ⟨c961M,
  GhostNGram.check_neverHalts c961M c961S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c961t_closed)⟩
noncomputable def c962M : Machine 4 := unpackMachine4 1331631297
noncomputable def c962t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xf0f08c3e03c403003300fd
noncomputable def c962S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c962t⟩
theorem c962t_closed : every (GhostNGram.checkLocal c962M c962S 1) c962t.values = true := by
  decide +kernel
noncomputable def c962 : VerifiedNonhalting4 := ⟨c962M,
  GhostNGram.check_neverHalts c962M c962S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c962t_closed)⟩
noncomputable def c963M : Machine 4 := unpackMachine4 14131631297
noncomputable def c963t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c230f80f100c0c3003300fd
noncomputable def c963S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c963t⟩
theorem c963t_closed : every (GhostNGram.checkLocal c963M c963S 1) c963t.values = true := by
  decide +kernel
noncomputable def c963 : VerifiedNonhalting4 := ⟨c963M,
  GhostNGram.check_neverHalts c963M c963S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c963t_closed)⟩
noncomputable def c964M : Machine 4 := unpackMachine4 115631397
noncomputable def c964t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff830330f83fd0f08cfe0fc43cc03c43f000c00f003300fd
noncomputable def c964S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c964t⟩
theorem c964t_closed : every (GhostNGram.checkLocal c964M c964S 1) c964t.values = true := by
  decide +kernel
noncomputable def c964 : VerifiedNonhalting4 := ⟨c964M,
  GhostNGram.check_neverHalts c964M c964S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c964t_closed)⟩
noncomputable def c965M : Machine 4 := unpackMachine4 179631397
noncomputable def c965t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3030f08c3e03c403003300fd
noncomputable def c965S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c965t⟩
theorem c965t_closed : every (GhostNGram.checkLocal c965M c965S 1) c965t.values = true := by
  decide +kernel
noncomputable def c965 : VerifiedNonhalting4 := ⟨c965M,
  GhostNGram.check_neverHalts c965M c965S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c965t_closed)⟩
noncomputable def c966M : Machine 4 := unpackMachine4 243631397
noncomputable def c966tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f403dc0f40fdc0c40f100c00ccc3330f1
noncomputable def c966tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cc3e0c0f3030f0b3c2030b0c23308fc2
noncomputable def c966t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c966tl c966tr
noncomputable def c966S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c966t⟩
theorem c966tl_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tl.values = true := by
  decide +kernel
theorem c966tr_closed : every (GhostNGram.checkLocal c966M c966S 1) c966tr.values = true := by
  decide +kernel
theorem c966t_closed : every (GhostNGram.checkLocal c966M c966S 1) c966t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c966tl c966tr (by decide +kernel) c966tl_closed c966tr_closed
noncomputable def c966 : VerifiedNonhalting4 := ⟨c966M,
  GhostNGram.check_neverHalts c966M c966S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c966t_closed)⟩
noncomputable def c967M : Machine 4 := unpackMachine4 435631397
noncomputable def c967t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0cc3e3cf80fd00c00cc03c43c2
noncomputable def c967S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c967t⟩
theorem c967t_closed : every (GhostNGram.checkLocal c967M c967S 1) c967t.values = true := by
  decide +kernel
noncomputable def c967 : VerifiedNonhalting4 := ⟨c967M,
  GhostNGram.check_neverHalts c967M c967S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c967t_closed)⟩
noncomputable def c968M : Machine 4 := unpackMachine4 499631397
noncomputable def c968tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303130c43cccf300313fc00cc00c03f0cfc30cc
noncomputable def c968tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f703d0cf733dcfc4ff103c70f10fc403d
noncomputable def c968tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13105) c968tll c968tlr
noncomputable def c968trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc20f0b3c23c080c20ff73fd300b0c2
noncomputable def c968trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c0cffe0c0f30333f83fe3cf80fec3fb3fe
noncomputable def c968tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c968trl c968trr
noncomputable def c968t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c968tl c968tr
noncomputable def c968S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c968t⟩
theorem c968tll_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tll.values = true := by
  decide +kernel
theorem c968tlr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tlr.values = true := by
  decide +kernel
theorem c968tl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13105) c968tll c968tlr (by decide +kernel) c968tll_closed c968tlr_closed
theorem c968trl_closed : every (GhostNGram.checkLocal c968M c968S 1) c968trl.values = true := by
  decide +kernel
theorem c968trr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968trr.values = true := by
  decide +kernel
theorem c968tr_closed : every (GhostNGram.checkLocal c968M c968S 1) c968tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c968trl c968trr (by decide +kernel) c968trl_closed c968trr_closed
theorem c968t_closed : every (GhostNGram.checkLocal c968M c968S 1) c968t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c968tl c968tr (by decide +kernel) c968tl_closed c968tr_closed
noncomputable def c968 : VerifiedNonhalting4 := ⟨c968M,
  GhostNGram.check_neverHalts c968M c968S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c968t_closed)⟩
noncomputable def c969M : Machine 4 := unpackMachine4 563631397
noncomputable def c969tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcf3003103330cc0f303f0cfc30f000c00f033c0ff0
noncomputable def c969tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33dccf4ff100f703dc3c43f10cc733103c73f1
noncomputable def c969tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12337) c969tll c969tlr
noncomputable def c969trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0b3c2030b0c2330b002300b3fdc3f43fd0008f02
noncomputable def c969trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33033c0f3fe3ff83033cf8cfe00fb03e30f83fe
noncomputable def c969tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4034) c969trl c969trr
noncomputable def c969t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c969tl c969tr
noncomputable def c969S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c969t⟩
theorem c969tll_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tll.values = true := by
  decide +kernel
theorem c969tlr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tlr.values = true := by
  decide +kernel
theorem c969tl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12337) c969tll c969tlr (by decide +kernel) c969tll_closed c969tlr_closed
theorem c969trl_closed : every (GhostNGram.checkLocal c969M c969S 1) c969trl.values = true := by
  decide +kernel
theorem c969trr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969trr.values = true := by
  decide +kernel
theorem c969tr_closed : every (GhostNGram.checkLocal c969M c969S 1) c969tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4034) c969trl c969trr (by decide +kernel) c969trl_closed c969trr_closed
theorem c969t_closed : every (GhostNGram.checkLocal c969M c969S 1) c969t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c969tl c969tr (by decide +kernel) c969tl_closed c969tr_closed
noncomputable def c969 : VerifiedNonhalting4 := ⟨c969M,
  GhostNGram.check_neverHalts c969M c969S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c969t_closed)⟩
noncomputable def c970M : Machine 4 := unpackMachine4 627631397
noncomputable def c970t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30330f8f3e000c0fd00c00cc03c43c2
noncomputable def c970S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c970t⟩
theorem c970t_closed : every (GhostNGram.checkLocal c970M c970S 1) c970t.values = true := by
  decide +kernel
noncomputable def c970 : VerifiedNonhalting4 := ⟨c970M,
  GhostNGram.check_neverHalts c970M c970S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c970t_closed)⟩
noncomputable def c971M : Machine 4 := unpackMachine4 755631397
noncomputable def c971t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0cccc3e0ff43c233f83cc03c4ff000c0cf003300fd
noncomputable def c971S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c971t⟩
theorem c971t_closed : every (GhostNGram.checkLocal c971M c971S 1) c971t.values = true := by
  decide +kernel
noncomputable def c971 : VerifiedNonhalting4 := ⟨c971M,
  GhostNGram.check_neverHalts c971M c971S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c971t_closed)⟩
noncomputable def c972M : Machine 4 := unpackMachine4 819631397
noncomputable def c972t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3fe3ff8c3e0ff43c233f8ff133c43f10f300300fc00cc03c40fd
noncomputable def c972S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c972t⟩
theorem c972t_closed : every (GhostNGram.checkLocal c972M c972S 1) c972t.values = true := by
  decide +kernel
noncomputable def c972 : VerifiedNonhalting4 := ⟨c972M,
  GhostNGram.check_neverHalts c972M c972S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c972t_closed)⟩
noncomputable def c973M : Machine 4 := unpackMachine4 883631397
noncomputable def c973tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x300b03d03f70fdc0c40f100c00ccc3330f1
noncomputable def c973tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfccc333ccccf333f0bfc2f3083c2cf08c3e
noncomputable def c973t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c973tl c973tr
noncomputable def c973S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c973t⟩
theorem c973tl_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tl.values = true := by
  decide +kernel
theorem c973tr_closed : every (GhostNGram.checkLocal c973M c973S 1) c973tr.values = true := by
  decide +kernel
theorem c973t_closed : every (GhostNGram.checkLocal c973M c973S 1) c973t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c973tl c973tr (by decide +kernel) c973tl_closed c973tr_closed
noncomputable def c973 : VerifiedNonhalting4 := ⟨c973M,
  GhostNGram.check_neverHalts c973M c973S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c973t_closed)⟩
noncomputable def c974M : Machine 4 := unpackMachine4 1075631397
noncomputable def c974t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ff83333cf83c230f8cfe03f40f10fc40cc00c00f00f303fd
noncomputable def c974S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c974t⟩
theorem c974t_closed : every (GhostNGram.checkLocal c974M c974S 1) c974t.values = true := by
  decide +kernel
noncomputable def c974 : VerifiedNonhalting4 := ⟨c974M,
  GhostNGram.check_neverHalts c974M c974S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c974t_closed)⟩
noncomputable def c975M : Machine 4 := unpackMachine4 1139631397
noncomputable def c975t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccc3e3cf80fd00c00cc03c43c2
noncomputable def c975S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c975t⟩
theorem c975t_closed : every (GhostNGram.checkLocal c975M c975S 1) c975t.values = true := by
  decide +kernel
noncomputable def c975 : VerifiedNonhalting4 := ⟨c975M,
  GhostNGram.check_neverHalts c975M c975S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c975t_closed)⟩
noncomputable def c976M : Machine 4 := unpackMachine4 1203631397
noncomputable def c976tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc43cccf330313fc00cc00c03f0cfc30cc
noncomputable def c976tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f433dccf40fd3fc403dc3c43f1cfc703d
noncomputable def c976tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c976tll c976tlr
noncomputable def c976trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30f83c2cf08fc2030b0c2cff4c023c08cc2
noncomputable def c976trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf333ff8333cccc3fe03fb0fe33fb3fe
noncomputable def c976tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c976trl c976trr
noncomputable def c976t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c976tl c976tr
noncomputable def c976S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c976t⟩
theorem c976tll_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tll.values = true := by
  decide +kernel
theorem c976tlr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tlr.values = true := by
  decide +kernel
theorem c976tl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c976tll c976tlr (by decide +kernel) c976tll_closed c976tlr_closed
theorem c976trl_closed : every (GhostNGram.checkLocal c976M c976S 1) c976trl.values = true := by
  decide +kernel
theorem c976trr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976trr.values = true := by
  decide +kernel
theorem c976tr_closed : every (GhostNGram.checkLocal c976M c976S 1) c976tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c976trl c976trr (by decide +kernel) c976trl_closed c976trr_closed
theorem c976t_closed : every (GhostNGram.checkLocal c976M c976S 1) c976t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c976tl c976tr (by decide +kernel) c976tl_closed c976tr_closed
noncomputable def c976 : VerifiedNonhalting4 := ⟨c976M,
  GhostNGram.check_neverHalts c976M c976S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c976t_closed)⟩
noncomputable def c977M : Machine 4 := unpackMachine4 1267631397
noncomputable def c977t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cc3f33ff8f3e33f83330f080fd0ff43cc00c00cc03c4c3e
noncomputable def c977S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c977t⟩
theorem c977t_closed : every (GhostNGram.checkLocal c977M c977S 1) c977t.values = true := by
  decide +kernel
noncomputable def c977 : VerifiedNonhalting4 := ⟨c977M,
  GhostNGram.check_neverHalts c977M c977S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c977t_closed)⟩
noncomputable def c978M : Machine 4 := unpackMachine4 14131631497
noncomputable def c978t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f30fbcfd0f0bc3e03f7cfc03c40fc00c3c3033f0cfd
noncomputable def c978S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c978t⟩
theorem c978t_closed : every (GhostNGram.checkLocal c978M c978S 1) c978t.values = true := by
  decide +kernel
noncomputable def c978 : VerifiedNonhalting4 := ⟨c978M,
  GhostNGram.check_neverHalts c978M c978S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c978t_closed)⟩
noncomputable def c979M : Machine 4 := unpackMachine4 115631597
noncomputable def c979t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c30f08c3e03c403003f00fd
noncomputable def c979S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c979t⟩
theorem c979t_closed : every (GhostNGram.checkLocal c979M c979S 1) c979t.values = true := by
  decide +kernel
noncomputable def c979 : VerifiedNonhalting4 := ⟨c979M,
  GhostNGram.check_neverHalts c979M c979S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c979t_closed)⟩
noncomputable def c980M : Machine 4 := unpackMachine4 179631597
noncomputable def c980t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3c30f08c3e03c403003f00fd
noncomputable def c980S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c980t⟩
theorem c980t_closed : every (GhostNGram.checkLocal c980M c980S 1) c980t.values = true := by
  decide +kernel
noncomputable def c980 : VerifiedNonhalting4 := ⟨c980M,
  GhostNGram.check_neverHalts c980M c980S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c980t_closed)⟩
noncomputable def c981M : Machine 4 := unpackMachine4 243631597
noncomputable def c981t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c30ff8ffe03f83c230f8cfe03f40f10fc40fc00c03f00ff03fd
noncomputable def c981S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c981t⟩
theorem c981t_closed : every (GhostNGram.checkLocal c981M c981S 1) c981t.values = true := by
  decide +kernel
noncomputable def c981 : VerifiedNonhalting4 := ⟨c981M,
  GhostNGram.check_neverHalts c981M c981S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c981t_closed)⟩
noncomputable def c982M : Machine 4 := unpackMachine4 435631597
noncomputable def c982t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cf3e0f08c3e33f80f103f40fc00c03300ff03fd
noncomputable def c982S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c982t⟩
theorem c982t_closed : every (GhostNGram.checkLocal c982M c982S 1) c982t.values = true := by
  decide +kernel
noncomputable def c982 : VerifiedNonhalting4 := ⟨c982M,
  GhostNGram.check_neverHalts c982M c982S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c982t_closed)⟩
noncomputable def c983M : Machine 4 := unpackMachine4 499631597
noncomputable def c983tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x331ccc43fccff30313fc00fc00c03f0cfc30fc
noncomputable def c983tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f703d0cf733dcfc4ff103c70f10fc403d
noncomputable def c983tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3889) c983tll c983tlr
noncomputable def c983trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f08cc20f0b3c23c080c20ff73fd300b0c2
noncomputable def c983trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f0cffe0f0f3c333f83fe3cf80fec3fb3fe
noncomputable def c983tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c983trl c983trr
noncomputable def c983t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c983tl c983tr
noncomputable def c983S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0x3c0), c983t⟩
theorem c983tll_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tll.values = true := by
  decide +kernel
theorem c983tlr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tlr.values = true := by
  decide +kernel
theorem c983tl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3889) c983tll c983tlr (by decide +kernel) c983tll_closed c983tlr_closed
theorem c983trl_closed : every (GhostNGram.checkLocal c983M c983S 1) c983trl.values = true := by
  decide +kernel
theorem c983trr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983trr.values = true := by
  decide +kernel
theorem c983tr_closed : every (GhostNGram.checkLocal c983M c983S 1) c983tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c983trl c983trr (by decide +kernel) c983trl_closed c983trr_closed
theorem c983t_closed : every (GhostNGram.checkLocal c983M c983S 1) c983t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c983tl c983tr (by decide +kernel) c983tl_closed c983tr_closed
noncomputable def c983 : VerifiedNonhalting4 := ⟨c983M,
  GhostNGram.check_neverHalts c983M c983S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c983t_closed)⟩
noncomputable def c984M : Machine 4 := unpackMachine4 563631597
noncomputable def c984t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0f0cc3e0c083c233f83f103f43fc00c00fc03c43fd
noncomputable def c984S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c984t⟩
theorem c984t_closed : every (GhostNGram.checkLocal c984M c984S 1) c984t.values = true := by
  decide +kernel
noncomputable def c984 : VerifiedNonhalting4 := ⟨c984M,
  GhostNGram.check_neverHalts c984M c984S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c984t_closed)⟩
noncomputable def c985M : Machine 4 := unpackMachine4 627631597
noncomputable def c985t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0c3c33ff8f3e33f80030f080fd0ff43fc00c00fc03c4c3e
noncomputable def c985S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c985t⟩
theorem c985t_closed : every (GhostNGram.checkLocal c985M c985S 1) c985t.values = true := by
  decide +kernel
noncomputable def c985 : VerifiedNonhalting4 := ⟨c985M,
  GhostNGram.check_neverHalts c985M c985S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c985t_closed)⟩
noncomputable def c986M : Machine 4 := unpackMachine4 883631597
noncomputable def c986t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3c230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c986S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c986t⟩
theorem c986t_closed : every (GhostNGram.checkLocal c986M c986S 1) c986t.values = true := by
  decide +kernel
noncomputable def c986 : VerifiedNonhalting4 := ⟨c986M,
  GhostNGram.check_neverHalts c986M c986S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c986t_closed)⟩
noncomputable def c987M : Machine 4 := unpackMachine4 1075631597
noncomputable def c987t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffe0fccc3e0ff43c233f80f10fc40fc00c03f00ff00fd
noncomputable def c987S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c987t⟩
theorem c987t_closed : every (GhostNGram.checkLocal c987M c987S 1) c987t.values = true := by
  decide +kernel
noncomputable def c987 : VerifiedNonhalting4 := ⟨c987M,
  GhostNGram.check_neverHalts c987M c987S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c987t_closed)⟩
noncomputable def c988M : Machine 4 := unpackMachine4 1139631597
noncomputable def c988t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff83f30f08c3e33f83f103f43fc00c00fc03c43fd
noncomputable def c988S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c988t⟩
theorem c988t_closed : every (GhostNGram.checkLocal c988M c988S 1) c988t.values = true := by
  decide +kernel
noncomputable def c988 : VerifiedNonhalting4 := ⟨c988M,
  GhostNGram.check_neverHalts c988M c988S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c988t_closed)⟩
noncomputable def c989M : Machine 4 := unpackMachine4 1203631597
noncomputable def c989t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3c230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c989S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c989t⟩
theorem c989t_closed : every (GhostNGram.checkLocal c989M c989S 1) c989t.values = true := by
  decide +kernel
noncomputable def c989 : VerifiedNonhalting4 := ⟨c989M,
  GhostNGram.check_neverHalts c989M c989S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c989t_closed)⟩
noncomputable def c990M : Machine 4 := unpackMachine4 1267631597
noncomputable def c990t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffe0fcc3c230f8cfe03c40fd00c00fc0ff03fd
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c990t⟩
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 1) c990t.values = true := by
  decide +kernel
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 1341231237
noncomputable def c991t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c3e03c403000300fd
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c991t⟩
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 1) c991t.values = true := by
  decide +kernel
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 1341231277
noncomputable def c992tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f403dc0f40fdc0c40f100c000c00c70f1
noncomputable def c992tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cfc230f80cf33083c230080c2c30b3c2
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c992t⟩
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tl.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 1) c992tr.values = true := by
  decide +kernel
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 1) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 1341231337
noncomputable def c993t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c3e03c403000300fd
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c993t⟩
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 1) c993t.values = true := by
  decide +kernel
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 1341231357
noncomputable def c994tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f403dc0f40fdc0c40f100c000c00c70f1
noncomputable def c994tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cf3f08c3e033c3c2030b0c2330b3c2
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c994t⟩
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tl.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 1) c994tr.values = true := by
  decide +kernel
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 1) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 1341231537
noncomputable def c995t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3cffe033cc3e0ff43c233f83f10ff00f100f003003c03f003f00fd
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c995t⟩
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 1) c995t.values = true := by
  decide +kernel
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 1341231557
noncomputable def c996t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c3e03c403000f00fd
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c996t⟩
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  decide +kernel
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 4285231217
noncomputable def c997t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3033cc3e0cf8f3e03f43c200c033003c403e
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c997t⟩
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  decide +kernel
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 4925231217
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf83fd0f083f100c03f003c40fd
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3c3f3033cffe03f8cfe0ff80f3
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 1) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 1) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 5245231217
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003c3c200c00f103f4c3e
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 1) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 5565231217
noncomputable def c1000t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c003003c3c200c00f103f4c3e
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1000t⟩
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 1) c1000t.values = true := by
  decide +kernel
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 5885231217
noncomputable def c1001t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf30f8033003c0fd00c0c3003c43c2
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1001t⟩
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  decide +kernel
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 6205231217
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf00cccfe3ff800f0f080fd0ff40f100c00f00fc4c3e
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 7741231217
noncomputable def c1003t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cc3e3cf80fd00c033003c43c2
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1003t⟩
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  decide +kernel
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 9021231217
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0f800cf0330830c2cc30803c2003f4c03d00cf40331000c0c031003c73002
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xcc3300), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 2) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 10301231217
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xcf0f08c3e03f403003c4302
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 1) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 11645231217
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3ff8c3e33f83030ff43f103f43f000c00f003c43c2
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 11965231217
noncomputable def c1007t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf3e0c0c3c200c00f103f4c3e
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c1007t⟩
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 1) c1007t.values = true := by
  decide +kernel
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 12605231217
noncomputable def c1008t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33c3cf3ff8f3e33f83330f080fd0ff40f100c00f00fc4c3e
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1008t⟩
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  decide +kernel
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 14141231277
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f403dc0f40fdc0c40f100c0c0c00c70f1
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fcfc230f80ff33083c230080c2c30b3c2
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12290) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12290) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 14141231337
noncomputable def c1010t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc3c230f80f100c000c30300fd
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1010t⟩
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  decide +kernel
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 14141231457
noncomputable def c1011tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x300bc0203f703df0f70fd03c7031f0c4cfc00c0c3cf3f30f1
noncomputable def c1011tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff0ffc0ffc3ff3ff33fbfc230fb3c2f3083c23f0bcfe
noncomputable def c1011t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c1011tl c1011tr
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1011t⟩
theorem c1011tl_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tl.values = true := by
  decide +kernel
theorem c1011tr_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011tr.values = true := by
  decide +kernel
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c1011tl c1011tr (by decide +kernel) c1011tl_closed c1011tr_closed
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 14141231537
noncomputable def c1012tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43fc3ff00fc00c03f030f0cfc
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffcffe03fcc3e03f43fd0f08cfe
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1012t⟩
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tl.values = true := by
  decide +kernel
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 1) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 18045231217
noncomputable def c1013tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfcff8f0030c0f833fe3cffbf0f1003f400f1000c3c0303c3c403c2
noncomputable def c1013tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fffffffffcffc0fff0fffff0ff0cffc00ff0c0fff03f3c3fcf3ff
noncomputable def c1013t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258051) c1013tl c1013tr
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c1013t⟩
theorem c1013tl_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tl.values = true := by
  decide +kernel
theorem c1013tr_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013tr.values = true := by
  decide +kernel
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 2) c1013t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258051) c1013tl c1013tr (by decide +kernel) c1013tl_closed c1013tr_closed
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 18685231217
noncomputable def c1014t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff03fccff30ffc3ef0cfc3f0f08cfdf3f40f100c3c3003f4c3e
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c1014t⟩
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  decide +kernel
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 20541231217
noncomputable def c1015t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fc3ff30f8cfe3ff80fd0ff40f100c03f00fc43c2
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1015t⟩
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  decide +kernel
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 21821231217
noncomputable def c1016t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcc3e33f8ffe03f43fd00c00f10fc43c2
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1016t⟩
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 1) c1016t.values = true := by
  decide +kernel
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 23101231217
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0x30f80ff03f403003c43c2
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 1) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 24765231217
noncomputable def c1018t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe3cf8cfe0f0c3fd0f080f100c033003f4c3e
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c1018t⟩
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 1) c1018t.values = true := by
  decide +kernel
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
noncomputable def c1019M : Machine 4 := unpackMachine4 25405231217
noncomputable def c1019t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffcffe30f8cfe0fcc0fd0ff40f100c03f00fc43c2
noncomputable def c1019S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c1019t⟩
theorem c1019t_closed : every (GhostNGram.checkLocal c1019M c1019S 1) c1019t.values = true := by
  decide +kernel
noncomputable def c1019 : VerifiedNonhalting4 := ⟨c1019M,
  GhostNGram.check_neverHalts c1019M c1019S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1019t_closed)⟩
noncomputable def c1020M : Machine 4 := unpackMachine4 1283639237
noncomputable def c1020t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fd0f083ce03300f100c30300030cf1
noncomputable def c1020S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1020t⟩
theorem c1020t_closed : every (GhostNGram.checkLocal c1020M c1020S 1) c1020t.values = true := by
  decide +kernel
noncomputable def c1020 : VerifiedNonhalting4 := ⟨c1020M,
  GhostNGram.check_neverHalts c1020M c1020S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1020t_closed)⟩
noncomputable def c1021M : Machine 4 := unpackMachine4 1283639277
noncomputable def c1021t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c200383ce03c4cf100c303003300fd
noncomputable def c1021S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1021t⟩
theorem c1021t_closed : every (GhostNGram.checkLocal c1021M c1021S 1) c1021t.values = true := by
  decide +kernel
noncomputable def c1021 : VerifiedNonhalting4 := ⟨c1021M,
  GhostNGram.check_neverHalts c1021M c1021S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1021t_closed)⟩
noncomputable def c1022M : Machine 4 := unpackMachine4 1283639297
noncomputable def c1022t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c20f3800f03c4cf100c303003300fd
noncomputable def c1022S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1022t⟩
theorem c1022t_closed : every (GhostNGram.checkLocal c1022M c1022S 1) c1022t.values = true := by
  decide +kernel
noncomputable def c1022 : VerifiedNonhalting4 := ⟨c1022M,
  GhostNGram.check_neverHalts c1022M c1022S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1022t_closed)⟩
noncomputable def c1023M : Machine 4 := unpackMachine4 1283639337
noncomputable def c1023tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3330cccfc300ccc333303cc0c3000c30300cc30f0
noncomputable def c1023tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x333cfcf0f38c0f3c3c0fd0ff4cf1cf300f13fc43c2
noncomputable def c1023t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 972) c1023tl c1023tr
noncomputable def c1023S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c1023t⟩
theorem c1023tl_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tl.values = true := by
  decide +kernel
theorem c1023tr_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023tr.values = true := by
  decide +kernel
theorem c1023t_closed : every (GhostNGram.checkLocal c1023M c1023S 1) c1023t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 972) c1023tl c1023tr (by decide +kernel) c1023tl_closed c1023tr_closed
noncomputable def c1023 : VerifiedNonhalting4 := ⟨c1023M,
  GhostNGram.check_neverHalts c1023M c1023S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1023t_closed)⟩
noncomputable def c1024M : Machine 4 := unpackMachine4 1283639377
noncomputable def c1024t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3020f083ce03c4cf100c303003300fd
noncomputable def c1024S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1024t⟩
theorem c1024t_closed : every (GhostNGram.checkLocal c1024M c1024S 1) c1024t.values = true := by
  decide +kernel
noncomputable def c1024 : VerifiedNonhalting4 := ⟨c1024M,
  GhostNGram.check_neverHalts c1024M c1024S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1024t_closed)⟩
noncomputable def c1025M : Machine 4 := unpackMachine4 1283639437
noncomputable def c1025tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f70fdc3c4cf1f3c40fcc3f3c3000c303030f00f1
noncomputable def c1025tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03f3ce3f3bfce3f0bfc2f3f43c2cf083ce
noncomputable def c1025t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c1025tl c1025tr
noncomputable def c1025S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1025t⟩
theorem c1025tl_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tl.values = true := by
  decide +kernel
theorem c1025tr_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025tr.values = true := by
  decide +kernel
theorem c1025t_closed : every (GhostNGram.checkLocal c1025M c1025S 1) c1025t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c1025tl c1025tr (by decide +kernel) c1025tl_closed c1025tr_closed
noncomputable def c1025 : VerifiedNonhalting4 := ⟨c1025M,
  GhostNGram.check_neverHalts c1025M c1025S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1025t_closed)⟩
noncomputable def c1026M : Machine 4 := unpackMachine4 1283639477
noncomputable def c1026t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3c230383ce03c4cf100c303003f00fd
noncomputable def c1026S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1026t⟩
theorem c1026t_closed : every (GhostNGram.checkLocal c1026M c1026S 1) c1026t.values = true := by
  decide +kernel
noncomputable def c1026 : VerifiedNonhalting4 := ⟨c1026M,
  GhostNGram.check_neverHalts c1026M c1026S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1026t_closed)⟩
noncomputable def c1027M : Machine 4 := unpackMachine4 1283639497
noncomputable def c1027t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f43c20f380f100c303003f0cf1
noncomputable def c1027S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1027t⟩
theorem c1027t_closed : every (GhostNGram.checkLocal c1027M c1027S 1) c1027t.values = true := by
  decide +kernel
noncomputable def c1027 : VerifiedNonhalting4 := ⟨c1027M,
  GhostNGram.check_neverHalts c1027M c1027S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1027t_closed)⟩
noncomputable def c1028M : Machine 4 := unpackMachine4 1283639537
noncomputable def c1028tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcff00fcc3f03fc0fc0ff000c303033c303c
noncomputable def c1028tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfcf0f38c0f333c3fd33c43f103f43c2
noncomputable def c1028t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1028tl c1028tr
noncomputable def c1028S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1028t⟩
theorem c1028tl_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tl.values = true := by
  decide +kernel
theorem c1028tr_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028tr.values = true := by
  decide +kernel
theorem c1028t_closed : every (GhostNGram.checkLocal c1028M c1028S 1) c1028t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1028tl c1028tr (by decide +kernel) c1028tl_closed c1028tr_closed
noncomputable def c1028 : VerifiedNonhalting4 := ⟨c1028M,
  GhostNGram.check_neverHalts c1028M c1028S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1028t_closed)⟩
noncomputable def c1029M : Machine 4 := unpackMachine4 1283639557
noncomputable def c1029tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf10ff33fc03c40fc00c3030c0f30fc
noncomputable def c1029tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f3cc0f333c3c23fc40fd0ff43ce
noncomputable def c1029t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c1029tl c1029tr
noncomputable def c1029S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1029t⟩
theorem c1029tl_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tl.values = true := by
  decide +kernel
theorem c1029tr_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029tr.values = true := by
  decide +kernel
theorem c1029t_closed : every (GhostNGram.checkLocal c1029M c1029S 1) c1029t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c1029tl c1029tr (by decide +kernel) c1029tl_closed c1029tr_closed
noncomputable def c1029 : VerifiedNonhalting4 := ⟨c1029M,
  GhostNGram.check_neverHalts c1029M c1029S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1029t_closed)⟩
noncomputable def c1030M : Machine 4 := unpackMachine4 1283639577
noncomputable def c1030t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03f43c20f380f100c303003f0cf1
noncomputable def c1030S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1030t⟩
theorem c1030t_closed : every (GhostNGram.checkLocal c1030M c1030S 1) c1030t.values = true := by
  decide +kernel
noncomputable def c1030 : VerifiedNonhalting4 := ⟨c1030M,
  GhostNGram.check_neverHalts c1030M c1030S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1030t_closed)⟩
noncomputable def c1031M : Machine 4 := unpackMachine4 1286839217
noncomputable def c1031t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303c3c20f38cf100c303003c40fd
noncomputable def c1031S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1031t⟩
theorem c1031t_closed : every (GhostNGram.checkLocal c1031M c1031S 1) c1031t.values = true := by
  decide +kernel
noncomputable def c1031 : VerifiedNonhalting4 := ⟨c1031M,
  GhostNGram.check_neverHalts c1031M c1031S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1031t_closed)⟩
noncomputable def c1032M : Machine 4 := unpackMachine4 1354039217
noncomputable def c1032t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0f38c0300380c20f080ce03f4cf100f403100c303003c4002
noncomputable def c1032S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1032t⟩
theorem c1032t_closed : every (GhostNGram.checkLocal c1032M c1032S 1) c1032t.values = true := by
  decide +kernel
noncomputable def c1032 : VerifiedNonhalting4 := ⟨c1032M,
  GhostNGram.check_neverHalts c1032M c1032S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1032t_closed)⟩
noncomputable def c1033M : Machine 4 := unpackMachine4 1418039217
noncomputable def c1033tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f400200f703d03f40f1c3c403100c3030c0c4cf1
noncomputable def c1033tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303c0ce0f3b3cecf08fc2c308cc20f0800e
noncomputable def c1033t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1033tl c1033tr
noncomputable def c1033S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1033t⟩
theorem c1033tl_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tl.values = true := by
  decide +kernel
theorem c1033tr_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033tr.values = true := by
  decide +kernel
theorem c1033t_closed : every (GhostNGram.checkLocal c1033M c1033S 1) c1033t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1033tl c1033tr (by decide +kernel) c1033tl_closed c1033tr_closed
noncomputable def c1033 : VerifiedNonhalting4 := ⟨c1033M,
  GhostNGram.check_neverHalts c1033M c1033S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1033t_closed)⟩
noncomputable def c1034M : Machine 4 := unpackMachine4 1482039217
noncomputable def c1034tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2c00803d03f70fd03c70f100c303000c4cf1
noncomputable def c1034tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c3cecf38c033f0800ec3083c2cf080ce
noncomputable def c1034t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c1034tl c1034tr
noncomputable def c1034S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1034t⟩
theorem c1034tl_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tl.values = true := by
  decide +kernel
theorem c1034tr_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034tr.values = true := by
  decide +kernel
theorem c1034t_closed : every (GhostNGram.checkLocal c1034M c1034S 1) c1034t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c1034tl c1034tr (by decide +kernel) c1034tl_closed c1034tr_closed
noncomputable def c1034 : VerifiedNonhalting4 := ⟨c1034M,
  GhostNGram.check_neverHalts c1034M c1034S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1034t_closed)⟩
noncomputable def c1035M : Machine 4 := unpackMachine4 1546039217
noncomputable def c1035tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x2030803d03f70fd03c70f100c303000c4cf1
noncomputable def c1035tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc03303f3ce000f00300380ce0f0b3c23f083ce
noncomputable def c1035t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1035tl c1035tr
noncomputable def c1035S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1035t⟩
theorem c1035tl_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tl.values = true := by
  decide +kernel
theorem c1035tr_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035tr.values = true := by
  decide +kernel
theorem c1035t_closed : every (GhostNGram.checkLocal c1035M c1035S 1) c1035t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1035tl c1035tr (by decide +kernel) c1035tl_closed c1035tr_closed
noncomputable def c1035 : VerifiedNonhalting4 := ⟨c1035M,
  GhostNGram.check_neverHalts c1035M c1035S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1035t_closed)⟩
noncomputable def c1036M : Machine 4 := unpackMachine4 1738039217
noncomputable def c1036t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0f38c0300380c20f080ce03f4cf100f403100c303003c4002
noncomputable def c1036S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1036t⟩
theorem c1036t_closed : every (GhostNGram.checkLocal c1036M c1036S 1) c1036t.values = true := by
  decide +kernel
noncomputable def c1036 : VerifiedNonhalting4 := ⟨c1036M,
  GhostNGram.check_neverHalts c1036M c1036S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1036t_closed)⟩
noncomputable def c1037M : Machine 4 := unpackMachine4 1802039217
noncomputable def c1037t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0f38c0300380c20f080ce03f4cf100f403100c303003c4002
noncomputable def c1037S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1037t⟩
theorem c1037t_closed : every (GhostNGram.checkLocal c1037M c1037S 1) c1037t.values = true := by
  decide +kernel
noncomputable def c1037 : VerifiedNonhalting4 := ⟨c1037M,
  GhostNGram.check_neverHalts c1037M c1037S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1037t_closed)⟩
noncomputable def c1038M : Machine 4 := unpackMachine4 1866039217
noncomputable def c1038t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303cc03003c0ce0f0800e0f3800200f40fd03c4030c0c003133c40c2
noncomputable def c1038S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1038t⟩
theorem c1038t_closed : every (GhostNGram.checkLocal c1038M c1038S 1) c1038t.values = true := by
  decide +kernel
noncomputable def c1038 : VerifiedNonhalting4 := ⟨c1038M,
  GhostNGram.check_neverHalts c1038M c1038S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1038t_closed)⟩
noncomputable def c1039M : Machine 4 := unpackMachine4 1994039217
noncomputable def c1039tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc2f3f4002c3f403d03f4cfd33c40f1c3c7c3000c303000c7cf1
noncomputable def c1039tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x303fc0fff3b3ce3f38c33c33800e0338fc20f0b3c2ff083ce
noncomputable def c1039t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1039tl c1039tr
noncomputable def c1039S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1039t⟩
theorem c1039tl_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tl.values = true := by
  decide +kernel
theorem c1039tr_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039tr.values = true := by
  decide +kernel
theorem c1039t_closed : every (GhostNGram.checkLocal c1039M c1039S 1) c1039t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1039tl c1039tr (by decide +kernel) c1039tl_closed c1039tr_closed
noncomputable def c1039 : VerifiedNonhalting4 := ⟨c1039M,
  GhostNGram.check_neverHalts c1039M c1039S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1039t_closed)⟩
noncomputable def c1040M : Machine 4 := unpackMachine4 2058039217
noncomputable def c1040tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x80c200f40fdc3f40f1c3c403100c3030f0c4cf1
noncomputable def c1040tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33303ccce0f3b3ce003b00e0f0b3c23f080ce
noncomputable def c1040t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1040tl c1040tr
noncomputable def c1040S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c1040t⟩
theorem c1040tl_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tl.values = true := by
  decide +kernel
theorem c1040tr_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040tr.values = true := by
  decide +kernel
theorem c1040t_closed : every (GhostNGram.checkLocal c1040M c1040S 1) c1040t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1040tl c1040tr (by decide +kernel) c1040tl_closed c1040tr_closed
noncomputable def c1040 : VerifiedNonhalting4 := ⟨c1040M,
  GhostNGram.check_neverHalts c1040M c1040S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1040t_closed)⟩
noncomputable def c1041M : Machine 4 := unpackMachine4 2122039217
noncomputable def c1041tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc2000bc0203f403dc0f70fd33c40f1c3c403100c3030c0c7cf1
noncomputable def c1041tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0fff38c33cf3b0ce0f38fce0038fc2ff083c2330bcc2cf080ce
noncomputable def c1041t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c1041tl c1041tr
noncomputable def c1041S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1041t⟩
theorem c1041tl_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tl.values = true := by
  decide +kernel
theorem c1041tr_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041tr.values = true := by
  decide +kernel
theorem c1041t_closed : every (GhostNGram.checkLocal c1041M c1041S 1) c1041t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c1041tl c1041tr (by decide +kernel) c1041tl_closed c1041tr_closed
noncomputable def c1041 : VerifiedNonhalting4 := ⟨c1041M,
  GhostNGram.check_neverHalts c1041M c1041S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1041t_closed)⟩
noncomputable def c1042M : Machine 4 := unpackMachine4 2186039217
noncomputable def c1042tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc2c30b0fd00f40fd000b0f133c403100c303003c7cf1
noncomputable def c1042tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c33303ffcecf38fce30cc0cec33bfc2cf08fc200383ce
noncomputable def c1042t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c1042tl c1042tr
noncomputable def c1042S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1042t⟩
theorem c1042tl_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tl.values = true := by
  decide +kernel
theorem c1042tr_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042tr.values = true := by
  decide +kernel
theorem c1042t_closed : every (GhostNGram.checkLocal c1042M c1042S 1) c1042t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c1042tl c1042tr (by decide +kernel) c1042tl_closed c1042tr_closed
noncomputable def c1042 : VerifiedNonhalting4 := ⟨c1042M,
  GhostNGram.check_neverHalts c1042M c1042S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1042t_closed)⟩
noncomputable def c1043M : Machine 4 := unpackMachine4 2378039217
noncomputable def c1043t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0f38c3300380c20f080ce03f4cf100f403100c303003c4002
noncomputable def c1043S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1043t⟩
theorem c1043t_closed : every (GhostNGram.checkLocal c1043M c1043S 1) c1043t.values = true := by
  decide +kernel
noncomputable def c1043 : VerifiedNonhalting4 := ⟨c1043M,
  GhostNGram.check_neverHalts c1043M c1043S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1043t_closed)⟩
noncomputable def c1044M : Machine 4 := unpackMachine4 2442039217
noncomputable def c1044t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0f0f38c3300380c20f080ce03f4cf100f403100c303003c4002
noncomputable def c1044S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1044t⟩
theorem c1044t_closed : every (GhostNGram.checkLocal c1044M c1044S 1) c1044t.values = true := by
  decide +kernel
noncomputable def c1044 : VerifiedNonhalting4 := ⟨c1044M,
  GhostNGram.check_neverHalts c1044M c1044S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1044t_closed)⟩
noncomputable def c1045M : Machine 4 := unpackMachine4 1293239237
noncomputable def c1045t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c20f38c0f03c4cf100c303000300fd
noncomputable def c1045S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1045t⟩
theorem c1045t_closed : every (GhostNGram.checkLocal c1045M c1045S 1) c1045t.values = true := by
  decide +kernel
noncomputable def c1045 : VerifiedNonhalting4 := ⟨c1045M,
  GhostNGram.check_neverHalts c1045M c1045S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1045t_closed)⟩
noncomputable def c1046M : Machine 4 := unpackMachine4 1293239337
noncomputable def c1046t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c20f38c0f03c4cf100c303000300fd
noncomputable def c1046S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1046t⟩
theorem c1046t_closed : every (GhostNGram.checkLocal c1046M c1046S 1) c1046t.values = true := by
  decide +kernel
noncomputable def c1046 : VerifiedNonhalting4 := ⟨c1046M,
  GhostNGram.check_neverHalts c1046M c1046S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1046t_closed)⟩
noncomputable def c1047M : Machine 4 := unpackMachine4 1293239437
noncomputable def c1047t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0f033c0fd0f083ce00f00f100c303030c0cf1
noncomputable def c1047S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1047t⟩
theorem c1047t_closed : every (GhostNGram.checkLocal c1047M c1047S 1) c1047t.values = true := by
  decide +kernel
noncomputable def c1047 : VerifiedNonhalting4 := ⟨c1047M,
  GhostNGram.check_neverHalts c1047M c1047S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1047t_closed)⟩
noncomputable def c1048M : Machine 4 := unpackMachine4 1293239457
noncomputable def c1048t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0f033c3ce0f080ce003c0f133c403c00c303030c40fd
noncomputable def c1048S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1048t⟩
theorem c1048t_closed : every (GhostNGram.checkLocal c1048M c1048S 1) c1048t.values = true := by
  decide +kernel
noncomputable def c1048 : VerifiedNonhalting4 := ⟨c1048M,
  GhostNGram.check_neverHalts c1048M c1048S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1048t_closed)⟩
noncomputable def c1049M : Machine 4 := unpackMachine4 1293239537
noncomputable def c1049tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff33fcc0f00fcc3f03f03fc00f000c303033c003c
noncomputable def c1049tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf3f3cc0f033cccf0ff43c233c43f103f43ce
noncomputable def c1049t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c1049tl c1049tr
noncomputable def c1049S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c1049t⟩
theorem c1049tl_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tl.values = true := by
  decide +kernel
theorem c1049tr_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049tr.values = true := by
  decide +kernel
theorem c1049t_closed : every (GhostNGram.checkLocal c1049M c1049S 1) c1049t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c1049tl c1049tr (by decide +kernel) c1049tl_closed c1049tr_closed
noncomputable def c1049 : VerifiedNonhalting4 := ⟨c1049M,
  GhostNGram.check_neverHalts c1049M c1049S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1049t_closed)⟩
noncomputable def c1050M : Machine 4 := unpackMachine4 1293239557
noncomputable def c1050t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33c3c20f38c0f03c4cf100c303000f00fd
noncomputable def c1050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c1050t⟩
theorem c1050t_closed : every (GhostNGram.checkLocal c1050M c1050S 1) c1050t.values = true := by
  decide +kernel
noncomputable def c1050 : VerifiedNonhalting4 := ⟨c1050M,
  GhostNGram.check_neverHalts c1050M c1050S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1050t_closed)⟩
noncomputable def c1051M : Machine 4 := unpackMachine4 1299639217
noncomputable def c1051t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfc3c0fce0c03c03c2003f40cfd00f380cf1003c430f130fc00030300c00f3033fc03ff1
noncomputable def c1051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 2 3 2 0xc0), c1051t⟩
theorem c1051t_closed : every (GhostNGram.checkLocal c1051M c1051S 2) c1051t.values = true := by
  decide +kernel
noncomputable def c1051 : VerifiedNonhalting4 := ⟨c1051M,
  GhostNGram.check_neverHalts c1051M c1051S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1051t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part186
