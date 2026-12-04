import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part178
noncomputable def c3050M : Machine 4 := unpackMachine4 11308957437
noncomputable def c3050tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fff3fffc03ff0f3fcfcff03ffcfc3f030fc3c3f0f03c000c3f030fc0f033fc
noncomputable def c3050tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cf3ff3cffcfcc33f33cfcc33cfffcf83f3e3fcf8303e3c3f7f0fd03cf8f033
noncomputable def c3050t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3050tl c3050tr
noncomputable def c3050S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3050t⟩
theorem c3050tl_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050tl.values = true := by
  decide +kernel
theorem c3050tr_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050tr.values = true := by
  decide +kernel
theorem c3050t_closed : every (GhostNGram.checkLocal c3050M c3050S 2) c3050t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3050tl c3050tr (by decide +kernel) c3050tl_closed c3050tr_closed
noncomputable def c3050 : VerifiedNonhalting4 := ⟨c3050M,
  GhostNGram.check_neverHalts c3050M c3050S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3050t_closed)⟩
noncomputable def c3051M : Machine 4 := unpackMachine4 16428957437
noncomputable def c3051t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfffffffc33f3f4c3e0fffcfc03c7c3c00c3c3033f0cfd
noncomputable def c3051S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3051t⟩
theorem c3051t_closed : every (GhostNGram.checkLocal c3051M c3051S 1) c3051t.values = true := by
  decide +kernel
noncomputable def c3051 : VerifiedNonhalting4 := ⟨c3051M,
  GhostNGram.check_neverHalts c3051M c3051S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3051t_closed)⟩
noncomputable def c3052M : Machine 4 := unpackMachine4 24108957437
noncomputable def c3052t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc303e03ff8f0330c3f000f1000c3f0303c0f0f0fd
noncomputable def c3052S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3052t⟩
theorem c3052t_closed : every (GhostNGram.checkLocal c3052M c3052S 2) c3052t.values = true := by
  decide +kernel
noncomputable def c3052 : VerifiedNonhalting4 := ⟨c3052M,
  GhostNGram.check_neverHalts c3052M c3052S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3052t_closed)⟩
noncomputable def c3053M : Machine 4 := unpackMachine4 1069461457
noncomputable def c3053tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3703103c70f133f3cfc00c0cf0f3c0031
noncomputable def c3053tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ccc0230fb033cf34fcd03370cd0f37fcd
noncomputable def c3053t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c3053tl c3053tr
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3053t⟩
theorem c3053tl_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053tl.values = true := by
  decide +kernel
theorem c3053tr_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053tr.values = true := by
  decide +kernel
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c3053tl c3053tr (by decide +kernel) c3053tl_closed c3053tr_closed
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 1070269457
noncomputable def c3054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc33f0cfc0dc008c3ef3f00f100c00fc33f0c0d
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3054t⟩
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 1) c3054t.values = true := by
  decide +kernel
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 1071869457
noncomputable def c3055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73fc3ff3ffc33f3cfc00c00fcc3f03fc
noncomputable def c3055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccc33f0cccf3c0cb03ef034ccdf334c3e
noncomputable def c3055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c3055tl c3055tr
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3055t⟩
theorem c3055tl_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055tl.values = true := by
  decide +kernel
theorem c3055tr_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055tr.values = true := by
  decide +kernel
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c3055tl c3055tr (by decide +kernel) c3055tl_closed c3055tr_closed
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 4908837457
noncomputable def c3056tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0df037cfc03c70f103f30fc00c0cf0f3c0cfc
noncomputable def c3056tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc33cc33f0cc0cf00f8c3ecf34fcdff37033
noncomputable def c3056t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3056tl c3056tr
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3056t⟩
theorem c3056tl_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tl.values = true := by
  decide +kernel
theorem c3056tr_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056tr.values = true := by
  decide +kernel
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3056tl c3056tr (by decide +kernel) c3056tl_closed c3056tr_closed
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 8748837457
noncomputable def c3057tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc0cf0f3c0ff00cc0f3000c0c30f0c3f30
noncomputable def c3057tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ccdfc340cd33340f1f3f0ffcfff3c0d
noncomputable def c3057tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c3057tll c3057tlr
noncomputable def c3057trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf333fccf0f33cfb0333f37fcd30fbc33
noncomputable def c3057trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cf033f0cf0f3c30fffcc00fc03f30f
noncomputable def c3057tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13299) c3057trl c3057trr
noncomputable def c3057t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3057tl c3057tr
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3057t⟩
theorem c3057tll_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tll.values = true := by
  decide +kernel
theorem c3057tlr_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tlr.values = true := by
  decide +kernel
theorem c3057tl_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c3057tll c3057tlr (by decide +kernel) c3057tll_closed c3057tlr_closed
theorem c3057trl_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057trl.values = true := by
  decide +kernel
theorem c3057trr_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057trr.values = true := by
  decide +kernel
theorem c3057tr_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13299) c3057trl c3057trr (by decide +kernel) c3057trl_closed c3057trr_closed
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3057tl c3057tr (by decide +kernel) c3057tl_closed c3057tr_closed
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 16428837457
noncomputable def c3058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d03c70f13034cfc00c0cf0f3c3cfc
noncomputable def c3058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303fcc3ecf34fcdff37033
noncomputable def c3058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3058tl c3058tr
noncomputable def c3058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3058t⟩
theorem c3058tl_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tl.values = true := by
  decide +kernel
theorem c3058tr_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tr.values = true := by
  decide +kernel
theorem c3058t_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3058tl c3058tr (by decide +kernel) c3058tl_closed c3058tr_closed
noncomputable def c3058 : VerifiedNonhalting4 := ⟨c3058M,
  GhostNGram.check_neverHalts c3058M c3058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3058t_closed)⟩
noncomputable def c3059M : Machine 4 := unpackMachine4 17708837457
noncomputable def c3059tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0340f1c3c4cfc00c0cf0f3c3cfc
noncomputable def c3059tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3ffc3303fcc3ecf34fcdff37033
noncomputable def c3059t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c3059tl c3059tr
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3059t⟩
theorem c3059tl_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tl.values = true := by
  decide +kernel
theorem c3059tr_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059tr.values = true := by
  decide +kernel
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c3059tl c3059tr (by decide +kernel) c3059tl_closed c3059tr_closed
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 1069973457
noncomputable def c3060t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc33f0340f13037c0230c4cfcf3f0c3c00c003cf0f3c31
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3060t⟩
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060t.values = true := by
  decide +kernel
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 1070613457
noncomputable def c3061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7f3c33f3cfcf0f033c00c3c3030f0f3c
noncomputable def c3061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0c8c3ef0f8ccd33c7cf1f037ccd
noncomputable def c3061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3061tl c3061tr
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3061t⟩
theorem c3061tl_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tl.values = true := by
  decide +kernel
theorem c3061tr_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tr.values = true := by
  decide +kernel
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3061tl c3061tr (by decide +kernel) c3061tl_closed c3061tr_closed
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
noncomputable def c3062M : Machine 4 := unpackMachine4 1071573457
noncomputable def c3062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c31fcf0cfcf3f033c00c0c3cf0f0f3c
noncomputable def c3062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f0c8c3ef0f8ccd33c7cf1f037ccd
noncomputable def c3062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3062tl c3062tr
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3062t⟩
theorem c3062tl_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tl.values = true := by
  decide +kernel
theorem c3062tr_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tr.values = true := by
  decide +kernel
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3062tl c3062tr (by decide +kernel) c3062tl_closed c3062tr_closed
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 1070621457
noncomputable def c3063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d0c3400d00c40f13037ff033f3f3000c3c30f3c0ffc
noncomputable def c3063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cf3ffcfc3330f8f3efccffcd30cbccdfc34ccd3f34f32
noncomputable def c3063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3853) c3063tl c3063tr
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3063t⟩
theorem c3063tl_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063tl.values = true := by
  decide +kernel
theorem c3063tr_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063tr.values = true := by
  decide +kernel
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3853) c3063tl c3063tr (by decide +kernel) c3063tl_closed c3063tr_closed
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 15148877457
noncomputable def c3064tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33f0033c03cf03f3c030f0000c0f030fc0c0f0f0
noncomputable def c3064tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c03400f100fc7fff0fcfc03ff03ffc030fc
noncomputable def c3064tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62448) c3064tll c3064tlr
noncomputable def c3064trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfe3ff34303e0c3f80fcd3c33403cd0cf343fcd
noncomputable def c3064trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fcfc0f3f0fcfc033f03ccc303f3c0fc333f
noncomputable def c3064tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61491) c3064trl c3064trr
noncomputable def c3064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c3064tl c3064tr
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3064t⟩
theorem c3064tll_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064tll.values = true := by
  decide +kernel
theorem c3064tlr_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064tlr.values = true := by
  decide +kernel
theorem c3064tl_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62448) c3064tll c3064tlr (by decide +kernel) c3064tll_closed c3064tlr_closed
theorem c3064trl_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064trl.values = true := by
  decide +kernel
theorem c3064trr_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064trr.values = true := by
  decide +kernel
theorem c3064tr_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61491) c3064trl c3064trr (by decide +kernel) c3064trl_closed c3064trr_closed
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 2) c3064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c3064tl c3064tr (by decide +kernel) c3064tl_closed c3064tr_closed
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 24108877457
noncomputable def c3065t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30fc0fef0cfc0d00c0cfc03c4c3e
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 2 2 2 0x30), c3065t⟩
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065t.values = true := by
  decide +kernel
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 1069533457
noncomputable def c3066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf133f3cfcf0c7cf000c3c3033c3c3c
noncomputable def c3066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c33f008c3ec0ccffd33f7cfd0ff7ffd
noncomputable def c3066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c3066tl c3066tr
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3066t⟩
theorem c3066tl_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tl.values = true := by
  decide +kernel
theorem c3066tr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tr.values = true := by
  decide +kernel
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c3066tl c3066tr (by decide +kernel) c3066tl_closed c3066tr_closed
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 1069541457
noncomputable def c3067tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4cfc00c0cf0f3c3cfc
noncomputable def c3067tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccc3ec0cfffdf3f43fd3ff7c02
noncomputable def c3067t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3067tl c3067tr
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3067t⟩
theorem c3067tl_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tl.values = true := by
  decide +kernel
theorem c3067tr_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067tr.values = true := by
  decide +kernel
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3067tl c3067tr (by decide +kernel) c3067tl_closed c3067tr_closed
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 3628941457
noncomputable def c3068tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb192db77b52c640caded7719032b7b5016a00032740002db7695000176dda563ba8000c9d0000dbb4a040000003281000195b4a04b1d8007ac4000000006000028007aa4dc76001eb10000032b695
noncomputable def c3068tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x162dbbf7263b8b6efdc9016395bf724058800fdc98ee2003f7263b8e56fdc92c76dbb6f1771de56dbc5000adbb6f14002e56dbc52c6576dded77195db77b52c7795b6f1771db6edbc5
noncomputable def c3068tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3786330044341) c3068tll c3068tlr
noncomputable def c3068trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0xb1d80008be000ab6de2d8002ddb78b6000a0001238058ddb76ed8ee376ddbb4002832b8b60162b6ddbb4058832b6ed8ee20cadbb4b1900007e52c76006575771d80195d5dc640001f963b8adb76ed
noncomputable def c3068trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x162dbb657e3b8b6ed95f016395b657c058801992f8ee200664be3b8e56d95f01520000e0cb1dddb78bedc7776de2f8b1dadb78be2c760cae2fb71d832b8bedc76b6de2fa3b88000383
noncomputable def c3068tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3787490068670) c3068trl c3068trr
noncomputable def c3068t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 671192533) c3068tl c3068tr
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x66edbadb76ddb95b41958000), (unpackWindows 6 3 5 0x371d963b8ee202c40028000), c3068t⟩
theorem c3068tll_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tll.values = true := by
  decide +kernel
theorem c3068tlr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tlr.values = true := by
  decide +kernel
theorem c3068tl_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3786330044341) c3068tll c3068tlr (by decide +kernel) c3068tll_closed c3068tlr_closed
theorem c3068trl_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068trl.values = true := by
  decide +kernel
theorem c3068trr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068trr.values = true := by
  decide +kernel
theorem c3068tr_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3787490068670) c3068trl c3068trr (by decide +kernel) c3068trl_closed c3068trr_closed
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 2) c3068t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 671192533) c3068tl c3068tr (by decide +kernel) c3068tl_closed c3068tr_closed
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 8748941457
noncomputable def c3069tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x356d281000155b4a06f3b82b09bc000a0ac26f0b3b82b09bc0000000ca04002adb09bc2ceeb6c26f0b3b80079bc0000000060000280079a4bcee001e6f2f3badb09bc
noncomputable def c3069tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x2ceed5b5736f3bb56d5cd01660056f067798015bc1000ad5b5736779b56dbc1016755b6f067798000a9d00000aada540598000a9d0166d5b6f06779d56dbc1
noncomputable def c3069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 47888021) c3069tll c3069tlr
noncomputable def c3069trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xb3badab7b6bceeb6aded8002800048e01660aadb7677982ab6dd000ab6adedaf3b80155cd0166b6adb7400280155cd2cef55b5736f3bd56d5cd2cee0055736779adab6dd
noncomputable def c3069trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15e00560be777801582f9dded5b60bc057d56d82f9ddf55b60bc05480003839dde0000e0cb3b80007d62cee0aadedaf3b82ab7b6bcee0001f58057b56d82f
noncomputable def c3069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 673888182) c3069trl c3069trr
noncomputable def c3069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 760665549) c3069tl c3069tr
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xad56d6ada0aad6d58000), (unpackWindows 6 3 5 0x2f3b96779de602cc0028000), c3069t⟩
theorem c3069tll_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tll.values = true := by
  decide +kernel
theorem c3069tlr_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tlr.values = true := by
  decide +kernel
theorem c3069tl_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 47888021) c3069tll c3069tlr (by decide +kernel) c3069tll_closed c3069tlr_closed
theorem c3069trl_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069trl.values = true := by
  decide +kernel
theorem c3069trr_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069trr.values = true := by
  decide +kernel
theorem c3069tr_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 673888182) c3069trl c3069trr (by decide +kernel) c3069trl_closed c3069trr_closed
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 760665549) c3069tl c3069tr (by decide +kernel) c3069tl_closed c3069tr_closed
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 16428941457
noncomputable def c3070tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff4f3fd3c3f7f0fd00ff4f03dfc0f400f1000c030fc03fc430fd
noncomputable def c3070tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c0ccf0ffffff4303e03ff43ffd3fff433fe
noncomputable def c3070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c3070tl c3070tr
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3070t⟩
theorem c3070tl_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tl.values = true := by
  decide +kernel
theorem c3070tr_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tr.values = true := by
  decide +kernel
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c3070tl c3070tr (by decide +kernel) c3070tl_closed c3070tr_closed
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 17708941457
noncomputable def c3071tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x573569501660002e7400066ad28100000bada540002f356958be2001e6f000000032810000000060000280079a42be2001e6f00005d6d281
noncomputable def c3071tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1f17af35cc5015f5cd731405782ebcc57c5e0baf314057af35cc5000b9ae6af4af8e6b9abd000b75e6af4af8dd79abd8be375e6af62f8e6b9abd
noncomputable def c3071tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2137148885917) c3071tll c3071tlr
noncomputable def c3071trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xaf882eb7e68be20badf98002d7357b62be20001f7a2f880007de000a000123800282eb7b6000a005d734af880175cd8be2005d734002af357b6
noncomputable def c3071trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x57e6b98d77c5f9ae635df1780178af015f75e635df17dd798d701520000e0df1780003838be2bcd5f98af8d7357e68be35cd5f9805780178af
noncomputable def c3071tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 753950480358) c3071trl c3071trr
noncomputable def c3071t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2136703458501) c3071tl c3071tr
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19ae6ebc8017ae6abcd41758000), (unpackWindows 6 3 5 0x22f895f17c5e02bc0028000), c3071t⟩
theorem c3071tll_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tll.values = true := by
  decide +kernel
theorem c3071tlr_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tlr.values = true := by
  decide +kernel
theorem c3071tl_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2137148885917) c3071tll c3071tlr (by decide +kernel) c3071tll_closed c3071tlr_closed
theorem c3071trl_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071trl.values = true := by
  decide +kernel
theorem c3071trr_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071trr.values = true := by
  decide +kernel
theorem c3071tr_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 753950480358) c3071trl c3071trr (by decide +kernel) c3071trl_closed c3071trr_closed
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2136703458501) c3071tl c3071tr (by decide +kernel) c3071tl_closed c3071tr_closed
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 6188949457
noncomputable def c3072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcff733fd30fc403f1c0fc4f03d003c430fccc3f300f0000c000f03c3c300f1
noncomputable def c3072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cfccf3cf00f3c0cf000f3033ccffe000cc0ffe0c3fb30fec3ffbc033
noncomputable def c3072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c3072tl c3072tr
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3072t⟩
theorem c3072tl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tl.values = true := by
  decide +kernel
theorem c3072tr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tr.values = true := by
  decide +kernel
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c3072tl c3072tr (by decide +kernel) c3072tl_closed c3072tr_closed
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
noncomputable def c3073M : Machine 4 := unpackMachine4 12588949457
noncomputable def c3073t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc0ff03fc3333f8033003c3f1f0f4cfc00c00f003c4c3e
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3073t⟩
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 1) c3073t.values = true := by
  decide +kernel
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 25388949457
noncomputable def c3074tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbc3d30f80f100c03f033f03f1
noncomputable def c3074tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccfff0cc3f3f0ffcff
noncomputable def c3074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c3074tl c3074tr
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3074t⟩
theorem c3074tl_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tl.values = true := by
  decide +kernel
theorem c3074tr_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074tr.values = true := by
  decide +kernel
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 1) c3074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c3074tl c3074tr (by decide +kernel) c3074tl_closed c3074tr_closed
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 3628957457
noncomputable def c3075tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc03df00f43ffc003c40ff100ff033fc000c00ff00c3f00ffc
noncomputable def c3075tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fd03ff4c3fdf0ff433fd0c3f4f0fd003f4c0fdf03f403fd
noncomputable def c3075tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61501) c3075tll c3075tlr
noncomputable def c3075trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f30cfccf0330c3ccf0f30c0f833fef3ff43ffd3fff43ffe
noncomputable def c3075trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3fcf3ff3c33cf3cf3c0fcf0c33cf0cf03fcc3ff33ffcc03cf
noncomputable def c3075tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c3075trl c3075trr
noncomputable def c3075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c3075tl c3075tr
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3075t⟩
theorem c3075tll_closed : every (GhostNGram.checkLocal c3075M c3075S 2) c3075tll.values = true := by
  decide +kernel
theorem c3075tlr_closed : every (GhostNGram.checkLocal c3075M c3075S 2) c3075tlr.values = true := by
  decide +kernel
theorem c3075tl_closed : every (GhostNGram.checkLocal c3075M c3075S 2) c3075tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61501) c3075tll c3075tlr (by decide +kernel) c3075tll_closed c3075tlr_closed
theorem c3075trl_closed : every (GhostNGram.checkLocal c3075M c3075S 2) c3075trl.values = true := by
  decide +kernel
theorem c3075trr_closed : every (GhostNGram.checkLocal c3075M c3075S 2) c3075trr.values = true := by
  decide +kernel
theorem c3075tr_closed : every (GhostNGram.checkLocal c3075M c3075S 2) c3075tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c3075trl c3075trr (by decide +kernel) c3075trl_closed c3075trr_closed
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 2) c3075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c3075tl c3075tr (by decide +kernel) c3075tl_closed c3075tr_closed
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 8748957457
noncomputable def c3076t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ccff0ccccf30fbcf1f0f7c3e03c4cfcf3f0f3c00c033cfcf0cf1
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3076t⟩
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 1) c3076t.values = true := by
  decide +kernel
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 24108957457
noncomputable def c3077t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fc3fef0cfc3d00c0cfc03c4c3e
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3077t⟩
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 1) c3077t.values = true := by
  decide +kernel
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 4909445497
noncomputable def c3078tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f103c70f10fc4cfc00c00f0c3c3cfc
noncomputable def c3078tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf03c033f0cccfeffc700230fbcfe
noncomputable def c3078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c3078tl c3078tr
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3078t⟩
theorem c3078tl_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tl.values = true := by
  decide +kernel
theorem c3078tr_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078tr.values = true := by
  decide +kernel
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 1) c3078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c3078tl c3078tr (by decide +kernel) c3078tl_closed c3078tr_closed
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 4910245497
noncomputable def c3079t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0ff03cc3e30cfc33f3f00f100c00fc33f3002
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c3079t⟩
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 1) c3079t.values = true := by
  decide +kernel
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 4911845497
noncomputable def c3080tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf1c3c73fc3ff3ffc33f3cfc00c00fcc3f03fc
noncomputable def c3080tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf33cc0ff03cccff0cccf3c0f8c3e30cfcf3
noncomputable def c3080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c3080tl c3080tr
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3080t⟩
theorem c3080tl_closed : every (GhostNGram.checkLocal c3080M c3080S 1) c3080tl.values = true := by
  decide +kernel
theorem c3080tr_closed : every (GhostNGram.checkLocal c3080M c3080S 1) c3080tr.values = true := by
  decide +kernel
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 1) c3080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c3080tl c3080tr (by decide +kernel) c3080tl_closed c3080tr_closed
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 6188869497
noncomputable def c3081tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xccf34c3f10cf3403f1003c700f1c0fc70ffccc3f00ffc3c3c00030003c300f00c3f0cffc
noncomputable def c3081tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x333cf3033c33cfc003c33f3ccfccf00ff00cf30fe000cccf3e03cfb0f3e0c3f8f033
noncomputable def c3081t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c3081tl c3081tr
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3081t⟩
theorem c3081tl_closed : every (GhostNGram.checkLocal c3081M c3081S 2) c3081tl.values = true := by
  decide +kernel
theorem c3081tr_closed : every (GhostNGram.checkLocal c3081M c3081S 2) c3081tr.values = true := by
  decide +kernel
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 2) c3081t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c3081tl c3081tr (by decide +kernel) c3081tl_closed c3081tr_closed
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 6188949497
noncomputable def c3082tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33fdccff703f1c03c403f130fc430fccc3f300f0000c000f03c3c000f1
noncomputable def c3082tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33cfccf3cf00f3c0cf000f3033ccffe000cc0ffe0c3fb30fec3ffbc033
noncomputable def c3082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12350) c3082tl c3082tr
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c3082t⟩
theorem c3082tl_closed : every (GhostNGram.checkLocal c3082M c3082S 2) c3082tl.values = true := by
  decide +kernel
theorem c3082tr_closed : every (GhostNGram.checkLocal c3082M c3082S 2) c3082tr.values = true := by
  decide +kernel
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 2) c3082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12350) c3082tl c3082tr (by decide +kernel) c3082tl_closed c3082tr_closed
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 12588805497
noncomputable def c3083t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x303fc0f00cfc33003c3f130f8cfc00c00f003c4cfe
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c3083t⟩
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 1) c3083t.values = true := by
  decide +kernel
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 15148869497
noncomputable def c3084tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3334ffcfff00f133f3cfc00c3c30f0f03fc
noncomputable def c3084tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ffcf3f0fccfffcfbc3330f833e3cf8cf3
noncomputable def c3084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c3084tl c3084tr
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3084t⟩
theorem c3084tl_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tl.values = true := by
  decide +kernel
theorem c3084tr_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084tr.values = true := by
  decide +kernel
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 1) c3084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c3084tl c3084tr (by decide +kernel) c3084tl_closed c3084tr_closed
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 15148949497
noncomputable def c3085t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ffc3f33ffffe0ff8ffef0cfcfd03c4cfd33f0030f0c3c3cf3f0c3e
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3085t⟩
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  decide +kernel
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 25388805497
noncomputable def c3086t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff0fcfc3ff3fcffe30f8cfe03c40300fc0cfc0fc7c33
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3086t⟩
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086t.values = true := by
  decide +kernel
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 2348869537
noncomputable def c3087tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3cffc003c7c3fc0c3f003fc03ff0fff0f00f0f3f0000c0f0f003fc3c0fc
noncomputable def c3087tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf3cffcf0cfcc3ff33c33c33fe0fff8303e0cf343fcd03cf8f033
noncomputable def c3087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3087tl c3087tr
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3087t⟩
theorem c3087tl_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087tl.values = true := by
  decide +kernel
theorem c3087tr_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087tr.values = true := by
  decide +kernel
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 2) c3087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3087tl c3087tr (by decide +kernel) c3087tl_closed c3087tr_closed
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 3628853537
noncomputable def c3088tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x4b2339cea900028007aa44b2203cea912c89e73aa4000003d5e500002b36794000000006000001eaf18000019b3c6000003f36794
noncomputable def c3088tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1914e6cfcb001533abf2c1914ceafcb001539b3f2c0054ce6acb0645203ab2c00549e6acb0645279ab2c1914ce6acb0
noncomputable def c3088tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683757744) c3088tlll c3088tllr
noncomputable def c3088tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x55e32812a58fcd9f122963f367c40000000ca04a962b367c48a5879d5f10a964e757c48a5939d5f122962b367c4
noncomputable def c3088tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa9600075554b2357e6c94002d9f9b254b2367e6c952c8cd59b25000a7566c952c89d59b25000b3566c94002d5f9b25
noncomputable def c3088tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 94253697) c3088tlrl c3088tlrr
noncomputable def c3088tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 727492024260) c3088tll c3088tlr
noncomputable def c3088trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xa964d598d98a5939cd554a961d598d98a5875663662961e735552a5803cd55629600f35552a5879cd554a964e73555
noncomputable def c3088trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x12c880ea4e6000a7abd238002ceaf48e000b9b3d23a29659f98d92a5957e636629655f98d92a5967e6364002800048e
noncomputable def c3088trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2376808634585) c3088trll c3088trlr
noncomputable def c3088trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1914ce739ab6452001e6ad91480f39ab645279ce6ad2c8e6cf4e64b2339a93992c89eaf4e64b233abd3980548000383
noncomputable def c3088trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1914bf3663f0152acd98fd914ab3663f0152fcd98fc054ce7563f645203d58fc0549e7563f645279d58fd914ce7563f
noncomputable def c3088trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22683801151) c3088trrl c3088trrr
noncomputable def c3088tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1290803782886) c3088trl c3088trr
noncomputable def c3088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2376727557461) c3088tl c3088tr
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0xb3f357e66ac9d597e6cacda73a9e7501eb39ccf3980f3cd9f3abcf57ce6a3cd403a80038000), (unpackWindows 7 3 5 0x9646296152c645202a40028000), c3088t⟩
theorem c3088tlll_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088tlll.values = true := by
  decide +kernel
theorem c3088tllr_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088tllr.values = true := by
  decide +kernel
theorem c3088tll_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683757744) c3088tlll c3088tllr (by decide +kernel) c3088tlll_closed c3088tllr_closed
theorem c3088tlrl_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088tlrl.values = true := by
  decide +kernel
theorem c3088tlrr_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088tlrr.values = true := by
  decide +kernel
theorem c3088tlr_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 94253697) c3088tlrl c3088tlrr (by decide +kernel) c3088tlrl_closed c3088tlrr_closed
theorem c3088tl_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 727492024260) c3088tll c3088tlr (by decide +kernel) c3088tll_closed c3088tlr_closed
theorem c3088trll_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088trll.values = true := by
  decide +kernel
theorem c3088trlr_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088trlr.values = true := by
  decide +kernel
theorem c3088trl_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2376808634585) c3088trll c3088trlr (by decide +kernel) c3088trll_closed c3088trlr_closed
theorem c3088trrl_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088trrl.values = true := by
  decide +kernel
theorem c3088trrr_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088trrr.values = true := by
  decide +kernel
theorem c3088trr_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22683801151) c3088trrl c3088trrr (by decide +kernel) c3088trrl_closed c3088trrr_closed
theorem c3088tr_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1290803782886) c3088trl c3088trr (by decide +kernel) c3088trl_closed c3088trr_closed
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 2) c3088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2376727557461) c3088tl c3088tr (by decide +kernel) c3088tl_closed c3088tr_closed
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 3628877537
noncomputable def c3089tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c0cdf3337c30df0037cc0df3c3403fc003c430fc000c00ff00f3f00ff1
noncomputable def c3089tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cf3ff3cf0cf3ccccff333f33c3ffe3c0cc3c3ef3f34303e0cff8fc33
noncomputable def c3089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246733) c3089tl c3089tr
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3089t⟩
theorem c3089tl_closed : every (GhostNGram.checkLocal c3089M c3089S 2) c3089tl.values = true := by
  decide +kernel
theorem c3089tr_closed : every (GhostNGram.checkLocal c3089M c3089S 2) c3089tr.values = true := by
  decide +kernel
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 2) c3089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246733) c3089tl c3089tr (by decide +kernel) c3089tl_closed c3089tr_closed
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 3628893537
noncomputable def c3090tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff00ffcf3ff333fc00ff3c3fc3cff030fccc0f3c0fc03fc00030cc0c0f3f03ffc330fc
noncomputable def c3090tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffcf3c33cf3cf0fff8303e0cff8f033f3ff7c0fdf0ff40ff13fff000f1f00f43ffd
noncomputable def c3090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c3090tl c3090tr
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0x3c3f00), c3090t⟩
theorem c3090tl_closed : every (GhostNGram.checkLocal c3090M c3090S 2) c3090tl.values = true := by
  decide +kernel
theorem c3090tr_closed : every (GhostNGram.checkLocal c3090M c3090S 2) c3090tr.values = true := by
  decide +kernel
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 2) c3090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c3090tl c3090tr (by decide +kernel) c3090tl_closed c3090tr_closed
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 3628909537
noncomputable def c3091tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb38e6a9405ace39aa50000000ca06b549e71cb04b16001e7700004de3281015279c72c0a9600f38acaa5803ce2b000000f3794000000006000001e6f180000a001e690b549e71cb0
noncomputable def c3091tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x2d5203cd91eb5480f364762ee0000e0eb5a9e714e601520000e0c05480f363f016a79c53980029e6f48e4b160002e7aa9600075cdad6b38e6a94a9600075cd000a0001238b5a9e714e6
noncomputable def c3091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 780289677989) c3091tl c3091tr
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xf33ce279bc0038000), (unpackWindows 11 3 5 0x15ad4b5a80b5aa5854b12c5d6a92d5202a40028000), c3091t⟩
theorem c3091tl_closed : every (GhostNGram.checkLocal c3091M c3091S 2) c3091tl.values = true := by
  decide +kernel
theorem c3091tr_closed : every (GhostNGram.checkLocal c3091M c3091S 2) c3091tr.values = true := by
  decide +kernel
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 2) c3091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 780289677989) c3091tl c3091tr (by decide +kernel) c3091tl_closed c3091tr_closed
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 3628933537
noncomputable def c3092tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff1f00f403fc03ff000f103fc0fff0000c0f0f03cfc030fc
noncomputable def c3092tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3c3ffe3c0ccf0cf0fff4303ef0ff433fdf3ff433fe
noncomputable def c3092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c3092tl c3092tr
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3092t⟩
theorem c3092tl_closed : every (GhostNGram.checkLocal c3092M c3092S 2) c3092tl.values = true := by
  decide +kernel
theorem c3092tr_closed : every (GhostNGram.checkLocal c3092M c3092S 2) c3092tr.values = true := by
  decide +kernel
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 2) c3092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c3092tl c3092tr (by decide +kernel) c3092tl_closed c3092tr_closed
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 3628957537
noncomputable def c3093tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03df03f43ffc003c40ff100ff033fc000c00ff00c3f00ffc
noncomputable def c3093tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3cf3ff3cf3f33ffccf0cf0fff8f033f3ff4303e0cff8f0f3
noncomputable def c3093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246781) c3093tl c3093tr
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3093t⟩
theorem c3093tl_closed : every (GhostNGram.checkLocal c3093M c3093S 2) c3093tl.values = true := by
  decide +kernel
theorem c3093tr_closed : every (GhostNGram.checkLocal c3093M c3093S 2) c3093tr.values = true := by
  decide +kernel
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 2) c3093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246781) c3093tl c3093tr (by decide +kernel) c3093tl_closed c3093tr_closed
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 4909125537
noncomputable def c3094tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1388ca05b4300002810000000ca0400280099ac000000006000002671180000004ce250c530000281
noncomputable def c3094tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15604cdd1c05580004835b9a000289c002a67158ea18a0000c09cda0000302000a0001638ab700096ce
noncomputable def c3094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 713635660546) c3094tl c3094tr
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26699c40048000), (unpackWindows 10 3 5 0x1cda156e5b9a02adb4318a6a18a53140028000), c3094t⟩
theorem c3094tl_closed : every (GhostNGram.checkLocal c3094M c3094S 2) c3094tl.values = true := by
  decide +kernel
theorem c3094tr_closed : every (GhostNGram.checkLocal c3094M c3094S 2) c3094tr.values = true := by
  decide +kernel
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 2) c3094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 713635660546) c3094tl c3094tr (by decide +kernel) c3094tl_closed c3094tr_closed
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 4909285537
noncomputable def c3095t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15604cdd1c05580004835b9a000289c002a67158e73680000c08002800058e2adc0025b3a86300003020001388ca04c630000302000a00266b00000000180000099c460000001338940000000ca05b430000302
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26699c40048000), (unpackWindows 9 3 5 0x39b42adcb734055b686a18c63180028000), c3095t⟩
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 2) c3095t.values = true := by
  decide +kernel
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 4909445537
noncomputable def c3096tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b9a04cf3672bb00003020001588ca057958133cd96e5604cf365cdb0009998000a0026ab000001358940000000060000026b1180caec00266600000003281
noncomputable def c3096tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5b9a0002c9c05581357470156000120d7958000b276e560002c9cab700096d65d8c000120f2bc80095ce000a0001638002a6b158e73720025739b630000483
noncomputable def c3096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1982932714242) c3096tl c3096tr
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26a9ac40048000), (unpackWindows 11 3 5 0xe6e72bcb9b6caec55b96e6b72b5e5602ac0028000), c3096t⟩
theorem c3096tl_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096tl.values = true := by
  decide +kernel
theorem c3096tr_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096tr.values = true := by
  decide +kernel
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 2) c3096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1982932714242) c3096tl c3096tr (by decide +kernel) c3096tl_closed c3096tr_closed
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 4910725537
noncomputable def c3097tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1388ca05b4380002810000000ca0400280099ac000000006000002671180000004ce250e538000281
noncomputable def c3097tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15604cdd1c05580004835b9a000289c002a67158ea1ca0000e09cda0000382000a0001638ab700096ce
noncomputable def c3097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 717930627970) c3097tl c3097tr
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26699c40048000), (unpackWindows 10 3 5 0x1cda156e5b9a02adb439ca7a1ca53940028000), c3097t⟩
theorem c3097tl_closed : every (GhostNGram.checkLocal c3097M c3097S 2) c3097tl.values = true := by
  decide +kernel
theorem c3097tr_closed : every (GhostNGram.checkLocal c3097M c3097S 2) c3097tr.values = true := by
  decide +kernel
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 2) c3097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 717930627970) c3097tl c3097tr (by decide +kernel) c3097tl_closed c3097tr_closed
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 4910885537
noncomputable def c3098t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15604cdd1c05580004835b9a000289c002a67158e73680000e08002800058e2adc0025b3a87380003820001388ca04e738000382000a00266b00000000180000099c460000001338940000000ca05b438000382
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26699c40048000), (unpackWindows 9 3 5 0x39b42adcb734055b687a1ce739c0028000), c3098t⟩
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 2) c3098t.values = true := by
  decide +kernel
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 6188869537
noncomputable def c3099tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff0fffc00ff0c3fc3cff0f03c0f0f0000c000f0c03c3f0f0
noncomputable def c3099tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffcffff3cffc0fff33ffcf0ff00ffccc3f003fcc0ff30ffc
noncomputable def c3099tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c3099tlll c3099tllr
noncomputable def c3099tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfff1fffc40ff1c3fc7cff1f0fc4f3f1c03c403f1c0fc7f3f1
noncomputable def c3099tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3cfbffcd0c0f80f3e0ff373fcdccf34f3cdfcf34ffcd
noncomputable def c3099tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13261) c3099tlrl c3099tlrr
noncomputable def c3099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3099tll c3099tlr
noncomputable def c3099trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fe0fffbf0fe0cffb33feffcf830fe0fcfb3f3e3fcfb30fe
noncomputable def c3099trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcf33f33cfcff3f3f00ccf033ffff80033c00cc33f3
noncomputable def c3099trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212990) c3099trll c3099trlr
noncomputable def c3099trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c0cf3c33ff00f0033f00cfc003fc00f3ffcffff30003cf00f
noncomputable def c3099trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfff3f0fcff3f3cffcf3cf3ff3cf00f3f03cff0f3c0fcf
noncomputable def c3099trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258255) c3099trrl c3099trrr
noncomputable def c3099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212979) c3099trl c3099trr
noncomputable def c3099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249662) c3099tl c3099tr
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 7 3 2 0x3f3f30fcc00), c3099t⟩
theorem c3099tlll_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tlll.values = true := by
  decide +kernel
theorem c3099tllr_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tllr.values = true := by
  decide +kernel
theorem c3099tll_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c3099tlll c3099tllr (by decide +kernel) c3099tlll_closed c3099tllr_closed
theorem c3099tlrl_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tlrl.values = true := by
  decide +kernel
theorem c3099tlrr_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tlrr.values = true := by
  decide +kernel
theorem c3099tlr_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13261) c3099tlrl c3099tlrr (by decide +kernel) c3099tlrl_closed c3099tlrr_closed
theorem c3099tl_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3099tll c3099tlr (by decide +kernel) c3099tll_closed c3099tlr_closed
theorem c3099trll_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099trll.values = true := by
  decide +kernel
theorem c3099trlr_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099trlr.values = true := by
  decide +kernel
theorem c3099trl_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212990) c3099trll c3099trlr (by decide +kernel) c3099trll_closed c3099trlr_closed
theorem c3099trrl_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099trrl.values = true := by
  decide +kernel
theorem c3099trrr_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099trrr.values = true := by
  decide +kernel
theorem c3099trr_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258255) c3099trrl c3099trrr (by decide +kernel) c3099trrl_closed c3099trrr_closed
theorem c3099tr_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212979) c3099trl c3099trr (by decide +kernel) c3099trl_closed c3099trr_closed
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249662) c3099tl c3099tr (by decide +kernel) c3099tl_closed c3099tr_closed
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 6188949537
noncomputable def c3100tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32819752001f7823250007de04b18001f7800028007aa4000000006000001eaf180000003d5e519d48007de0
noncomputable def c3100tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4b3a001d3b8002800048e000a7abd23a51900fbea94b3a03eee9632e80fbba5646403efaa4a9600fbeb1
noncomputable def c3100tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90059393) c3100tll c3100tlr
noncomputable def c3100trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x6752000307e4ac000038363300000e0c05480003832a587dde3d99191f778f694647dde3dba9c0000383
noncomputable def c3100trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x9464001d5be32880fb95f6464001d5bca9600076578c94000307d2c60000c1f015203d58fd2c880fb95f
noncomputable def c3100tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2599663176735) c3100trl c3100trr
noncomputable def c3100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2417663964398) c3100tl c3100tr
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xfb01ea7abc0038000), (unpackWindows 14 3 5 0x232ea59d9464c8ca328a5914b1854b23254ba9675202a40028000), c3100t⟩
theorem c3100tll_closed : every (GhostNGram.checkLocal c3100M c3100S 2) c3100tll.values = true := by
  decide +kernel
theorem c3100tlr_closed : every (GhostNGram.checkLocal c3100M c3100S 2) c3100tlr.values = true := by
  decide +kernel
theorem c3100tl_closed : every (GhostNGram.checkLocal c3100M c3100S 2) c3100tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90059393) c3100tll c3100tlr (by decide +kernel) c3100tll_closed c3100tlr_closed
theorem c3100trl_closed : every (GhostNGram.checkLocal c3100M c3100S 2) c3100trl.values = true := by
  decide +kernel
theorem c3100trr_closed : every (GhostNGram.checkLocal c3100M c3100S 2) c3100trr.values = true := by
  decide +kernel
theorem c3100tr_closed : every (GhostNGram.checkLocal c3100M c3100S 2) c3100tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2599663176735) c3100trl c3100trr (by decide +kernel) c3100trl_closed c3100trr_closed
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 2) c3100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2417663964398) c3100tl c3100tr (by decide +kernel) c3100tl_closed c3100tr_closed
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 8748805537
noncomputable def c3101tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f130f83fc3ff00f13cf00fc00c03f030f0cfc
noncomputable def c3101tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fc0ffc3fccffccfcf333f8ffef0cfff3
noncomputable def c3101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3101tl c3101tr
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3101t⟩
theorem c3101tl_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tl.values = true := by
  decide +kernel
theorem c3101tr_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101tr.values = true := by
  decide +kernel
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 1) c3101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3101tl c3101tr (by decide +kernel) c3101tl_closed c3101tr_closed
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 10028869537
noncomputable def c3102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf8c3e0fc4c0d3c343fc3ff00fc00c03f033f00f1
noncomputable def c3102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3cf33fcccc3333f8ffef0cfcf3
noncomputable def c3102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3102tl c3102tr
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3102t⟩
theorem c3102tl_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tl.values = true := by
  decide +kernel
theorem c3102tr_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tr.values = true := by
  decide +kernel
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3102tl c3102tr (by decide +kernel) c3102tl_closed c3102tr_closed
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
noncomputable def c3103M : Machine 4 := unpackMachine4 11308805537
noncomputable def c3103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f80f10fc43fc00c03f033f0ffc
noncomputable def c3103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3fc0ff33fcf333f8ffef0cfff3
noncomputable def c3103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c3103tl c3103tr
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c3103t⟩
theorem c3103tl_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tl.values = true := by
  decide +kernel
theorem c3103tr_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tr.values = true := by
  decide +kernel
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c3103tl c3103tr (by decide +kernel) c3103tl_closed c3103tr_closed
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 12588805537
noncomputable def c3104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33f8ffe0fc4c3e3cf83fc3ff03f000c00f033f00f1
noncomputable def c3104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccfff3fc0f3c3ff0fffcc00ff0cff33f3ccc0f
noncomputable def c3104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c3104tl c3104tr
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c3104t⟩
theorem c3104tl_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tl.values = true := by
  decide +kernel
theorem c3104tr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tr.values = true := by
  decide +kernel
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c3104tl c3104tr (by decide +kernel) c3104tl_closed c3104tr_closed
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 15148805537
noncomputable def c3105tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fc03ff003fc0cff0f3fc0c3f0f0fc000c00ff0fc0f3f0fc
noncomputable def c3105tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c0ccf0ff03fc4303e3fff3fffc003c433fe
noncomputable def c3105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c3105tl c3105tr
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3105t⟩
theorem c3105tl_closed : every (GhostNGram.checkLocal c3105M c3105S 2) c3105tl.values = true := by
  decide +kernel
theorem c3105tr_closed : every (GhostNGram.checkLocal c3105M c3105S 2) c3105tr.values = true := by
  decide +kernel
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 2) c3105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c3105tl c3105tr (by decide +kernel) c3105tl_closed c3105tr_closed
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 16428813537
noncomputable def c3106tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfffc3c03c03fc03ff03ffc033f03cfc0f0f0000c3c030fc3c3f3f0
noncomputable def c3106tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff0cffc0cff0f3fcfcff003fc30ff0f0fcf03f030fcfc3f3c3fc
noncomputable def c3106tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49404) c3106tll c3106tlr
noncomputable def c3106trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cf37f3cdfc037f0cd0cf34f0f1fc3c7fffc0fff0fffc003c40ff1
noncomputable def c3106trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cffcffff3c0cff0333c3fff03e0cffbffcd0ff34ffcd0c0f83ffe
noncomputable def c3106tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c3106trl c3106trr
noncomputable def c3106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249852) c3106tl c3106tr
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3106t⟩
theorem c3106tll_closed : every (GhostNGram.checkLocal c3106M c3106S 2) c3106tll.values = true := by
  decide +kernel
theorem c3106tlr_closed : every (GhostNGram.checkLocal c3106M c3106S 2) c3106tlr.values = true := by
  decide +kernel
theorem c3106tl_closed : every (GhostNGram.checkLocal c3106M c3106S 2) c3106tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49404) c3106tll c3106tlr (by decide +kernel) c3106tll_closed c3106tlr_closed
theorem c3106trl_closed : every (GhostNGram.checkLocal c3106M c3106S 2) c3106trl.values = true := by
  decide +kernel
theorem c3106trr_closed : every (GhostNGram.checkLocal c3106M c3106S 2) c3106trr.values = true := by
  decide +kernel
theorem c3106tr_closed : every (GhostNGram.checkLocal c3106M c3106S 2) c3106tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c3106trl c3106trr (by decide +kernel) c3106trl_closed c3106trr_closed
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 2) c3106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249852) c3106tl c3106tr (by decide +kernel) c3106tl_closed c3106tr_closed
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 16428853537
noncomputable def c3107tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3ff0dff037f30d03fc403fc003c7f00d0c3f0f33c3fcf0f03c000c00ff03f0f03cfc
noncomputable def c3107tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xffff3f3fcf3ff3fcccfc333ccccf0ff0fff83c3e0cffbffcdff337f3cd0c0f8f033
noncomputable def c3107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c3107tl c3107tr
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c3107t⟩
theorem c3107tl_closed : every (GhostNGram.checkLocal c3107M c3107S 2) c3107tl.values = true := by
  decide +kernel
theorem c3107tr_closed : every (GhostNGram.checkLocal c3107M c3107S 2) c3107tr.values = true := by
  decide +kernel
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 2) c3107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c3107tl c3107tr (by decide +kernel) c3107tl_closed c3107tr_closed
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 16428869537
noncomputable def c3108tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cdfc037f0cd003c43ffc3fff00ff13cff003fc0cff030fc000c00ff03c3f00ffc
noncomputable def c3108tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffcfffffffcff0f3fcfccf0ff3c0cc33fe0fff8f33e0c0f8f03e3fcfbf033
noncomputable def c3108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262093) c3108tl c3108tr
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3108t⟩
theorem c3108tl_closed : every (GhostNGram.checkLocal c3108M c3108S 2) c3108tl.values = true := by
  decide +kernel
theorem c3108tr_closed : every (GhostNGram.checkLocal c3108M c3108S 2) c3108tr.values = true := by
  decide +kernel
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 2) c3108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262093) c3108tl c3108tr (by decide +kernel) c3108tl_closed c3108tr_closed
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 16428877537
noncomputable def c3109tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x9b7603d6330a9dc7358cc4ee758e6ad1bb9d639ab42a7603d63300004735894000a001ea9000066b1180000000006000001eb1180000003d6250002d639aa4
noncomputable def c3109tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26dd80079a92a7758e66a400000032810001588ca04a9d80079a9dcda7ac73b0054e6b1cec4ee6001eb71bb98007adc01527ac73b3736e6b1cec
noncomputable def c3109tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2670873237708) c3109tll c3109tlr
noncomputable def c3109trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13b99eb16e66ee67ac5b98002e6b148e4ee60002e79bb98000b9e9b5f58e5554002800048e2a5e001d5566d780075552a5f58e55540029eb148e
noncomputable def c3109trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x54c7357c7dcdb1cd5f1f736c72adbf015203d5f1f73680f57c7015203ab6ff73680eadbf6ee79ac5b980548000383dcee0000e0c054c72adbf
noncomputable def c3109tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1355572516582) c3109trl c3109trr
noncomputable def c3109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2670888982953) c3109tl c3109tr
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x158e639a80f5cd627ac40038000), (unpackWindows 8 3 5 0x9b7654edbb9a773dcda02a40028000), c3109t⟩
theorem c3109tll_closed : every (GhostNGram.checkLocal c3109M c3109S 2) c3109tll.values = true := by
  decide +kernel
theorem c3109tlr_closed : every (GhostNGram.checkLocal c3109M c3109S 2) c3109tlr.values = true := by
  decide +kernel
theorem c3109tl_closed : every (GhostNGram.checkLocal c3109M c3109S 2) c3109tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2670873237708) c3109tll c3109tlr (by decide +kernel) c3109tll_closed c3109tlr_closed
theorem c3109trl_closed : every (GhostNGram.checkLocal c3109M c3109S 2) c3109trl.values = true := by
  decide +kernel
theorem c3109trr_closed : every (GhostNGram.checkLocal c3109M c3109S 2) c3109trr.values = true := by
  decide +kernel
theorem c3109tr_closed : every (GhostNGram.checkLocal c3109M c3109S 2) c3109tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1355572516582) c3109trl c3109trr (by decide +kernel) c3109trl_closed c3109trr_closed
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 2) c3109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2670888982953) c3109tl c3109tr (by decide +kernel) c3109tl_closed c3109tr_closed
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
noncomputable def c3110M : Machine 4 := unpackMachine4 16428893537
noncomputable def c3110tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff0fffcfcff033fc3cff00ffcfc3f030fc3c3f00ff0000c3f030fc0f003fc
noncomputable def c3110tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cffcffff3c0cc33fe0fff8f0ffffff7f0fdfcff7f03d003c40ff13c3f4303e
noncomputable def c3110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c3110tl c3110tr
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3110t⟩
theorem c3110tl_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tl.values = true := by
  decide +kernel
theorem c3110tr_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110tr.values = true := by
  decide +kernel
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 2) c3110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c3110tl c3110tr (by decide +kernel) c3110tl_closed c3110tr_closed
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 16428909537
noncomputable def c3111tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x2a5f3cd66b0002d679aa42a5e03d66b16d780f59ac000003d62500004f35894000000006000001eb118000019ac46000028007aa4
noncomputable def c3111tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x32817adb9acf2f12f58007adc6bd6001eb71eb69eb3cbc4bd759e6ad1af5d679ab401527acf2f0054e6b3cbc
noncomputable def c3111tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1569759386028) c3111tll c3111tlr
noncomputable def c3111trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1af58000b9e000a7ac5238002e6b148e4bd60002e796d7d6795d52a5e001d7556d780075d52a5f59e5754002800048e
noncomputable def c3111trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1eb6cf357cf015203d5f1c054cf357c77ada03d5f3c05480003836bd67acdb992f5e6b36e66bd79acdb99ebb8000383
noncomputable def c3111tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1302883677926) c3111trl c3111trr
noncomputable def c3111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 90321537) c3111tl c3111tr
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 9 3 5 0x56799e6a03d73599eb3cd627ac40038000), (unpackWindows 8 3 5 0x5b5e54bdeb6b5eb4bd602a40028000), c3111t⟩
theorem c3111tll_closed : every (GhostNGram.checkLocal c3111M c3111S 2) c3111tll.values = true := by
  decide +kernel
theorem c3111tlr_closed : every (GhostNGram.checkLocal c3111M c3111S 2) c3111tlr.values = true := by
  decide +kernel
theorem c3111tl_closed : every (GhostNGram.checkLocal c3111M c3111S 2) c3111tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1569759386028) c3111tll c3111tlr (by decide +kernel) c3111tll_closed c3111tlr_closed
theorem c3111trl_closed : every (GhostNGram.checkLocal c3111M c3111S 2) c3111trl.values = true := by
  decide +kernel
theorem c3111trr_closed : every (GhostNGram.checkLocal c3111M c3111S 2) c3111trr.values = true := by
  decide +kernel
theorem c3111tr_closed : every (GhostNGram.checkLocal c3111M c3111S 2) c3111tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1302883677926) c3111trl c3111trr (by decide +kernel) c3111trl_closed c3111trr_closed
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 2) c3111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 90321537) c3111tl c3111tr (by decide +kernel) c3111tl_closed c3111tr_closed
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 16428933537
noncomputable def c3112tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfffc003c4f3fc03ff03ffc3c3f003fc000c00ff00c3f033fc
noncomputable def c3112tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c0ccf0ffffff4303efc0f7f0fdfcff433fe
noncomputable def c3112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4081) c3112tl c3112tr
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3112t⟩
theorem c3112tl_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112tl.values = true := by
  decide +kernel
theorem c3112tr_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112tr.values = true := by
  decide +kernel
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 2) c3112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4081) c3112tl c3112tr (by decide +kernel) c3112tl_closed c3112tr_closed
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 16428941537
noncomputable def c3113tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x33fd3cff7f03d3c3f7f0fd00ff000f1000c00ff00c3f00ff1
noncomputable def c3113tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3ff3fffc3ffe3c0ccf0ffffff4303e03ff43ffd3fff433fe
noncomputable def c3113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c3113tl c3113tr
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3113t⟩
theorem c3113tl_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113tl.values = true := by
  decide +kernel
theorem c3113tr_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113tr.values = true := by
  decide +kernel
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 2) c3113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c3113tl c3113tr (by decide +kernel) c3113tl_closed c3113tr_closed
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 16428957537
noncomputable def c3114tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc3f40ff1fc0f403fc000c00ff00c3f000f1
noncomputable def c3114tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3fffcf0ff3cffc3ffeffff4303e0cff8f033
noncomputable def c3114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c3114tl c3114tr
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c3114t⟩
theorem c3114tl_closed : every (GhostNGram.checkLocal c3114M c3114S 2) c3114tl.values = true := by
  decide +kernel
theorem c3114tr_closed : every (GhostNGram.checkLocal c3114M c3114S 2) c3114tr.values = true := by
  decide +kernel
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 2) c3114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c3114tl c3114tr (by decide +kernel) c3114tl_closed c3114tr_closed
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 17708965537
noncomputable def c3115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf1f3c4ffcfff00f133f3cfc00c30300fc03fc
noncomputable def c3115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef0cfc3f33fbcfef008c3ef0f8ffe
noncomputable def c3115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3115tl c3115tr
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3115t⟩
theorem c3115tl_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tl.values = true := by
  decide +kernel
theorem c3115tr_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tr.values = true := by
  decide +kernel
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3115tl c3115tr (by decide +kernel) c3115tl_closed c3115tr_closed
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 17709125537
noncomputable def c3116tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x1388ca05b5300002810000000ca0400280099ac000000006000002671180000004ce250c530000281
noncomputable def c3116tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x15604cdf1c05580004835bda0002a9c002a67158ea98a0000c09eda8000302000a0001638ab780096ce
noncomputable def c3116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 713635660546) c3116tl c3116tr
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26699c40048000), (unpackWindows 10 3 5 0x1eda956f5bda02adb5318a6a98a53140028000), c3116t⟩
theorem c3116tl_closed : every (GhostNGram.checkLocal c3116M c3116S 2) c3116tl.values = true := by
  decide +kernel
theorem c3116tr_closed : every (GhostNGram.checkLocal c3116M c3116S 2) c3116tr.values = true := by
  decide +kernel
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 2) c3116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 713635660546) c3116tl c3116tr (by decide +kernel) c3116tl_closed c3116tr_closed
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 17709285537
noncomputable def c3117t : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0x15604cdf1c05580004835bda0002a9c002a67158e7b6a0000c08002800058e2ade0025b3aa6300003020001388ca04c630000302000a00266b00000000180000099c460000001338940000000ca05b530000302
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x26699c40048000), (unpackWindows 9 3 5 0x3db52adeb7b4055b6a6a98c63180028000), c3117t⟩
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 2) c3117t.values = true := by
  decide +kernel
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 17709765537
noncomputable def c3118tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffc03c7cfc0ff0ffcf0f00fc00c03f030f0cfc
noncomputable def c3118tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cffffffffef0cfc3f33fbcfef008c3ef0f8ffe
noncomputable def c3118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3118tl c3118tr
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3118t⟩
theorem c3118tl_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tl.values = true := by
  decide +kernel
theorem c3118tr_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tr.values = true := by
  decide +kernel
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3118tl c3118tr (by decide +kernel) c3118tl_closed c3118tr_closed
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 17710085537
noncomputable def c3119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c3119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c3119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3119tl c3119tr
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3119t⟩
theorem c3119tl_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tl.values = true := by
  decide +kernel
theorem c3119tr_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tr.values = true := by
  decide +kernel
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3119tl c3119tr (by decide +kernel) c3119tl_closed c3119tr_closed
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 17710245537
noncomputable def c3120tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf00bffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c3120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffcc3ff0ffcff3ffbffef0f8cfef3fbc33
noncomputable def c3120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3120tl c3120tr
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3120t⟩
theorem c3120tl_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tl.values = true := by
  decide +kernel
theorem c3120tr_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tr.values = true := by
  decide +kernel
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3120tl c3120tr (by decide +kernel) c3120tl_closed c3120tr_closed
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 17710725537
noncomputable def c3121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc7ffcf0c40f1f3f03fc00c03f033f0ffc
noncomputable def c3121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffc33f0ffcfff3f8ffe30fbc3e33fbffe
noncomputable def c3121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c3121tl c3121tr
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3121t⟩
theorem c3121tl_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tl.values = true := by
  decide +kernel
theorem c3121tr_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tr.values = true := by
  decide +kernel
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c3121tl c3121tr (by decide +kernel) c3121tl_closed c3121tr_closed
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 17710885537
noncomputable def c3122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cbffc03c43f1f3f03fc00c03f033f0ffc
noncomputable def c3122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff0cfc3ff3fcffef0f8cfef3fbffe
noncomputable def c3122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c3122tl c3122tr
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3122t⟩
theorem c3122tl_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tl.values = true := by
  decide +kernel
theorem c3122tr_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tr.values = true := by
  decide +kernel
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c3122tl c3122tr (by decide +kernel) c3122tl_closed c3122tr_closed
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part178
