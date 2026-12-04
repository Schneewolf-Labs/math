import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part193
noncomputable def c3053M : Machine 4 := unpackMachine4 15406679437
noncomputable def c3053t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3fbc3ff3f43f233fbc3103c7c3c00c3c3033f0cfd
noncomputable def c3053S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3053t⟩
theorem c3053t_closed : every (GhostNGram.checkLocal c3053M c3053S 1) c3053t.values = true := by
  decide +kernel
noncomputable def c3053 : VerifiedNonhalting4 := ⟨c3053M,
  GhostNGram.check_neverHalts c3053M c3053S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3053t_closed)⟩
noncomputable def c3054M : Machine 4 := unpackMachine4 15413079437
noncomputable def c3054t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0fccfef3fbcfd03c4cfd0fcbffc0ff0ffc33f0030f0c3c3cf3f3c31
noncomputable def c3054S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3054t⟩
theorem c3054t_closed : every (GhostNGram.checkLocal c3054M c3054S 1) c3054t.values = true := by
  decide +kernel
noncomputable def c3054 : VerifiedNonhalting4 := ⟨c3054M,
  GhostNGram.check_neverHalts c3054M c3054S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3054t_closed)⟩
noncomputable def c3055M : Machine 4 := unpackMachine4 15419479437
noncomputable def c3055tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf13ff3ffcf0c4cfc00c3c30f0f3cfc
noncomputable def c3055tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fcffefffbcfef3f43f233f83fe
noncomputable def c3055t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3055tl c3055tr
noncomputable def c3055S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3055t⟩
theorem c3055tl_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055tl.values = true := by
  decide +kernel
theorem c3055tr_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055tr.values = true := by
  decide +kernel
theorem c3055t_closed : every (GhostNGram.checkLocal c3055M c3055S 1) c3055t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3055tl c3055tr (by decide +kernel) c3055tl_closed c3055tr_closed
noncomputable def c3055 : VerifiedNonhalting4 := ⟨c3055M,
  GhostNGram.check_neverHalts c3055M c3055S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3055t_closed)⟩
noncomputable def c3056M : Machine 4 := unpackMachine4 15422679437
noncomputable def c3056t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcffff3f83f233fbc3f33f7c3103c7c3c00c3c3033f3cfd
noncomputable def c3056S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3056t⟩
theorem c3056t_closed : every (GhostNGram.checkLocal c3056M c3056S 1) c3056t.values = true := by
  decide +kernel
noncomputable def c3056 : VerifiedNonhalting4 := ⟨c3056M,
  GhostNGram.check_neverHalts c3056M c3056S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3056t_closed)⟩
noncomputable def c3057M : Machine 4 := unpackMachine4 16641879437
noncomputable def c3057t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfdf0c83f233f00f100c3c30f0f0cfd
noncomputable def c3057S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3057t⟩
theorem c3057t_closed : every (GhostNGram.checkLocal c3057M c3057S 1) c3057t.values = true := by
  decide +kernel
noncomputable def c3057 : VerifiedNonhalting4 := ⟨c3057M,
  GhostNGram.check_neverHalts c3057M c3057S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3057t_closed)⟩
noncomputable def c3058M : Machine 4 := unpackMachine4 18113879437
noncomputable def c3058tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f40f1c3c40fdf0f0cfc00c0c30f0c3cfc
noncomputable def c3058tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fffcbc0330ff3f2f3f70320fc8ff2
noncomputable def c3058t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3058tl c3058tr
noncomputable def c3058S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3058t⟩
theorem c3058tl_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tl.values = true := by
  decide +kernel
theorem c3058tr_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058tr.values = true := by
  decide +kernel
theorem c3058t_closed : every (GhostNGram.checkLocal c3058M c3058S 1) c3058t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3058tl c3058tr (by decide +kernel) c3058tl_closed c3058tr_closed
noncomputable def c3058 : VerifiedNonhalting4 := ⟨c3058M,
  GhostNGram.check_neverHalts c3058M c3058S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3058t_closed)⟩
noncomputable def c3059M : Machine 4 := unpackMachine4 18753879437
noncomputable def c3059t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c33f0ffcfdf0c83f233f00f100c3c30f0f0cfd
noncomputable def c3059S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3059t⟩
theorem c3059t_closed : every (GhostNGram.checkLocal c3059M c3059S 1) c3059t.values = true := by
  decide +kernel
noncomputable def c3059 : VerifiedNonhalting4 := ⟨c3059M,
  GhostNGram.check_neverHalts c3059M c3059S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3059t_closed)⟩
noncomputable def c3060M : Machine 4 := unpackMachine4 24705879437
noncomputable def c3060tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03c7cfcfcf0cfc3ff3cf0ffc033000c3c30fcc3c3c
noncomputable def c3060tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3c3f0ffffdf3f4ffd0fcbf3f
noncomputable def c3060t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3060tl c3060tr
noncomputable def c3060S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3060t⟩
theorem c3060tl_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060tl.values = true := by
  decide +kernel
theorem c3060tr_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060tr.values = true := by
  decide +kernel
theorem c3060t_closed : every (GhostNGram.checkLocal c3060M c3060S 1) c3060t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3060tl c3060tr (by decide +kernel) c3060tl_closed c3060tr_closed
noncomputable def c3060 : VerifiedNonhalting4 := ⟨c3060M,
  GhostNGram.check_neverHalts c3060M c3060S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3060t_closed)⟩
noncomputable def c3061M : Machine 4 := unpackMachine4 24769879437
noncomputable def c3061tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfff0331f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c3061tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff3fff3f33fc3ff0f0c0f20fc8ffd33f7cfdfff7c3f
noncomputable def c3061t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3061tl c3061tr
noncomputable def c3061S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3061t⟩
theorem c3061tl_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tl.values = true := by
  decide +kernel
theorem c3061tr_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061tr.values = true := by
  decide +kernel
theorem c3061t_closed : every (GhostNGram.checkLocal c3061M c3061S 1) c3061t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3061tl c3061tr (by decide +kernel) c3061tl_closed c3061tr_closed
noncomputable def c3061 : VerifiedNonhalting4 := ⟨c3061M,
  GhostNGram.check_neverHalts c3061M c3061S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3061t_closed)⟩
noncomputable def c3062M : Machine 4 := unpackMachine4 24833879437
noncomputable def c3062tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf133f7cfc3ff3ffc3fc3c3c00c3c3033c0cfc
noncomputable def c3062tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcfff0f0fc3f0ff43320fc8cff
noncomputable def c3062t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3062tl c3062tr
noncomputable def c3062S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3062t⟩
theorem c3062tl_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tl.values = true := by
  decide +kernel
theorem c3062tr_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062tr.values = true := by
  decide +kernel
theorem c3062t_closed : every (GhostNGram.checkLocal c3062M c3062S 1) c3062t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3062tl c3062tr (by decide +kernel) c3062tl_closed c3062tr_closed
noncomputable def c3062 : VerifiedNonhalting4 := ⟨c3062M,
  GhostNGram.check_neverHalts c3062M c3062S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3062t_closed)⟩
noncomputable def c3063M : Machine 4 := unpackMachine4 25089879437
noncomputable def c3063tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3063tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3f3ff43f20fcccff
noncomputable def c3063t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3063tl c3063tr
noncomputable def c3063S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3063t⟩
theorem c3063tl_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063tl.values = true := by
  decide +kernel
theorem c3063tr_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063tr.values = true := by
  decide +kernel
theorem c3063t_closed : every (GhostNGram.checkLocal c3063M c3063S 1) c3063t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3063tl c3063tr (by decide +kernel) c3063tl_closed c3063tr_closed
noncomputable def c3063 : VerifiedNonhalting4 := ⟨c3063M,
  GhostNGram.check_neverHalts c3063M c3063S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3063t_closed)⟩
noncomputable def c3064M : Machine 4 := unpackMachine4 25345879437
noncomputable def c3064tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc4ffcfff00f1f0f0cfc00c3c300fc3cfc
noncomputable def c3064tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff3f43f20fcccff
noncomputable def c3064t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3064tl c3064tr
noncomputable def c3064S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3064t⟩
theorem c3064tl_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064tl.values = true := by
  decide +kernel
theorem c3064tr_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064tr.values = true := by
  decide +kernel
theorem c3064t_closed : every (GhostNGram.checkLocal c3064M c3064S 1) c3064t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3064tl c3064tr (by decide +kernel) c3064tl_closed c3064tr_closed
noncomputable def c3064 : VerifiedNonhalting4 := ⟨c3064M,
  GhostNGram.check_neverHalts c3064M c3064S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3064t_closed)⟩
noncomputable def c3065M : Machine 4 := unpackMachine4 25409879437
noncomputable def c3065tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f13ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3065tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff3f43f20fcccff
noncomputable def c3065t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3065tl c3065tr
noncomputable def c3065S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3065t⟩
theorem c3065tl_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tl.values = true := by
  decide +kernel
theorem c3065tr_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065tr.values = true := by
  decide +kernel
theorem c3065t_closed : every (GhostNGram.checkLocal c3065M c3065S 1) c3065t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3065tl c3065tr (by decide +kernel) c3065tl_closed c3065tr_closed
noncomputable def c3065 : VerifiedNonhalting4 := ⟨c3065M,
  GhostNGram.check_neverHalts c3065M c3065S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3065t_closed)⟩
noncomputable def c3066M : Machine 4 := unpackMachine4 25473879437
noncomputable def c3066tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd3ff3ffc03c4cfc00c3c30f0f3cfc
noncomputable def c3066tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffc3ff3ffccff0fc83f3f0ffcff
noncomputable def c3066t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3066tl c3066tr
noncomputable def c3066S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3066t⟩
theorem c3066tl_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tl.values = true := by
  decide +kernel
theorem c3066tr_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066tr.values = true := by
  decide +kernel
theorem c3066t_closed : every (GhostNGram.checkLocal c3066M c3066S 1) c3066t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3066tl c3066tr (by decide +kernel) c3066tl_closed c3066tr_closed
noncomputable def c3066 : VerifiedNonhalting4 := ⟨c3066M,
  GhostNGram.check_neverHalts c3066M c3066S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3066t_closed)⟩
noncomputable def c3067M : Machine 4 := unpackMachine4 1895437
noncomputable def c3067t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43f2fff00f133f7cfc0ff3c3c00c3c3033f0ffc
noncomputable def c3067S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3067t⟩
theorem c3067t_closed : every (GhostNGram.checkLocal c3067M c3067S 1) c3067t.values = true := by
  decide +kernel
noncomputable def c3067 : VerifiedNonhalting4 := ⟨c3067M,
  GhostNGram.check_neverHalts c3067M c3067S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3067t_closed)⟩
noncomputable def c3068M : Machine 4 := unpackMachine4 1903437
noncomputable def c3068t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f23ff7ffdf3f43f133f43fdfff3cfc3ff3c3c00c3c3033f00f1
noncomputable def c3068S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3068t⟩
theorem c3068t_closed : every (GhostNGram.checkLocal c3068M c3068S 1) c3068t.values = true := by
  decide +kernel
noncomputable def c3068 : VerifiedNonhalting4 := ⟨c3068M,
  GhostNGram.check_neverHalts c3068M c3068S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3068t_closed)⟩
noncomputable def c3069M : Machine 4 := unpackMachine4 1310711437
noncomputable def c3069tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4c5cbbe6ec000a2ef9bb0002801aeec0f17006bbb04c5c01aeec0f172ef9bb03c52000e6b2299800048c000e000e251334800018000000000600f14800018001e2000123131480039ac
noncomputable def c3069tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3df378e43c537cde390f148d778e48a639be53700038d778e44c5235de390078aef94dc8a62bbe5370078806b4dc4c5d9be6ec000a66f9bb08a6201ad370078e6f94dc
noncomputable def c3069tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1037074144176) c3069tll c3069tlr
noncomputable def c3069trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x66f9382000e01ad9180000065382000035df3440005f37cd10000bbe4e0a2988d77cb901e37cdf2e629980035a50000000ca0407880035a501e235df2e6298df37cb9
noncomputable def c3069trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x78df2c7278a637cb1c9c0788d6c727000035b287c0005f2ca1f8a6235b1c9d314e6f96463c5201ad938003e6f96463c52bbe5919314aef96463c539be5919314806b64e
noncomputable def c3069tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 988780102) c3069trl c3069trr
noncomputable def c3069t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1311272827108) c3069tl c3069tr
noncomputable def c3069S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be577cdf371aee01ac0018000), (unpackWindows 7 3 5 0x114ce29880f14c5278a40038000), c3069t⟩
theorem c3069tll_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tll.values = true := by
  decide +kernel
theorem c3069tlr_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tlr.values = true := by
  decide +kernel
theorem c3069tl_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1037074144176) c3069tll c3069tlr (by decide +kernel) c3069tll_closed c3069tlr_closed
theorem c3069trl_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069trl.values = true := by
  decide +kernel
theorem c3069trr_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069trr.values = true := by
  decide +kernel
theorem c3069tr_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 988780102) c3069trl c3069trr (by decide +kernel) c3069trl_closed c3069trr_closed
theorem c3069t_closed : every (GhostNGram.checkLocal c3069M c3069S 2) c3069t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1311272827108) c3069tl c3069tr (by decide +kernel) c3069tl_closed c3069tr_closed
noncomputable def c3069 : VerifiedNonhalting4 := ⟨c3069M,
  GhostNGram.check_neverHalts c3069M c3069S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3069t_closed)⟩
noncomputable def c3070M : Machine 4 := unpackMachine4 2590711437
noncomputable def c3070tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc7c3f1003c4f3fcfcff003f1fc3f030fc3c3f0f03c000c3f030fc0f033fc
noncomputable def c3070tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff0fffc3c0f0f3cf3bf3ce0fc3cfff2fffc80ff2fc3f403f20ffc833ce
noncomputable def c3070t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3070tl c3070tr
noncomputable def c3070S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3070t⟩
theorem c3070tl_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tl.values = true := by
  decide +kernel
theorem c3070tr_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070tr.values = true := by
  decide +kernel
theorem c3070t_closed : every (GhostNGram.checkLocal c3070M c3070S 2) c3070t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3070tl c3070tr (by decide +kernel) c3070tl_closed c3070tr_closed
noncomputable def c3070 : VerifiedNonhalting4 := ⟨c3070M,
  GhostNGram.check_neverHalts c3070M c3070S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3070t_closed)⟩
noncomputable def c3071M : Machine 4 := unpackMachine4 3870711437
noncomputable def c3071t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f3c3f403f20cf3830fc000c3f0303c0f000f1
noncomputable def c3071S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3071t⟩
theorem c3071t_closed : every (GhostNGram.checkLocal c3071M c3071S 2) c3071t.values = true := by
  decide +kernel
noncomputable def c3071 : VerifiedNonhalting4 := ⟨c3071M,
  GhostNGram.check_neverHalts c3071M c3071S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3071t_closed)⟩
noncomputable def c3072M : Machine 4 := unpackMachine4 7710711437
noncomputable def c3072tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf3fff03c0f0fc3cff0c3ff30000c3f030030c3f3f0
noncomputable def c3072tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0f00fc833ce0ff38fcfd0f3f000f13c3f4fffd
noncomputable def c3072t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c3072tl c3072tr
noncomputable def c3072S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c3072t⟩
theorem c3072tl_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tl.values = true := by
  decide +kernel
theorem c3072tr_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072tr.values = true := by
  decide +kernel
theorem c3072t_closed : every (GhostNGram.checkLocal c3072M c3072S 2) c3072t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c3072tl c3072tr (by decide +kernel) c3072tl_closed c3072tr_closed
noncomputable def c3072 : VerifiedNonhalting4 := ⟨c3072M,
  GhostNGram.check_neverHalts c3072M c3072S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3072t_closed)⟩
noncomputable def c3073M : Machine 4 := unpackMachine4 10270711437
noncomputable def c3073tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cfc3c0f0ff3c0c3f3f3f0000c3f0300fcc3fff0
noncomputable def c3073tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3c33ce0ff380c323c3f40cfd3fff403f2
noncomputable def c3073t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3073tl c3073tr
noncomputable def c3073S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3073t⟩
theorem c3073tl_closed : every (GhostNGram.checkLocal c3073M c3073S 2) c3073tl.values = true := by
  decide +kernel
theorem c3073tr_closed : every (GhostNGram.checkLocal c3073M c3073S 2) c3073tr.values = true := by
  decide +kernel
theorem c3073t_closed : every (GhostNGram.checkLocal c3073M c3073S 2) c3073t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3073tl c3073tr (by decide +kernel) c3073tl_closed c3073tr_closed
noncomputable def c3073 : VerifiedNonhalting4 := ⟨c3073M,
  GhostNGram.check_neverHalts c3073M c3073S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3073t_closed)⟩
noncomputable def c3074M : Machine 4 := unpackMachine4 14110711437
noncomputable def c3074tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x4cdebbe6ec000aaef9bb0002a01aeec0f37806bbb04cde01aeec0f37aef9bb03cd2000e6b2699800048c000e000e251334800018000000000600f14800018001e2000123133480039ac
noncomputable def c3074tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3df379e43cd37cde790f348d779e49a679be53700038d779e44cd235de790079aef94dc9a66bbe5370079806b4dc4cdf9be6ec000ae6f9bb09a6601ad370079e6f94dc
noncomputable def c3074tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1045798296496) c3074tll c3074tlr
noncomputable def c3074trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x66f9382000e01ad9180000065382000035df3540005f37cd50000bbe4e0a6998d77cbd01e77cdf2f669980035a50000000ca0407880035a501e635df2f6699df37cbd
noncomputable def c3074trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x79df2c7a79a677cb1e9c0798d6c7a7000035b2a7c0005f2ca9f9a6635b1e9c003e6f964e3cd39be5938f34aef964e4cd201ad938003aef964e4cd2bbe5939334e6f964e
noncomputable def c3074tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1044885452366) c3074trl c3074trr
noncomputable def c3074t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1319862761956) c3074tl c3074tr
noncomputable def c3074S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x19be577cdf371aee01ac0018000), (unpackWindows 7 3 5 0x134cc07980f14cd279a40038000), c3074t⟩
theorem c3074tll_closed : every (GhostNGram.checkLocal c3074M c3074S 2) c3074tll.values = true := by
  decide +kernel
theorem c3074tlr_closed : every (GhostNGram.checkLocal c3074M c3074S 2) c3074tlr.values = true := by
  decide +kernel
theorem c3074tl_closed : every (GhostNGram.checkLocal c3074M c3074S 2) c3074tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1045798296496) c3074tll c3074tlr (by decide +kernel) c3074tll_closed c3074tlr_closed
theorem c3074trl_closed : every (GhostNGram.checkLocal c3074M c3074S 2) c3074trl.values = true := by
  decide +kernel
theorem c3074trr_closed : every (GhostNGram.checkLocal c3074M c3074S 2) c3074trr.values = true := by
  decide +kernel
theorem c3074tr_closed : every (GhostNGram.checkLocal c3074M c3074S 2) c3074tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1044885452366) c3074trl c3074trr (by decide +kernel) c3074trl_closed c3074trr_closed
theorem c3074t_closed : every (GhostNGram.checkLocal c3074M c3074S 2) c3074t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1319862761956) c3074tl c3074tr (by decide +kernel) c3074tl_closed c3074tr_closed
noncomputable def c3074 : VerifiedNonhalting4 := ⟨c3074M,
  GhostNGram.check_neverHalts c3074M c3074S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3074t_closed)⟩
noncomputable def c3075M : Machine 4 := unpackMachine4 16670711437
noncomputable def c3075tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f7f0fc003c4f0fdfc0f030fc000c3f0303c0f0f0fc
noncomputable def c3075tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffcfc0f3f0fcfcff3f0cf38f3ce0cfc8f3f2fcfcbf3ce
noncomputable def c3075t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3075tl c3075tr
noncomputable def c3075S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3075t⟩
theorem c3075tl_closed : every (GhostNGram.checkLocal c3075M c3075S 2) c3075tl.values = true := by
  decide +kernel
theorem c3075tr_closed : every (GhostNGram.checkLocal c3075M c3075S 2) c3075tr.values = true := by
  decide +kernel
theorem c3075t_closed : every (GhostNGram.checkLocal c3075M c3075S 2) c3075t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3075tl c3075tr (by decide +kernel) c3075tl_closed c3075tr_closed
noncomputable def c3075 : VerifiedNonhalting4 := ⟨c3075M,
  GhostNGram.check_neverHalts c3075M c3075S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3075t_closed)⟩
noncomputable def c3076M : Machine 4 := unpackMachine4 21790711437
noncomputable def c3076t : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3cfc33ce0ff38fffd033c4f0fd00fc83cfc3fcf030fcfffc00030fc0c3f3f03c0f000f1
noncomputable def c3076S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3076t⟩
theorem c3076t_closed : every (GhostNGram.checkLocal c3076M c3076S 2) c3076t.values = true := by
  decide +kernel
noncomputable def c3076 : VerifiedNonhalting4 := ⟨c3076M,
  GhostNGram.check_neverHalts c3076M c3076S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3076t_closed)⟩
noncomputable def c3077M : Machine 4 := unpackMachine4 1342711437
noncomputable def c3077t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f3cf0fd00fc833fe0c3f003fc000c3f0303c0f000f1
noncomputable def c3077S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3077t⟩
theorem c3077t_closed : every (GhostNGram.checkLocal c3077M c3077S 2) c3077t.values = true := by
  decide +kernel
noncomputable def c3077 : VerifiedNonhalting4 := ⟨c3077M,
  GhostNGram.check_neverHalts c3077M c3077S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3077t_closed)⟩
noncomputable def c3078M : Machine 4 := unpackMachine4 2622711437
noncomputable def c3078tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3f403fd003c4f3fcfcff0f0fdfc3f030fc3c3f0f03c000c3f030fc0f033fc
noncomputable def c3078tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffcffff3c0fcf3cffbf3fe0ff3cfff2fffc80ff2f0ff403f20ffc833fe
noncomputable def c3078t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c3078tl c3078tr
noncomputable def c3078S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3078t⟩
theorem c3078tl_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078tl.values = true := by
  decide +kernel
theorem c3078tr_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078tr.values = true := by
  decide +kernel
theorem c3078t_closed : every (GhostNGram.checkLocal c3078M c3078S 2) c3078t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c3078tl c3078tr (by decide +kernel) c3078tl_closed c3078tr_closed
noncomputable def c3078 : VerifiedNonhalting4 := ⟨c3078M,
  GhostNGram.check_neverHalts c3078M c3078S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3078t_closed)⟩
noncomputable def c3079M : Machine 4 := unpackMachine4 7742711437
noncomputable def c3079tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3f0f03c3fcf3f3f0000c3f03003cc3fff0
noncomputable def c3079tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3c33fe0fff8fffd003c40cf13c3f403f2
noncomputable def c3079t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15612) c3079tl c3079tr
noncomputable def c3079S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0xf0c0), c3079t⟩
theorem c3079tl_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079tl.values = true := by
  decide +kernel
theorem c3079tr_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079tr.values = true := by
  decide +kernel
theorem c3079t_closed : every (GhostNGram.checkLocal c3079M c3079S 2) c3079t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15612) c3079tl c3079tr (by decide +kernel) c3079tl_closed c3079tr_closed
noncomputable def c3079 : VerifiedNonhalting4 := ⟨c3079M,
  GhostNGram.check_neverHalts c3079M c3079S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3079t_closed)⟩
noncomputable def c3080M : Machine 4 := unpackMachine4 14142711437
noncomputable def c3080tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff3f0fc0cff0f3fcfc0f030fc000c3f0303c0f0f0fc
noncomputable def c3080tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffffc0fff0fffcffff0cff8f3fe3c3f7f0fd00fcbf3fe
noncomputable def c3080t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c3080tl c3080tr
noncomputable def c3080S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3080t⟩
theorem c3080tl_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tl.values = true := by
  decide +kernel
theorem c3080tr_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080tr.values = true := by
  decide +kernel
theorem c3080t_closed : every (GhostNGram.checkLocal c3080M c3080S 2) c3080t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c3080tl c3080tr (by decide +kernel) c3080tl_closed c3080tr_closed
noncomputable def c3080 : VerifiedNonhalting4 := ⟨c3080M,
  GhostNGram.check_neverHalts c3080M c3080S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3080t_closed)⟩
noncomputable def c3081M : Machine 4 := unpackMachine4 16702711437
noncomputable def c3081t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff3c3f403f20cff830fc000c3f0303c0f000f1
noncomputable def c3081S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3081t⟩
theorem c3081t_closed : every (GhostNGram.checkLocal c3081M c3081S 2) c3081t.values = true := by
  decide +kernel
noncomputable def c3081 : VerifiedNonhalting4 := ⟨c3081M,
  GhostNGram.check_neverHalts c3081M c3081S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3081t_closed)⟩
noncomputable def c3082M : Machine 4 := unpackMachine4 20542711437
noncomputable def c3082tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfff0fffcfcff033fc3cff00ffc3c3f3f03c0c3f00ff0000c3f0303c0f3f0fc
noncomputable def c3082tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xffffffffc0fff3cffbf3fe0fffc03f203fc8f0fd003c40ff1fc3f433fe
noncomputable def c3082t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c3082tl c3082tr
noncomputable def c3082S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3082t⟩
theorem c3082tl_closed : every (GhostNGram.checkLocal c3082M c3082S 2) c3082tl.values = true := by
  decide +kernel
theorem c3082tr_closed : every (GhostNGram.checkLocal c3082M c3082S 2) c3082tr.values = true := by
  decide +kernel
theorem c3082t_closed : every (GhostNGram.checkLocal c3082M c3082S 2) c3082t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c3082tl c3082tr (by decide +kernel) c3082tl_closed c3082tr_closed
noncomputable def c3082 : VerifiedNonhalting4 := ⟨c3082M,
  GhostNGram.check_neverHalts c3082M c3082S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3082t_closed)⟩
noncomputable def c3083M : Machine 4 := unpackMachine4 21822711437
noncomputable def c3083tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x279b80039ac000e000e250003adb58948e6e000e6b0078800048c00000000600f148000180bcd20000603379800048c
noncomputable def c3083tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x78bd6dcd4cde635b72f3379bd6dcbc01e235b7350f1cb5ebbb49e6eb6be6b0f1c806bbb4bcf201aeed2f3cb5ebbb4
noncomputable def c3083tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446971304364) c3083tll c3083tlr
noncomputable def c3083trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b5eb6c600000194e0800036a5382000e01adb18078adaf5e50000b6d4a0407880035a5cde6000d697379adaf5e5
noncomputable def c3083trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2f3cbd6d7df3c7235b5f7ef3c8d6d7df3c72f5b5f7c0000d6da9f9e6e01adb3a39bb5eb6ce9e6ed7adb380003d6da9f
noncomputable def c3083tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2446923839182) c3083trl c3083trr
noncomputable def c3083t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3083tl c3083tr
noncomputable def c3083S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x5b6ab6bdeb68d6d6bd601ac0018000), (unpackWindows 8 3 5 0xbcf278e679bc737cde603c40038000), c3083t⟩
theorem c3083tll_closed : every (GhostNGram.checkLocal c3083M c3083S 2) c3083tll.values = true := by
  decide +kernel
theorem c3083tlr_closed : every (GhostNGram.checkLocal c3083M c3083S 2) c3083tlr.values = true := by
  decide +kernel
theorem c3083tl_closed : every (GhostNGram.checkLocal c3083M c3083S 2) c3083tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446971304364) c3083tll c3083tlr (by decide +kernel) c3083tll_closed c3083tlr_closed
theorem c3083trl_closed : every (GhostNGram.checkLocal c3083M c3083S 2) c3083trl.values = true := by
  decide +kernel
theorem c3083trr_closed : every (GhostNGram.checkLocal c3083M c3083S 2) c3083trr.values = true := by
  decide +kernel
theorem c3083tr_closed : every (GhostNGram.checkLocal c3083M c3083S 2) c3083tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2446923839182) c3083trl c3083trr (by decide +kernel) c3083trl_closed c3083trr_closed
theorem c3083t_closed : every (GhostNGram.checkLocal c3083M c3083S 2) c3083t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3083tl c3083tr (by decide +kernel) c3083tl_closed c3083tr_closed
noncomputable def c3083 : VerifiedNonhalting4 := ⟨c3083M,
  GhostNGram.check_neverHalts c3083M c3083S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3083t_closed)⟩
noncomputable def c3084M : Machine 4 := unpackMachine4 23102711437
noncomputable def c3084tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xcdf201aeed0f9b80039acbe6e000e6b007c806bbb401e20001233379800048c00000000600f148000180bcd200006000038003894
noncomputable def c3084tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x3b5edcd43e6ed7b72f2f9bb5edcbc000e35b7350f9b8d6dcbccdf2b6beed007cbdafbb4cdf2f6beed2f9b8d6dcbc
noncomputable def c3084tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 33468119988) c3084tll c3084tlr
noncomputable def c3084trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3e6eb6bdb98f9b806b6cebe6e01adb38003adaf6e60000b6d4e080003db538201e2000d69737980035a500000194e08003806b6c6
noncomputable def c3084trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x337cb5ed7df01f235b5f7f37c8d6d7df01f2d7b5f7c0000d6da9f000ef6bdb98f9bbdaf6e6be6ef6bdb9800035eda9f
noncomputable def c3084tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3271605024486) c3084trl c3084trr
noncomputable def c3084t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12929) c3084tl c3084tr
noncomputable def c3084S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0xf6bd6d7b5ed1ada01ac0018000), (unpackWindows 8 3 5 0xcdf203e6f9b9f37cde603c40038000), c3084t⟩
theorem c3084tll_closed : every (GhostNGram.checkLocal c3084M c3084S 2) c3084tll.values = true := by
  decide +kernel
theorem c3084tlr_closed : every (GhostNGram.checkLocal c3084M c3084S 2) c3084tlr.values = true := by
  decide +kernel
theorem c3084tl_closed : every (GhostNGram.checkLocal c3084M c3084S 2) c3084tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 33468119988) c3084tll c3084tlr (by decide +kernel) c3084tll_closed c3084tlr_closed
theorem c3084trl_closed : every (GhostNGram.checkLocal c3084M c3084S 2) c3084trl.values = true := by
  decide +kernel
theorem c3084trr_closed : every (GhostNGram.checkLocal c3084M c3084S 2) c3084trr.values = true := by
  decide +kernel
theorem c3084tr_closed : every (GhostNGram.checkLocal c3084M c3084S 2) c3084tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3271605024486) c3084trl c3084trr (by decide +kernel) c3084trl_closed c3084trr_closed
theorem c3084t_closed : every (GhostNGram.checkLocal c3084M c3084S 2) c3084t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12929) c3084tl c3084tr (by decide +kernel) c3084tl_closed c3084tr_closed
noncomputable def c3084 : VerifiedNonhalting4 := ⟨c3084M,
  GhostNGram.check_neverHalts c3084M c3084S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3084t_closed)⟩
noncomputable def c3085M : Machine 4 := unpackMachine4 1281919437
noncomputable def c3085tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3c4cfcf3f00f1f0f00fc00c3c3030f30fc
noncomputable def c3085tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3cff2f3f43f2cfcbff2
noncomputable def c3085t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c3085tl c3085tr
noncomputable def c3085S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3085t⟩
theorem c3085tl_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tl.values = true := by
  decide +kernel
theorem c3085tr_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085tr.values = true := by
  decide +kernel
theorem c3085t_closed : every (GhostNGram.checkLocal c3085M c3085S 1) c3085t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c3085tl c3085tr (by decide +kernel) c3085tl_closed c3085tr_closed
noncomputable def c3085 : VerifiedNonhalting4 := ⟨c3085M,
  GhostNGram.check_neverHalts c3085M c3085S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3085t_closed)⟩
noncomputable def c3086M : Machine 4 := unpackMachine4 2945919437
noncomputable def c3086tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfff3cfc3ff3f3c0cf0f3c33f3ff0f3c0ff0fcc0030f0c033033c3c3c
noncomputable def c3086tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf3f0c3f20f0ffc33ff43fdcff4cfd03f70fdf3f7ffd
noncomputable def c3086t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c3086tl c3086tr
noncomputable def c3086S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3086t⟩
theorem c3086tl_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086tl.values = true := by
  decide +kernel
theorem c3086tr_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086tr.values = true := by
  decide +kernel
theorem c3086t_closed : every (GhostNGram.checkLocal c3086M c3086S 1) c3086t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c3086tl c3086tr (by decide +kernel) c3086tl_closed c3086tr_closed
noncomputable def c3086 : VerifiedNonhalting4 := ⟨c3086M,
  GhostNGram.check_neverHalts c3086M c3086S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3086t_closed)⟩
noncomputable def c3087M : Machine 4 := unpackMachine4 3009919437
noncomputable def c3087tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33f3c3c3cf3f3cf3c3ff000c3c30fcc0c3c
noncomputable def c3087tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcf433dccf4f3d03c403d3ff3ffc0cc703d
noncomputable def c3087tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3087tll c3087tlr
noncomputable def c3087trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fffd03c83f20ff73fdc3f4cfdf3f4ffd
noncomputable def c3087trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3fccf0f3cfcfff0c0cff30c3c33f0cccf
noncomputable def c3087tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3267) c3087trl c3087trr
noncomputable def c3087t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c3087tl c3087tr
noncomputable def c3087S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3087t⟩
theorem c3087tll_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087tll.values = true := by
  decide +kernel
theorem c3087tlr_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087tlr.values = true := by
  decide +kernel
theorem c3087tl_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3087tll c3087tlr (by decide +kernel) c3087tll_closed c3087tlr_closed
theorem c3087trl_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087trl.values = true := by
  decide +kernel
theorem c3087trr_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087trr.values = true := by
  decide +kernel
theorem c3087tr_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3267) c3087trl c3087trr (by decide +kernel) c3087trl_closed c3087trr_closed
theorem c3087t_closed : every (GhostNGram.checkLocal c3087M c3087S 1) c3087t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c3087tl c3087tr (by decide +kernel) c3087tl_closed c3087tr_closed
noncomputable def c3087 : VerifiedNonhalting4 := ⟨c3087M,
  GhostNGram.check_neverHalts c3087M c3087S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3087t_closed)⟩
noncomputable def c3088M : Machine 4 := unpackMachine4 3585919437
noncomputable def c3088tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc40fd3ff3ffc03c4cfcf3f03f000c3c30f0f03fc
noncomputable def c3088tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cff3ffcc3cfcff43f233f7cfd0ff43f3
noncomputable def c3088t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c3088tl c3088tr
noncomputable def c3088S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3088t⟩
theorem c3088tl_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088tl.values = true := by
  decide +kernel
theorem c3088tr_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088tr.values = true := by
  decide +kernel
theorem c3088t_closed : every (GhostNGram.checkLocal c3088M c3088S 1) c3088t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c3088tl c3088tr (by decide +kernel) c3088tl_closed c3088tr_closed
noncomputable def c3088 : VerifiedNonhalting4 := ⟨c3088M,
  GhostNGram.check_neverHalts c3088M c3088S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3088t_closed)⟩
noncomputable def c3089M : Machine 4 := unpackMachine4 3649919437
noncomputable def c3089tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f4cfd03c43f103f7cfc3ff3c3c00c3c3033f3ffc
noncomputable def c3089tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3cff3ffcc3cffff43f20ff73fd3ff43f3
noncomputable def c3089t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c3089tl c3089tr
noncomputable def c3089S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c3089t⟩
theorem c3089tl_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tl.values = true := by
  decide +kernel
theorem c3089tr_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089tr.values = true := by
  decide +kernel
theorem c3089t_closed : every (GhostNGram.checkLocal c3089M c3089S 1) c3089t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c3089tl c3089tr (by decide +kernel) c3089tl_closed c3089tr_closed
noncomputable def c3089 : VerifiedNonhalting4 := ⟨c3089M,
  GhostNGram.check_neverHalts c3089M c3089S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3089t_closed)⟩
noncomputable def c3090M : Machine 4 := unpackMachine4 3864319437
noncomputable def c3090tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfff0ff3c0f3f0fcfc3f0f0000c3f0303c3c0fcf0
noncomputable def c3090tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33310c3f03cfc00cc43f3c3c0f0333c3ccf0ff3c
noncomputable def c3090tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262128) c3090tll c3090tlr
noncomputable def c3090trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f20fff4fffd033c833fd0fcc400f13c3f4f3fd
noncomputable def c3090trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf33f3833cf03f3cc3ce03338ccce00f380fce
noncomputable def c3090tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49358) c3090trl c3090trr
noncomputable def c3090t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3889) c3090tl c3090tr
noncomputable def c3090S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 3 3 2 0xf0c0), c3090t⟩
theorem c3090tll_closed : every (GhostNGram.checkLocal c3090M c3090S 2) c3090tll.values = true := by
  decide +kernel
theorem c3090tlr_closed : every (GhostNGram.checkLocal c3090M c3090S 2) c3090tlr.values = true := by
  decide +kernel
theorem c3090tl_closed : every (GhostNGram.checkLocal c3090M c3090S 2) c3090tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262128) c3090tll c3090tlr (by decide +kernel) c3090tll_closed c3090tlr_closed
theorem c3090trl_closed : every (GhostNGram.checkLocal c3090M c3090S 2) c3090trl.values = true := by
  decide +kernel
theorem c3090trr_closed : every (GhostNGram.checkLocal c3090M c3090S 2) c3090trr.values = true := by
  decide +kernel
theorem c3090tr_closed : every (GhostNGram.checkLocal c3090M c3090S 2) c3090tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49358) c3090trl c3090trr (by decide +kernel) c3090trl_closed c3090trr_closed
theorem c3090t_closed : every (GhostNGram.checkLocal c3090M c3090S 2) c3090t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3889) c3090tl c3090tr (by decide +kernel) c3090tl_closed c3090tr_closed
noncomputable def c3090 : VerifiedNonhalting4 := ⟨c3090M,
  GhostNGram.check_neverHalts c3090M c3090S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3090t_closed)⟩
noncomputable def c3091M : Machine 4 := unpackMachine4 3877119437
noncomputable def c3091tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f40f1c3c4cfdf0f0cfc00c3c3030f3cfc
noncomputable def c3091tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf0f3f3cf3f3c0fecfc8ff2ffcb0fe
noncomputable def c3091t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3091tl c3091tr
noncomputable def c3091S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3091t⟩
theorem c3091tl_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091tl.values = true := by
  decide +kernel
theorem c3091tr_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091tr.values = true := by
  decide +kernel
theorem c3091t_closed : every (GhostNGram.checkLocal c3091M c3091S 1) c3091t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3091tl c3091tr (by decide +kernel) c3091tl_closed c3091tr_closed
noncomputable def c3091 : VerifiedNonhalting4 := ⟨c3091M,
  GhostNGram.check_neverHalts c3091M c3091S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3091t_closed)⟩
noncomputable def c3092M : Machine 4 := unpackMachine4 3880319437
noncomputable def c3092tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf3f43f2c3c4c3d33f7cfc30c7c3c00c3c3033f00f1
noncomputable def c3092tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf03fb0fe3fcbff200f80cf
noncomputable def c3092t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3092tl c3092tr
noncomputable def c3092S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3092t⟩
theorem c3092tl_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tl.values = true := by
  decide +kernel
theorem c3092tr_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092tr.values = true := by
  decide +kernel
theorem c3092t_closed : every (GhostNGram.checkLocal c3092M c3092S 1) c3092t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3092tl c3092tr (by decide +kernel) c3092tl_closed c3092tr_closed
noncomputable def c3092 : VerifiedNonhalting4 := ⟨c3092M,
  GhostNGram.check_neverHalts c3092M c3092S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3092t_closed)⟩
noncomputable def c3093M : Machine 4 := unpackMachine4 3883519437
noncomputable def c3093tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cb0f133f7cfd33f3cfc00c3c30f0f00f1
noncomputable def c3093tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf30f80fecfc8ff2ffcb0fe
noncomputable def c3093t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3093tl c3093tr
noncomputable def c3093S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3093t⟩
theorem c3093tl_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tl.values = true := by
  decide +kernel
theorem c3093tr_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093tr.values = true := by
  decide +kernel
theorem c3093t_closed : every (GhostNGram.checkLocal c3093M c3093S 1) c3093t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3093tl c3093tr (by decide +kernel) c3093tl_closed c3093tr_closed
noncomputable def c3093 : VerifiedNonhalting4 := ⟨c3093M,
  GhostNGram.check_neverHalts c3093M c3093S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3093t_closed)⟩
noncomputable def c3094M : Machine 4 := unpackMachine4 3896319437
noncomputable def c3094tll : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3c6f11cf2dbcc3c6f100003bcc8def100003bcc8de37cb679bb48de3700e79bb4bde3700e79bb4bde37cb679bb4000071cf35894bde370000048c0000700003894000f10000048c000000000018001e2900000180bc6e9000001808de370000048c000076cf35894
noncomputable def c3094tlr : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0x3c6f100073cb9bde37000035a50000700073cb9000f1000035a5000001cf35281000006cf352818de37000035a5bc6f79e5b38e4bc6f7000738e401e379e5b38e4000f1cb679bd43c6f16cf2dbcc8def16cf2dbcc000f100e79bd401e37000738e40000000003281
noncomputable def c3094tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2496926967847884) c3094tll c3094tlr
noncomputable def c3094trl : GhostNGram.LocalTree 4 := unpackTree4 4 5 5 16 0xbde2e000039ae000ee000039ae8de2e000039ae0000000e79a9e0000000065382000009e6a538200000cb679a9e8de376cf2d5ddbde371cf2d5dd000f16cf2d5dd000f11cf2d5dd000079e5b3cb93c6f19e5b3cb98def19e5b3cb98de371cf2d5ddbde376cf2d5dd
noncomputable def c3094trr : GhostNGram.LocalTree 4 := unpackTree4 4 5 4 15 0x8def19e5ab75f8def10006b75f3c6f19e5ab75f000079e5ab747bc6f7cb6796c6000070006b7473c6f10006b75fbc6f700e796c6bde2e6cf2d9ae01e3700e796c6000ee6cf2d9ae8de2e1cf2d9aebde2e1cf2d9ae8de2e6cf2d9ae01e37cb6796c6
noncomputable def c3094tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 1022687893934) c3094trl c3094trr
noncomputable def c3094t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 5 2496926482644153) c3094tl c3094tr
noncomputable def c3094S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 4 5 0xcb67900e796cf351cf359e5b3000736cf2d1cf2d0000300000), (unpackWindows 9 4 5 0xbc6f7bde378de3701e378def13c6f1000f10000700000), c3094t⟩
theorem c3094tll_closed : every (GhostNGram.checkLocal c3094M c3094S 3) c3094tll.values = true := by
  decide +kernel
theorem c3094tlr_closed : every (GhostNGram.checkLocal c3094M c3094S 3) c3094tlr.values = true := by
  decide +kernel
theorem c3094tl_closed : every (GhostNGram.checkLocal c3094M c3094S 3) c3094tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2496926967847884) c3094tll c3094tlr (by decide +kernel) c3094tll_closed c3094tlr_closed
theorem c3094trl_closed : every (GhostNGram.checkLocal c3094M c3094S 3) c3094trl.values = true := by
  decide +kernel
theorem c3094trr_closed : every (GhostNGram.checkLocal c3094M c3094S 3) c3094trr.values = true := by
  decide +kernel
theorem c3094tr_closed : every (GhostNGram.checkLocal c3094M c3094S 3) c3094tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 1022687893934) c3094trl c3094trr (by decide +kernel) c3094trl_closed c3094trr_closed
theorem c3094t_closed : every (GhostNGram.checkLocal c3094M c3094S 3) c3094t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 5 2496926482644153) c3094tl c3094tr (by decide +kernel) c3094tl_closed c3094tr_closed
noncomputable def c3094 : VerifiedNonhalting4 := ⟨c3094M,
  GhostNGram.check_neverHalts c3094M c3094S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3094t_closed)⟩
noncomputable def c3095M : Machine 4 := unpackMachine4 3899519437
noncomputable def c3095t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3c0fe3fcbff2c3fbcfd03c4cfd33f0030f0c3c3cf3f03f2
noncomputable def c3095S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c3095t⟩
theorem c3095t_closed : every (GhostNGram.checkLocal c3095M c3095S 1) c3095t.values = true := by
  decide +kernel
noncomputable def c3095 : VerifiedNonhalting4 := ⟨c3095M,
  GhostNGram.check_neverHalts c3095M c3095S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3095t_closed)⟩
noncomputable def c3096M : Machine 4 := unpackMachine4 5185919437
noncomputable def c3096tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f133f7cfd33f3cfc00c3c30f0f00f1
noncomputable def c3096tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cf3fcbff2000f0cf
noncomputable def c3096t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3096tl c3096tr
noncomputable def c3096S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3096t⟩
theorem c3096tl_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096tl.values = true := by
  decide +kernel
theorem c3096tr_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096tr.values = true := by
  decide +kernel
theorem c3096t_closed : every (GhostNGram.checkLocal c3096M c3096S 1) c3096t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3096tl c3096tr (by decide +kernel) c3096tl_closed c3096tr_closed
noncomputable def c3096 : VerifiedNonhalting4 := ⟨c3096M,
  GhostNGram.check_neverHalts c3096M c3096S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3096t_closed)⟩
noncomputable def c3097M : Machine 4 := unpackMachine4 5505919437
noncomputable def c3097tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0fdf03c4f0fdc03c7f0fc003c4c0f1cc3f3f03c0c3f3f030000c300303c0f0f0fc
noncomputable def c3097tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f3cfccf3cf3cff033f000f3033c33cffcfcb33f23cfcbc3f2c0fc8c3f20cfc80003
noncomputable def c3097t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3097tl c3097tr
noncomputable def c3097S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3097t⟩
theorem c3097tl_closed : every (GhostNGram.checkLocal c3097M c3097S 2) c3097tl.values = true := by
  decide +kernel
theorem c3097tr_closed : every (GhostNGram.checkLocal c3097M c3097S 2) c3097tr.values = true := by
  decide +kernel
theorem c3097t_closed : every (GhostNGram.checkLocal c3097M c3097S 2) c3097t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3097tl c3097tr (by decide +kernel) c3097tl_closed c3097tr_closed
noncomputable def c3097 : VerifiedNonhalting4 := ⟨c3097M,
  GhostNGram.check_neverHalts c3097M c3097S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3097t_closed)⟩
noncomputable def c3098M : Machine 4 := unpackMachine4 5569919437
noncomputable def c3098tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cb0f233f40f1c3c7cfd00c4cfcf3f0c3c00c3c30f0f3031
noncomputable def c3098tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3cf033f0cfcf3fff2000f3f2f3c83f23fc800f
noncomputable def c3098t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c3098tl c3098tr
noncomputable def c3098S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3098t⟩
theorem c3098tl_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tl.values = true := by
  decide +kernel
theorem c3098tr_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098tr.values = true := by
  decide +kernel
theorem c3098t_closed : every (GhostNGram.checkLocal c3098M c3098S 1) c3098t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c3098tl c3098tr (by decide +kernel) c3098tl_closed c3098tr_closed
noncomputable def c3098 : VerifiedNonhalting4 := ⟨c3098M,
  GhostNGram.check_neverHalts c3098M c3098S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3098t_closed)⟩
noncomputable def c3099M : Machine 4 := unpackMachine4 5633919437
noncomputable def c3099tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x3b7ddf7e007edf77df8653a0ddf7e000e8377df801fa0ddf7e314e8377df8000e0ddf68194e8000da0853a0003680079800058c00000000600f358000180000e000e650003df77da0
noncomputable def c3099tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x6ee8382a3280023ac818a6efbbf5000fbbeefd68ca6efbbf500000194e0a8ca001bbf53c28006efd40006efbb9dc53b7ddf7e0000000328101e6000deb40006efbbf5
noncomputable def c3099tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1739159207416) c3099tll c3099tlr
noncomputable def c3099trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x19460377f53c5180ddfd4c0780003a3f3c28000183c0005f77c1f000e01be13d94600004038518000100c003eefeec2a329bbfbac818a6efeeb20001bbfbb880005f77403
noncomputable def c3099trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x28ca5f7766f06297ddd9be8ca037766f0031bbee97e8ca000066f06280ddd9bf146001ba5f6519bbee97c00c5f77f5365197ddfd4f1465f77f536518006e97f1466efba5f
noncomputable def c3099tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32215891795) c3099trl c3099trr
noncomputable def c3099t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1033476542130) c3099tl c3099tr
noncomputable def c3099S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x377d801bbeee0ddc0018000), (unpackWindows 10 3 5 0xc03143c29465007980f0c518ca300038000), c3099t⟩
theorem c3099tll_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tll.values = true := by
  decide +kernel
theorem c3099tlr_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tlr.values = true := by
  decide +kernel
theorem c3099tl_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1739159207416) c3099tll c3099tlr (by decide +kernel) c3099tll_closed c3099tlr_closed
theorem c3099trl_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099trl.values = true := by
  decide +kernel
theorem c3099trr_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099trr.values = true := by
  decide +kernel
theorem c3099tr_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32215891795) c3099trl c3099trr (by decide +kernel) c3099trl_closed c3099trr_closed
theorem c3099t_closed : every (GhostNGram.checkLocal c3099M c3099S 2) c3099t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1033476542130) c3099tl c3099tr (by decide +kernel) c3099tl_closed c3099tr_closed
noncomputable def c3099 : VerifiedNonhalting4 := ⟨c3099M,
  GhostNGram.check_neverHalts c3099M c3099S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3099t_closed)⟩
noncomputable def c3100M : Machine 4 := unpackMachine4 5953919437
noncomputable def c3100tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc320fcb0f133f7cfd33f3cfc00c3c30f0f00f1
noncomputable def c3100tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cf3fcbff200cf0cf
noncomputable def c3100t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3100tl c3100tr
noncomputable def c3100S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3100t⟩
theorem c3100tl_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tl.values = true := by
  decide +kernel
theorem c3100tr_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100tr.values = true := by
  decide +kernel
theorem c3100t_closed : every (GhostNGram.checkLocal c3100M c3100S 1) c3100t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3100tl c3100tr (by decide +kernel) c3100tl_closed c3100tr_closed
noncomputable def c3100 : VerifiedNonhalting4 := ⟨c3100M,
  GhostNGram.check_neverHalts c3100M c3100S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3100t_closed)⟩
noncomputable def c3101M : Machine 4 := unpackMachine4 6145919437
noncomputable def c3101tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f030fccc3f0f0fcc03c0f03c000c3f030003c3f03c
noncomputable def c3101tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f703f130fc7c3f1003c700f1ccff0f3fcfcff003f1
noncomputable def c3101tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13308) c3101tll c3101tlr
noncomputable def c3101trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcffc8cff2f3fc83ff2f0fc80ff200fcb03f230fcb0ff2
noncomputable def c3101trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f3cf0cf3f33cf3cf3cc0cffffc80033c003fc0cf
noncomputable def c3101tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c3101trl c3101trr
noncomputable def c3101t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258301) c3101tl c3101tr
noncomputable def c3101S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3101t⟩
theorem c3101tll_closed : every (GhostNGram.checkLocal c3101M c3101S 2) c3101tll.values = true := by
  decide +kernel
theorem c3101tlr_closed : every (GhostNGram.checkLocal c3101M c3101S 2) c3101tlr.values = true := by
  decide +kernel
theorem c3101tl_closed : every (GhostNGram.checkLocal c3101M c3101S 2) c3101tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13308) c3101tll c3101tlr (by decide +kernel) c3101tll_closed c3101tlr_closed
theorem c3101trl_closed : every (GhostNGram.checkLocal c3101M c3101S 2) c3101trl.values = true := by
  decide +kernel
theorem c3101trr_closed : every (GhostNGram.checkLocal c3101M c3101S 2) c3101trr.values = true := by
  decide +kernel
theorem c3101tr_closed : every (GhostNGram.checkLocal c3101M c3101S 2) c3101tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c3101trl c3101trr (by decide +kernel) c3101trl_closed c3101trr_closed
theorem c3101t_closed : every (GhostNGram.checkLocal c3101M c3101S 2) c3101t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258301) c3101tl c3101tr (by decide +kernel) c3101tl_closed c3101tr_closed
noncomputable def c3101 : VerifiedNonhalting4 := ⟨c3101M,
  GhostNGram.check_neverHalts c3101M c3101S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3101t_closed)⟩
noncomputable def c3102M : Machine 4 := unpackMachine4 6209919437
noncomputable def c3102tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcb0f133f7cfd33f3cfc00c3c30f0f00f1
noncomputable def c3102tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff3c3cfcf3cfcf003c0cf3fcbff200cf0cf
noncomputable def c3102t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13298) c3102tl c3102tr
noncomputable def c3102S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3102t⟩
theorem c3102tl_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tl.values = true := by
  decide +kernel
theorem c3102tr_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102tr.values = true := by
  decide +kernel
theorem c3102t_closed : every (GhostNGram.checkLocal c3102M c3102S 1) c3102t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13298) c3102tl c3102tr (by decide +kernel) c3102tl_closed c3102tr_closed
noncomputable def c3102 : VerifiedNonhalting4 := ⟨c3102M,
  GhostNGram.check_neverHalts c3102M c3102S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3102t_closed)⟩
noncomputable def c3103M : Machine 4 := unpackMachine4 6273919437
noncomputable def c3103tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3cb0f2c3c4cfdf3f4cfcf3f0c3c00c3c30f0f00f1
noncomputable def c3103tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xfcfff3f0cf0f3f3cf00cc00fcfc8ff2ffc80cf
noncomputable def c3103t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3103tl c3103tr
noncomputable def c3103S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c3103t⟩
theorem c3103tl_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tl.values = true := by
  decide +kernel
theorem c3103tr_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103tr.values = true := by
  decide +kernel
theorem c3103t_closed : every (GhostNGram.checkLocal c3103M c3103S 1) c3103t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3103tl c3103tr (by decide +kernel) c3103tl_closed c3103tr_closed
noncomputable def c3103 : VerifiedNonhalting4 := ⟨c3103M,
  GhostNGram.check_neverHalts c3103M c3103S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3103t_closed)⟩
noncomputable def c3104M : Machine 4 := unpackMachine4 7745919437
noncomputable def c3104tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xcfcfcf00fc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3104tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f0fffd0fc83cf0ff4cfdf3f7ffc0ff0ffc03c4ffd
noncomputable def c3104t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3104tl c3104tr
noncomputable def c3104S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3104t⟩
theorem c3104tl_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tl.values = true := by
  decide +kernel
theorem c3104tr_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104tr.values = true := by
  decide +kernel
theorem c3104t_closed : every (GhostNGram.checkLocal c3104M c3104S 1) c3104t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3104tl c3104tr (by decide +kernel) c3104tl_closed c3104tr_closed
noncomputable def c3104 : VerifiedNonhalting4 := ⟨c3104M,
  GhostNGram.check_neverHalts c3104M c3104S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3104t_closed)⟩
noncomputable def c3105M : Machine 4 := unpackMachine4 7809919437
noncomputable def c3105tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3105tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3c3fff43f20f3fcfd0ff40fdfff00f133f4ffd
noncomputable def c3105t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3105tl c3105tr
noncomputable def c3105S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3105t⟩
theorem c3105tl_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tl.values = true := by
  decide +kernel
theorem c3105tr_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105tr.values = true := by
  decide +kernel
theorem c3105t_closed : every (GhostNGram.checkLocal c3105M c3105S 1) c3105t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3105tl c3105tr (by decide +kernel) c3105tl_closed c3105tr_closed
noncomputable def c3105 : VerifiedNonhalting4 := ⟨c3105M,
  GhostNGram.check_neverHalts c3105M c3105S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3105t_closed)⟩
noncomputable def c3106M : Machine 4 := unpackMachine4 7937919437
noncomputable def c3106tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3106tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c0cf0fc83c30f3c3fd3ff4cfdfff00f1f3f7ffd
noncomputable def c3106t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3106tl c3106tr
noncomputable def c3106S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3106t⟩
theorem c3106tl_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tl.values = true := by
  decide +kernel
theorem c3106tr_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106tr.values = true := by
  decide +kernel
theorem c3106t_closed : every (GhostNGram.checkLocal c3106M c3106S 1) c3106t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3106tl c3106tr (by decide +kernel) c3106tl_closed c3106tr_closed
noncomputable def c3106 : VerifiedNonhalting4 := ⟨c3106M,
  GhostNGram.check_neverHalts c3106M c3106S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3106t_closed)⟩
noncomputable def c3107M : Machine 4 := unpackMachine4 8065919437
noncomputable def c3107tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c3107tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3c3fff43f20f3fcfd0ff40f13ff3ffc33f4ffd
noncomputable def c3107t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3107tl c3107tr
noncomputable def c3107S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3107t⟩
theorem c3107tl_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tl.values = true := by
  decide +kernel
theorem c3107tr_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107tr.values = true := by
  decide +kernel
theorem c3107t_closed : every (GhostNGram.checkLocal c3107M c3107S 1) c3107t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3107tl c3107tr (by decide +kernel) c3107tl_closed c3107tr_closed
noncomputable def c3107 : VerifiedNonhalting4 := ⟨c3107M,
  GhostNGram.check_neverHalts c3107M c3107S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3107t_closed)⟩
noncomputable def c3108M : Machine 4 := unpackMachine4 8129919437
noncomputable def c3108tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cfcfcf0cfc0cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3108tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f0c0f20fc83cf3ff7cfd0ff40f1fff033133f7ffd
noncomputable def c3108t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3108tl c3108tr
noncomputable def c3108S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3108t⟩
theorem c3108tl_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tl.values = true := by
  decide +kernel
theorem c3108tr_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108tr.values = true := by
  decide +kernel
theorem c3108t_closed : every (GhostNGram.checkLocal c3108M c3108S 1) c3108t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3108tl c3108tr (by decide +kernel) c3108tl_closed c3108tr_closed
noncomputable def c3108 : VerifiedNonhalting4 := ⟨c3108M,
  GhostNGram.check_neverHalts c3108M c3108S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3108t_closed)⟩
noncomputable def c3109M : Machine 4 := unpackMachine4 8193919437
noncomputable def c3109tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3109tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3c30cc83f20f3c3fd3ff4cfdfff00f1f3f7ffd
noncomputable def c3109t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3109tl c3109tr
noncomputable def c3109S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3109t⟩
theorem c3109tl_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tl.values = true := by
  decide +kernel
theorem c3109tr_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109tr.values = true := by
  decide +kernel
theorem c3109t_closed : every (GhostNGram.checkLocal c3109M c3109S 1) c3109t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3109tl c3109tr (by decide +kernel) c3109tl_closed c3109tr_closed
noncomputable def c3109 : VerifiedNonhalting4 := ⟨c3109M,
  GhostNGram.check_neverHalts c3109M c3109S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3109t_closed)⟩
noncomputable def c3110M : Machine 4 := unpackMachine4 8257919437
noncomputable def c3110tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3110tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0f0c0030c0c3cffff43fd3ff4cfdfff00f1f3f43f2
noncomputable def c3110t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3110tl c3110tr
noncomputable def c3110S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3110t⟩
theorem c3110tl_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110tl.values = true := by
  decide +kernel
theorem c3110tr_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110tr.values = true := by
  decide +kernel
theorem c3110t_closed : every (GhostNGram.checkLocal c3110M c3110S 1) c3110t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3110tl c3110tr (by decide +kernel) c3110tl_closed c3110tr_closed
noncomputable def c3110 : VerifiedNonhalting4 := ⟨c3110M,
  GhostNGram.check_neverHalts c3110M c3110S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3110t_closed)⟩
noncomputable def c3111M : Machine 4 := unpackMachine4 8385919437
noncomputable def c3111tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c3111tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3f3fff43f20f3fcfd0ff40f13ff3ffc33f4ffd
noncomputable def c3111t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3111tl c3111tr
noncomputable def c3111S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3111t⟩
theorem c3111tl_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tl.values = true := by
  decide +kernel
theorem c3111tr_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111tr.values = true := by
  decide +kernel
theorem c3111t_closed : every (GhostNGram.checkLocal c3111M c3111S 1) c3111t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3111tl c3111tr (by decide +kernel) c3111tl_closed c3111tr_closed
noncomputable def c3111 : VerifiedNonhalting4 := ⟨c3111M,
  GhostNGram.check_neverHalts c3111M c3111S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3111t_closed)⟩
noncomputable def c3112M : Machine 4 := unpackMachine4 8449919437
noncomputable def c3112tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c3112tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3f3fff43f20f3fcfd0ff40f13ff3ffc33f4ffd
noncomputable def c3112t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3112tl c3112tr
noncomputable def c3112S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3112t⟩
theorem c3112tl_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tl.values = true := by
  decide +kernel
theorem c3112tr_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112tr.values = true := by
  decide +kernel
theorem c3112t_closed : every (GhostNGram.checkLocal c3112M c3112S 1) c3112t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3112tl c3112tr (by decide +kernel) c3112tl_closed c3112tr_closed
noncomputable def c3112 : VerifiedNonhalting4 := ⟨c3112M,
  GhostNGram.check_neverHalts c3112M c3112S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3112t_closed)⟩
noncomputable def c3113M : Machine 4 := unpackMachine4 8577919437
noncomputable def c3113tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3113tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3cccf0fc83f30f3c3fd3ff4cfdfff00f1f3f7ffd
noncomputable def c3113t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3113tl c3113tr
noncomputable def c3113S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3113t⟩
theorem c3113tl_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tl.values = true := by
  decide +kernel
theorem c3113tr_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113tr.values = true := by
  decide +kernel
theorem c3113t_closed : every (GhostNGram.checkLocal c3113M c3113S 1) c3113t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3113tl c3113tr (by decide +kernel) c3113tl_closed c3113tr_closed
noncomputable def c3113 : VerifiedNonhalting4 := ⟨c3113M,
  GhostNGram.check_neverHalts c3113M c3113S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3113t_closed)⟩
noncomputable def c3114M : Machine 4 := unpackMachine4 8705919437
noncomputable def c3114tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfcf0cfc0cf3ff0f0f0f3c0fc0cf0f3c033000c3c30fcc0ff0
noncomputable def c3114tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3f3ffcf0fcfffd0fc83cf0ff4cfdf3f40f13ff3ffc0fc4ffd
noncomputable def c3114t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3114tl c3114tr
noncomputable def c3114S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3114t⟩
theorem c3114tl_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tl.values = true := by
  decide +kernel
theorem c3114tr_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114tr.values = true := by
  decide +kernel
theorem c3114t_closed : every (GhostNGram.checkLocal c3114M c3114S 1) c3114t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3114tl c3114tr (by decide +kernel) c3114tl_closed c3114tr_closed
noncomputable def c3114 : VerifiedNonhalting4 := ⟨c3114M,
  GhostNGram.check_neverHalts c3114M c3114S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3114t_closed)⟩
noncomputable def c3115M : Machine 4 := unpackMachine4 8769919437
noncomputable def c3115tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f3cfc3cf3c3c0cf3f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c3115tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3f3fff43f20f3fcfd0ff43f1fff00f133f4ffd
noncomputable def c3115t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c3115tl c3115tr
noncomputable def c3115S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3115t⟩
theorem c3115tl_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tl.values = true := by
  decide +kernel
theorem c3115tr_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115tr.values = true := by
  decide +kernel
theorem c3115t_closed : every (GhostNGram.checkLocal c3115M c3115S 1) c3115t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c3115tl c3115tr (by decide +kernel) c3115tl_closed c3115tr_closed
noncomputable def c3115 : VerifiedNonhalting4 := ⟨c3115M,
  GhostNGram.check_neverHalts c3115M c3115S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3115t_closed)⟩
noncomputable def c3116M : Machine 4 := unpackMachine4 8833919437
noncomputable def c3116tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c3116tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3f3fff43f20f3fcfd0ff40f13ff3ffc33f4ffd
noncomputable def c3116t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3116tl c3116tr
noncomputable def c3116S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3116t⟩
theorem c3116tl_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tl.values = true := by
  decide +kernel
theorem c3116tr_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116tr.values = true := by
  decide +kernel
theorem c3116t_closed : every (GhostNGram.checkLocal c3116M c3116S 1) c3116t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3116tl c3116tr (by decide +kernel) c3116tl_closed c3116tr_closed
noncomputable def c3116 : VerifiedNonhalting4 := ⟨c3116M,
  GhostNGram.check_neverHalts c3116M c3116S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3116t_closed)⟩
noncomputable def c3117M : Machine 4 := unpackMachine4 8897919437
noncomputable def c3117tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3f3c33f033cffc3c3c3cf0cf0f3c033000c3c30fcc0ff0
noncomputable def c3117tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3c3f3fff43f20f3fcfd0ff40f13ff3ffc33f4ffd
noncomputable def c3117t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c3117tl c3117tr
noncomputable def c3117S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3117t⟩
theorem c3117tl_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117tl.values = true := by
  decide +kernel
theorem c3117tr_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117tr.values = true := by
  decide +kernel
theorem c3117t_closed : every (GhostNGram.checkLocal c3117M c3117S 1) c3117t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c3117tl c3117tr (by decide +kernel) c3117tl_closed c3117tr_closed
noncomputable def c3117 : VerifiedNonhalting4 := ⟨c3117M,
  GhostNGram.check_neverHalts c3117M c3117S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3117t_closed)⟩
noncomputable def c3118M : Machine 4 := unpackMachine4 9025919437
noncomputable def c3118tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c3118tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff3cfc0ff0ffcfcf00fcf0f033c3cf0cfc
noncomputable def c3118tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c3118tll c3118tlr
noncomputable def c3118trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfff7cfd0ff4ffdfcf40fd03c433d3cf4cfd
noncomputable def c3118trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3c0cf0fc80c30f0cccf
noncomputable def c3118tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c3118trl c3118trr
noncomputable def c3118t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c3118tl c3118tr
noncomputable def c3118S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3118t⟩
theorem c3118tll_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tll.values = true := by
  decide +kernel
theorem c3118tlr_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tlr.values = true := by
  decide +kernel
theorem c3118tl_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c3118tll c3118tlr (by decide +kernel) c3118tll_closed c3118tlr_closed
theorem c3118trl_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118trl.values = true := by
  decide +kernel
theorem c3118trr_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118trr.values = true := by
  decide +kernel
theorem c3118tr_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c3118trl c3118trr (by decide +kernel) c3118trl_closed c3118trr_closed
theorem c3118t_closed : every (GhostNGram.checkLocal c3118M c3118S 1) c3118t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c3118tl c3118tr (by decide +kernel) c3118tl_closed c3118tr_closed
noncomputable def c3118 : VerifiedNonhalting4 := ⟨c3118M,
  GhostNGram.check_neverHalts c3118M c3118S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3118t_closed)⟩
noncomputable def c3119M : Machine 4 := unpackMachine4 9089919437
noncomputable def c3119tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf433103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c3119tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0c3033fccf03c8ffdfff4cfd3cf7f3df3f43f2
noncomputable def c3119t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3119tl c3119tr
noncomputable def c3119S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3119t⟩
theorem c3119tl_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tl.values = true := by
  decide +kernel
theorem c3119tr_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119tr.values = true := by
  decide +kernel
theorem c3119t_closed : every (GhostNGram.checkLocal c3119M c3119S 1) c3119t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3119tl c3119tr (by decide +kernel) c3119tl_closed c3119tr_closed
noncomputable def c3119 : VerifiedNonhalting4 := ⟨c3119M,
  GhostNGram.check_neverHalts c3119M c3119S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3119t_closed)⟩
noncomputable def c3120M : Machine 4 := unpackMachine4 9217919437
noncomputable def c3120tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c3120tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c7ffc33f3cfc3ff0031
noncomputable def c3120tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c3120tll c3120tlr
noncomputable def c3120tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf0c3c0cff33c0c303c83f23ff7f3d33f7cfdfff400f
noncomputable def c3120t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3120tl c3120tr
noncomputable def c3120S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3120t⟩
theorem c3120tll_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tll.values = true := by
  decide +kernel
theorem c3120tlr_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tlr.values = true := by
  decide +kernel
theorem c3120tl_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c3120tll c3120tlr (by decide +kernel) c3120tll_closed c3120tlr_closed
theorem c3120tr_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120tr.values = true := by
  decide +kernel
theorem c3120t_closed : every (GhostNGram.checkLocal c3120M c3120S 1) c3120t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3120tl c3120tr (by decide +kernel) c3120tl_closed c3120tr_closed
noncomputable def c3120 : VerifiedNonhalting4 := ⟨c3120M,
  GhostNGram.check_neverHalts c3120M c3120S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3120t_closed)⟩
noncomputable def c3121M : Machine 4 := unpackMachine4 9345919437
noncomputable def c3121tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7ffc0cc7cfcfcf0cfc3ff3c3cffc0c3cfcc0030f0c0330f3c0f3c
noncomputable def c3121tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0c3033fccf03c8ffdfff4cfd3cf7f3df3f43f2
noncomputable def c3121t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3121tl c3121tr
noncomputable def c3121S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3121t⟩
theorem c3121tl_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tl.values = true := by
  decide +kernel
theorem c3121tr_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121tr.values = true := by
  decide +kernel
theorem c3121t_closed : every (GhostNGram.checkLocal c3121M c3121S 1) c3121t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3121tl c3121tr (by decide +kernel) c3121tl_closed c3121tr_closed
noncomputable def c3121 : VerifiedNonhalting4 := ⟨c3121M,
  GhostNGram.check_neverHalts c3121M c3121S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3121t_closed)⟩
noncomputable def c3122M : Machine 4 := unpackMachine4 9409919437
noncomputable def c3122tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1fff0331f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c3122tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0c3033fccf03c8ffdfff4cfd3cf7f3df3f43f2
noncomputable def c3122t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3122tl c3122tr
noncomputable def c3122S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3122t⟩
theorem c3122tl_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tl.values = true := by
  decide +kernel
theorem c3122tr_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122tr.values = true := by
  decide +kernel
theorem c3122t_closed : every (GhostNGram.checkLocal c3122M c3122S 1) c3122t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3122tl c3122tr (by decide +kernel) c3122tl_closed c3122tr_closed
noncomputable def c3122 : VerifiedNonhalting4 := ⟨c3122M,
  GhostNGram.check_neverHalts c3122M c3122S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3122t_closed)⟩
noncomputable def c3123M : Machine 4 := unpackMachine4 9473919437
noncomputable def c3123tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c3fc3ff030f0cf000c3c30fcc3cf0
noncomputable def c3123tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf433103c4ffcfcf0cfcf3f3ffc
noncomputable def c3123tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c3123tll c3123tlr
noncomputable def c3123trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cbffd0cc83fdfcf4cfdf3f4ffd
noncomputable def c3123trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccf030c3c3033fccf
noncomputable def c3123tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c3123trl c3123trr
noncomputable def c3123t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3123tl c3123tr
noncomputable def c3123S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3123t⟩
theorem c3123tll_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tll.values = true := by
  decide +kernel
theorem c3123tlr_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tlr.values = true := by
  decide +kernel
theorem c3123tl_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c3123tll c3123tlr (by decide +kernel) c3123tll_closed c3123tlr_closed
theorem c3123trl_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123trl.values = true := by
  decide +kernel
theorem c3123trr_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123trr.values = true := by
  decide +kernel
theorem c3123tr_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c3123trl c3123trr (by decide +kernel) c3123trl_closed c3123trr_closed
theorem c3123t_closed : every (GhostNGram.checkLocal c3123M c3123S 1) c3123t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3123tl c3123tr (by decide +kernel) c3123tl_closed c3123tr_closed
noncomputable def c3123 : VerifiedNonhalting4 := ⟨c3123M,
  GhostNGram.check_neverHalts c3123M c3123S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3123t_closed)⟩
noncomputable def c3124M : Machine 4 := unpackMachine4 9537919437
noncomputable def c3124tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf433103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c3124tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf030c0cff33c00303c83f23ff7f3d33f7cfdfff4303
noncomputable def c3124t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3124tl c3124tr
noncomputable def c3124S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3124t⟩
theorem c3124tl_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tl.values = true := by
  decide +kernel
theorem c3124tr_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124tr.values = true := by
  decide +kernel
theorem c3124t_closed : every (GhostNGram.checkLocal c3124M c3124S 1) c3124t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3124tl c3124tr (by decide +kernel) c3124tl_closed c3124tr_closed
noncomputable def c3124 : VerifiedNonhalting4 := ⟨c3124M,
  GhostNGram.check_neverHalts c3124M c3124S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3124t_closed)⟩
noncomputable def c3125M : Machine 4 := unpackMachine4 9665919437
noncomputable def c3125tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1fff0331f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c3125tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0f3033fccf03c8ffdfff4cfd3cf7f3df3f43f2
noncomputable def c3125t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3125tl c3125tr
noncomputable def c3125S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3125t⟩
theorem c3125tl_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125tl.values = true := by
  decide +kernel
theorem c3125tr_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125tr.values = true := by
  decide +kernel
theorem c3125t_closed : every (GhostNGram.checkLocal c3125M c3125S 1) c3125t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3125tl c3125tr (by decide +kernel) c3125tl_closed c3125tr_closed
noncomputable def c3125 : VerifiedNonhalting4 := ⟨c3125M,
  GhostNGram.check_neverHalts c3125M c3125S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3125t_closed)⟩
noncomputable def c3126M : Machine 4 := unpackMachine4 9729919437
noncomputable def c3126tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30f433103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c3126tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0f3033fccf03c8ffdfff4cfd3cf7f3df3f43f2
noncomputable def c3126t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3126tl c3126tr
noncomputable def c3126S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3126t⟩
theorem c3126tl_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126tl.values = true := by
  decide +kernel
theorem c3126tr_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126tr.values = true := by
  decide +kernel
theorem c3126t_closed : every (GhostNGram.checkLocal c3126M c3126S 1) c3126t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3126tl c3126tr (by decide +kernel) c3126tl_closed c3126tr_closed
noncomputable def c3126 : VerifiedNonhalting4 := ⟨c3126M,
  GhostNGram.check_neverHalts c3126M c3126S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3126t_closed)⟩
noncomputable def c3127M : Machine 4 := unpackMachine4 9857919437
noncomputable def c3127tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cf0c3cf0f3cf000c3c30fcc3ff0
noncomputable def c3127tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcf40f100f7ffc33f3cfc3ff0331
noncomputable def c3127tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16188) c3127tll c3127tlr
noncomputable def c3127tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf3c3c0cff33c0f303c83f23ff7f3d33f7cfdfff4c0f
noncomputable def c3127t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3127tl c3127tr
noncomputable def c3127S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3127t⟩
theorem c3127tll_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tll.values = true := by
  decide +kernel
theorem c3127tlr_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tlr.values = true := by
  decide +kernel
theorem c3127tl_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16188) c3127tll c3127tlr (by decide +kernel) c3127tll_closed c3127tlr_closed
theorem c3127tr_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127tr.values = true := by
  decide +kernel
theorem c3127t_closed : every (GhostNGram.checkLocal c3127M c3127S 1) c3127t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3127tl c3127tr (by decide +kernel) c3127tl_closed c3127tr_closed
noncomputable def c3127 : VerifiedNonhalting4 := ⟨c3127M,
  GhostNGram.check_neverHalts c3127M c3127S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3127t_closed)⟩
noncomputable def c3128M : Machine 4 := unpackMachine4 9985919437
noncomputable def c3128tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3c7ffc0cc7cfcfcf0cfc3ff3c3cffc0c3cf3c0030f0c3f300fc0f3c
noncomputable def c3128tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3c3cf3f3cccf03cc0cff33c0f23ff7ffd33f433d3cf7f3df3f43f2
noncomputable def c3128t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c3128tl c3128tr
noncomputable def c3128S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3128t⟩
theorem c3128tl_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tl.values = true := by
  decide +kernel
theorem c3128tr_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128tr.values = true := by
  decide +kernel
theorem c3128t_closed : every (GhostNGram.checkLocal c3128M c3128S 1) c3128t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c3128tl c3128tr (by decide +kernel) c3128tl_closed c3128tr_closed
noncomputable def c3128 : VerifiedNonhalting4 := ⟨c3128M,
  GhostNGram.check_neverHalts c3128M c3128S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3128t_closed)⟩
noncomputable def c3129M : Machine 4 := unpackMachine4 10049919437
noncomputable def c3129tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc433103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c3129tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0f3033fccf03c8ffdfff4cfd3cf7f3df3f43f2
noncomputable def c3129t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3129tl c3129tr
noncomputable def c3129S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3129t⟩
theorem c3129tl_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tl.values = true := by
  decide +kernel
theorem c3129tr_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129tr.values = true := by
  decide +kernel
theorem c3129t_closed : every (GhostNGram.checkLocal c3129M c3129S 1) c3129t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3129tl c3129tr (by decide +kernel) c3129tl_closed c3129tr_closed
noncomputable def c3129 : VerifiedNonhalting4 := ⟨c3129M,
  GhostNGram.check_neverHalts c3129M c3129S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3129t_closed)⟩
noncomputable def c3130M : Machine 4 := unpackMachine4 10113919437
noncomputable def c3130tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xf1fff0331f3f3f3c33f0ffcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c3130tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c0f3033fccf03c8ffdfff4cfd3cf7f3df3f43f2
noncomputable def c3130t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c3130tl c3130tr
noncomputable def c3130S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3130t⟩
theorem c3130tl_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tl.values = true := by
  decide +kernel
theorem c3130tr_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130tr.values = true := by
  decide +kernel
theorem c3130t_closed : every (GhostNGram.checkLocal c3130M c3130S 1) c3130t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c3130tl c3130tr (by decide +kernel) c3130tl_closed c3130tr_closed
noncomputable def c3130 : VerifiedNonhalting4 := ⟨c3130M,
  GhostNGram.check_neverHalts c3130M c3130S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3130t_closed)⟩
noncomputable def c3131M : Machine 4 := unpackMachine4 10177919437
noncomputable def c3131tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf433103c4ffc33f3cfcfff0f3c30f3c3cf3c0030f0c3f30ffc3f3c
noncomputable def c3131tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333c3f3033fccf0fcbffd03cbcfdfcf4cfd3ff40f3
noncomputable def c3131t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c3131tl c3131tr
noncomputable def c3131S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c3131t⟩
theorem c3131tl_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tl.values = true := by
  decide +kernel
theorem c3131tr_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131tr.values = true := by
  decide +kernel
theorem c3131t_closed : every (GhostNGram.checkLocal c3131M c3131S 1) c3131t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c3131tl c3131tr (by decide +kernel) c3131tl_closed c3131tr_closed
noncomputable def c3131 : VerifiedNonhalting4 := ⟨c3131M,
  GhostNGram.check_neverHalts c3131M c3131S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3131t_closed)⟩
noncomputable def c3132M : Machine 4 := unpackMachine4 10245119437
noncomputable def c3132tlll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcff0f0fc00ff0c3fc303f0000c3f03000fc0c3f0
noncomputable def c3132tllr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc3fcfc3f003fcc0ff330fc3c0f3f03c0c3f0f0fc
noncomputable def c3132tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249840) c3132tlll c3132tllr
noncomputable def c3132tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffcc3ff0cffcf3ff3f3fc0cff333fc3cff00ffc
noncomputable def c3132tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc70ff133fc700f13fff3fffc003c40ff1
noncomputable def c3132tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212988) c3132tlrl c3132tlrr
noncomputable def c3132tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246780) c3132tll c3132tlr
noncomputable def c3132trll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3f200fcb03f230fc8f0fdcffc4fff1fffc7f0fd
noncomputable def c3132trlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c38fff2fffc83ff2c3fc8cff2f3fcb3ff2
noncomputable def c3132trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4082) c3132trll c3132trlr
noncomputable def c3132trrl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfceffc380fcec3f3b3f0e33c3bcf0e0fc38ff0e
noncomputable def c3132trrr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcf3f33cf3cf3fffce0ff3b3fce3ff3833cf
noncomputable def c3132trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249806) c3132trrl c3132trrr
noncomputable def c3132tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200462) c3132trl c3132trr
noncomputable def c3132t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c3132tl c3132tr
noncomputable def c3132S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c3132t⟩
theorem c3132tlll_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tlll.values = true := by
  decide +kernel
theorem c3132tllr_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tllr.values = true := by
  decide +kernel
theorem c3132tll_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249840) c3132tlll c3132tllr (by decide +kernel) c3132tlll_closed c3132tllr_closed
theorem c3132tlrl_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tlrl.values = true := by
  decide +kernel
theorem c3132tlrr_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tlrr.values = true := by
  decide +kernel
theorem c3132tlr_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212988) c3132tlrl c3132tlrr (by decide +kernel) c3132tlrl_closed c3132tlrr_closed
theorem c3132tl_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246780) c3132tll c3132tlr (by decide +kernel) c3132tll_closed c3132tlr_closed
theorem c3132trll_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132trll.values = true := by
  decide +kernel
theorem c3132trlr_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132trlr.values = true := by
  decide +kernel
theorem c3132trl_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4082) c3132trll c3132trlr (by decide +kernel) c3132trll_closed c3132trlr_closed
theorem c3132trrl_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132trrl.values = true := by
  decide +kernel
theorem c3132trrr_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132trrr.values = true := by
  decide +kernel
theorem c3132trr_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249806) c3132trrl c3132trrr (by decide +kernel) c3132trrl_closed c3132trrr_closed
theorem c3132tr_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200462) c3132trl c3132trr (by decide +kernel) c3132trl_closed c3132trr_closed
theorem c3132t_closed : every (GhostNGram.checkLocal c3132M c3132S 2) c3132t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c3132tl c3132tr (by decide +kernel) c3132tl_closed c3132tr_closed
noncomputable def c3132 : VerifiedNonhalting4 := ⟨c3132M,
  GhostNGram.check_neverHalts c3132M c3132S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3132t_closed)⟩
noncomputable def c3133M : Machine 4 := unpackMachine4 10248319437
noncomputable def c3133tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30fc7c3f1003c4f3fcfcff003f1fc3f030fc3c3f0f03c000c3f030fc0f033fc
noncomputable def c3133tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3cffcf3fff0e0fc38ff0e0cf3cfff2fffc80ff2fc3f403f20ffc80f0e
noncomputable def c3133t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c3133tl c3133tr
noncomputable def c3133S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3133t⟩
theorem c3133tl_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133tl.values = true := by
  decide +kernel
theorem c3133tr_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133tr.values = true := by
  decide +kernel
theorem c3133t_closed : every (GhostNGram.checkLocal c3133M c3133S 2) c3133t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c3133tl c3133tr (by decide +kernel) c3133tl_closed c3133tr_closed
noncomputable def c3133 : VerifiedNonhalting4 := ⟨c3133M,
  GhostNGram.check_neverHalts c3133M c3133S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3133t_closed)⟩
noncomputable def c3134M : Machine 4 := unpackMachine4 10251519437
noncomputable def c3134t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cf3c3f403f203c3830fc000c3f0303c0f000f1
noncomputable def c3134S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 3 3 2 0xf0c0), c3134t⟩
theorem c3134t_closed : every (GhostNGram.checkLocal c3134M c3134S 2) c3134t.values = true := by
  decide +kernel
noncomputable def c3134 : VerifiedNonhalting4 := ⟨c3134M,
  GhostNGram.check_neverHalts c3134M c3134S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3134t_closed)⟩
noncomputable def c3135M : Machine 4 := unpackMachine4 10261119437
noncomputable def c3135tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fcf3fff03c0f0fc3cff0c3ff30000c3f030030c3f3f0
noncomputable def c3135tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcf00fc80f0e0cf3cfcfd0f3f000f13c3f4fffd
noncomputable def c3135t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12540) c3135tl c3135tr
noncomputable def c3135S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c3135t⟩
theorem c3135tl_closed : every (GhostNGram.checkLocal c3135M c3135S 2) c3135tl.values = true := by
  decide +kernel
theorem c3135tr_closed : every (GhostNGram.checkLocal c3135M c3135S 2) c3135tr.values = true := by
  decide +kernel
theorem c3135t_closed : every (GhostNGram.checkLocal c3135M c3135S 2) c3135t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12540) c3135tl c3135tr (by decide +kernel) c3135tl_closed c3135tr_closed
noncomputable def c3135 : VerifiedNonhalting4 := ⟨c3135M,
  GhostNGram.check_neverHalts c3135M c3135S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3135t_closed)⟩
noncomputable def c3136M : Machine 4 := unpackMachine4 10283519437
noncomputable def c3136tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f7f0fc003c4f0fdfc0f030fc000c3f0303c0f0f0fc
noncomputable def c3136tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcf3fff3e0cf3cf3cf03cf83f3e0cfc8f3f2fcfc8ff3e
noncomputable def c3136t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1010) c3136tl c3136tr
noncomputable def c3136S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c3136t⟩
theorem c3136tl_closed : every (GhostNGram.checkLocal c3136M c3136S 2) c3136tl.values = true := by
  decide +kernel
theorem c3136tr_closed : every (GhostNGram.checkLocal c3136M c3136S 2) c3136tr.values = true := by
  decide +kernel
theorem c3136t_closed : every (GhostNGram.checkLocal c3136M c3136S 2) c3136t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1010) c3136tl c3136tr (by decide +kernel) c3136tl_closed c3136tr_closed
noncomputable def c3136 : VerifiedNonhalting4 := ⟨c3136M,
  GhostNGram.check_neverHalts c3136M c3136S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c3136t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part193
