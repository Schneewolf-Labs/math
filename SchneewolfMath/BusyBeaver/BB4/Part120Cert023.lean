import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part120
noncomputable def c2222M : Machine 4 := unpackMachine4 17711681597
noncomputable def c2222tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3fbc3ef0c803e03fbcfc03040fc00c03f033f03c1
noncomputable def c2222tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c2222t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2222tl c2222tr
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2222t⟩
theorem c2222tl_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tl.values = true := by
  decide +kernel
theorem c2222tr_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222tr.values = true := by
  decide +kernel
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2222tl c2222tr (by decide +kernel) c2222tl_closed c2222tr_closed
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 17711841597
noncomputable def c2223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcfef3fbc3ef0c803e03fbcfc03040fc00c03f033f03c1
noncomputable def c2223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ffffff33ffcff0ffc3f330fcc333ffbffef0cfc3f
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2223t⟩
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  decide +kernel
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 18988801597
noncomputable def c2224tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff83c100f80fe33f3cfc00c03f003f00c1
noncomputable def c2224tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3fffc3ff0cc3f330fccff
noncomputable def c2224t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c2224tl c2224tr
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2224t⟩
theorem c2224tl_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tl.values = true := by
  decide +kernel
theorem c2224tr_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224tr.values = true := by
  decide +kernel
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c2224tl c2224tr (by decide +kernel) c2224tl_closed c2224tr_closed
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 1135369457
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcc130040c1c30403c00c303033c00fc
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03ec0fb3cd03370cd0f37032
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3085) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3085) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 1135849457
noncomputable def c2226tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0d03070c133040fc00c303000f0c01
noncomputable def c2226tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33cf03e30cf032c3343cdcf3403e
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2226t⟩
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tl.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226tr.values = true := by
  decide +kernel
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 1) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 1133769577
noncomputable def c2227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3343fc030433c00c033000f00fc
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333cc33e03083c200f8c33
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2227t⟩
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tl.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 1134249577
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf340c103340fc00c003c0cf03fc
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fccf3333ccc330f0803e0cf8333
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 2415377217
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1c3c000100c303003c00c1
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c3300c803e00340cdc33703e
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 1) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 15215377217
noncomputable def c2230tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f070c10f073c1c3c000100c3c3003c00c1
noncomputable def c2230tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fec3f8c333334032c0340cdc33403e
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2230t⟩
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tl.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230tr.values = true := by
  decide +kernel
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 1) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 2415857217
noncomputable def c2231tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x343c1cf04fc103070c100c30300004cc1
noncomputable def c2231tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3303cf0f3c0f80fec33403200fb0fe
noncomputable def c2231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2231tl c2231tr
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2231t⟩
theorem c2231tl_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tl.values = true := by
  decide +kernel
theorem c2231tr_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231tr.values = true := by
  decide +kernel
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2231tl c2231tr (by decide +kernel) c2231tl_closed c2231tr_closed
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 15215857217
noncomputable def c2232tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0373c13f0400d03070c100c3c3000043c1
noncomputable def c2232tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fcc3303cf0f300f80fec334ccd00cb0fe
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2232t⟩
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tl.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232tr.values = true := by
  decide +kernel
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 1) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 1132849217
noncomputable def c2233t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33e30ccf3303343cd00c0330030403e
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2233t⟩
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 1) c2233t.values = true := by
  decide +kernel
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 1133017237
noncomputable def c2234t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c000c0c040cd
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2234t⟩
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 1) c2234t.values = true := by
  decide +kernel
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 1133017257
noncomputable def c2235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc002030803e0c040c100c000c00040cd
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2235t⟩
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  decide +kernel
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 1133017277
noncomputable def c2236t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300080c200f80c100c000c0c040cd
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2236t⟩
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 1) c2236t.values = true := by
  decide +kernel
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 1133017297
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33030803e00cc0c100c000c0c040cd
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 1133017337
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c000c0c040cd
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 1133017357
noncomputable def c2239t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc002030803e0c040c100c000c00040cd
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2239t⟩
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 1) c2239t.values = true := by
  decide +kernel
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 1133017377
noncomputable def c2240t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3300080c200f80c100c000c0c040cd
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2240t⟩
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  decide +kernel
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 1133017397
noncomputable def c2241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33030803e00cc0c100c000c0c040cd
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2241t⟩
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  decide +kernel
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 1133017437
noncomputable def c2242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303340c200f830100c0c3000f00c1
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2242t⟩
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 1) c2242t.values = true := by
  decide +kernel
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 1133017457
noncomputable def c2243t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c30803ec0080cdc3340c203073013c04c0100c003c0c070c1
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2243t⟩
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 1) c2243t.values = true := by
  decide +kernel
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 1133017477
noncomputable def c2244tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc304f01030430100c303000f3301
noncomputable def c2244tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc03ec0f80c203370cd300b0c2
noncomputable def c2244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c2244tl c2244tr
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2244t⟩
theorem c2244tl_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tl.values = true := by
  decide +kernel
theorem c2244tr_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244tr.values = true := by
  decide +kernel
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c2244tl c2244tr (by decide +kernel) c2244tl_closed c2244tr_closed
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 1133017497
noncomputable def c2245t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c003c0c040cd
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2245t⟩
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  decide +kernel
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 1133017557
noncomputable def c2246t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c003c0c040cd
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2246t⟩
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 1) c2246t.values = true := by
  decide +kernel
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 1133017577
noncomputable def c2247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cc0c200f80c100c003c0c040cd
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2247t⟩
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 1) c2247t.values = true := by
  decide +kernel
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 1133177217
noncomputable def c2248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cc002030803e030400d00c00010c040cd
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2248t⟩
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  decide +kernel
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 1133337217
noncomputable def c2249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33030803e03040300c040cd
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2249t⟩
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  decide +kernel
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 2413497217
noncomputable def c2250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e30cc0cd00c030103040c2
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2250t⟩
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  decide +kernel
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 8813497217
noncomputable def c2251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c03e30cc0cd00c030103040c2
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2251t⟩
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  decide +kernel
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 15213497217
noncomputable def c2252t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f030803e30cc0c100c0c300c040cd
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2252t⟩
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  decide +kernel
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 1133817217
noncomputable def c2253t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff330cc03e0cf8f3303080cd0f3430100c033003043c2
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2253t⟩
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  decide +kernel
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 1134297217
noncomputable def c2254t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ccff30ccc33e30ccf330f083cd03080c100c0301033403e
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2254t⟩
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 1) c2254t.values = true := by
  decide +kernel
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 1134617237
noncomputable def c2255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cc03ec0f80f203370cdc3cb0c13c040c10c04030c0c0c0ccc04cc1
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2255t⟩
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 1) c2255t.values = true := by
  decide +kernel
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 1134617257
noncomputable def c2256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf0f200f803203370cd03c80c1cc04f01c00403030c0c0c0c070c1
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2256t⟩
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  decide +kernel
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 1134617277
noncomputable def c2257t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33c3c803ec0c80cdc3340f203073013c04c0c00c0c300c070c1
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2257t⟩
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  decide +kernel
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 1134617297
noncomputable def c2258t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf03ec0cf0f2c3340f200f8cc103070c1cc0403030303013c040cd
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2258t⟩
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 1) c2258t.values = true := by
  decide +kernel
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 1134617337
noncomputable def c2259t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303340f200f830100c000c30300c1
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2259t⟩
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  decide +kernel
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 1134617457
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc073013c07c0100c0c3030f0301
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cf0f200fb032c3040cdc3340f2
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 193) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 1) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 193) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 1134617477
noncomputable def c2261tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10ad9d69b8aaea01da6e010a80769b8aaeb675a6e2aba800058c00000000602ab38000180aece000060010a8000da4
noncomputable def c2261tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc806abada765cc042b69d9732abad9d65cc042b69da6e2aba80765cc042a01d973010ad9d65cc
noncomputable def c2261tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2936376093112) c2261tlll c2261tllr
noncomputable def c2261tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x10ada7672daaeb6759cb410ad9d672daaeb69d9cb6aba807672d5d56000ec761558003b1d8576000ec7410a807672d
noncomputable def c2261tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x20eb3ad55755baceb558556eb3ad561558eceb550001675a1040005a768415d563b3ad540080eceb55
noncomputable def c2261tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536910901) c2261tlrl c2261tlrr
noncomputable def c2261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1280017) c2261tll c2261tlr
noncomputable def c2261trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1755ced3b555d56eb4ed56155bad3b550020eb4ed561558ed3b5585573b3ad540084eceb555d563b4ed540080ed3b55
noncomputable def c2261trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x5d563b3ab697558003ada8556000eb6a15d800038200213b4ed5410a807676d5d560000e08002000068e
noncomputable def c2261trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290776619861) c2261trll c2261trlr
noncomputable def c2261trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x21558ed3ada85573b3ab680084eceada5d563b4eb680083aceada00203b3ab69755baceada8556eb3ab69755ceceada
noncomputable def c2261trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x11a000120c0084ed3ada00200026b89755ced3ada5d56eb4eb6a155bad3ada0020eb4eb6a155ced3ada
noncomputable def c2261trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2163030746) c2261trrl c2261trrr
noncomputable def c2261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2290709490394) c2261trl c2261trr
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1603581832021) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0xb4ed675803b4ed375a63b4e7673ace1d9c00240018000), (unpackWindows 8 3 5 0x85760856aba80108556baac0020000), c2261t⟩
theorem c2261tlll_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tlll.values = true := by
  decide +kernel
theorem c2261tllr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tllr.values = true := by
  decide +kernel
theorem c2261tll_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2936376093112) c2261tlll c2261tllr (by decide +kernel) c2261tlll_closed c2261tllr_closed
theorem c2261tlrl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tlrl.values = true := by
  decide +kernel
theorem c2261tlrr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tlrr.values = true := by
  decide +kernel
theorem c2261tlr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536910901) c2261tlrl c2261tlrr (by decide +kernel) c2261tlrl_closed c2261tlrr_closed
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1280017) c2261tll c2261tlr (by decide +kernel) c2261tll_closed c2261tlr_closed
theorem c2261trll_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261trll.values = true := by
  decide +kernel
theorem c2261trlr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261trlr.values = true := by
  decide +kernel
theorem c2261trl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290776619861) c2261trll c2261trlr (by decide +kernel) c2261trll_closed c2261trlr_closed
theorem c2261trrl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261trrl.values = true := by
  decide +kernel
theorem c2261trrr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261trrr.values = true := by
  decide +kernel
theorem c2261trr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2163030746) c2261trrl c2261trrr (by decide +kernel) c2261trrl_closed c2261trrr_closed
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2290709490394) c2261trl c2261trr (by decide +kernel) c2261trl_closed c2261trr_closed
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1603581832021) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 1134777217
noncomputable def c2262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x34f0103070c1300430100c0001c007301
noncomputable def c2262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc3303cb0f200f803230340cdc337032
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2262t⟩
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tl.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262tr.values = true := by
  decide +kernel
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 1) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 1134937217
noncomputable def c2263tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x541ce735029b0739cd54d6b9ce7350014e739cd40a6b9ce7356b5ae739cd400039ce529000107394a400000f05110000000060000000032010008001e0940001e0e529
noncomputable def c2263tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x535a001e135ad6800784d535a03c1cd5ad680f0735029a001e135ad69e0e735001403c1cd40a69e0e7356b5b0739cd40051e0e735535a7839cd40a680f0735
noncomputable def c2263tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432037943093) c2263tll c2263tlr
noncomputable def c2263trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x51e0e6ba029a7839ae94d6c1ce6ba00150739ae80a6c1ce6ba6b5b0739ae80a6b9ce6ba535ae739ae9ad6800099e029a00026794d6800099e0014e739ae9ad6b9ce6ba
noncomputable def c2263trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x53660000e0dad98000383535a001db09ad680076c201120000e0dad680f06ba0014001db080a680f06ba6b5a7839ae800500f06ba535a03c1ae80a680076c2
noncomputable def c2263tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1432000456378) c2263trl c2263trr
noncomputable def c2263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c2263tl c2263tr
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x781e0e839ce7380038000), (unpackWindows 6 3 5 0x1ad6a9ad029a00280020000), c2263t⟩
theorem c2263tll_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tll.values = true := by
  decide +kernel
theorem c2263tlr_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tlr.values = true := by
  decide +kernel
theorem c2263tl_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432037943093) c2263tll c2263tlr (by decide +kernel) c2263tll_closed c2263tlr_closed
theorem c2263trl_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263trl.values = true := by
  decide +kernel
theorem c2263trr_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263trr.values = true := by
  decide +kernel
theorem c2263tr_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1432000456378) c2263trl c2263trr (by decide +kernel) c2263trl_closed c2263trr_closed
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 2) c2263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c2263tl c2263tr (by decide +kernel) c2263tl_closed c2263tr_closed
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 2415097217
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x303f03e30cf0f2c3340f200f8cc103070c1cc04030c0c03013c040cd
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 2415577217
noncomputable def c2265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf070c133043c1cc04f0100c30300c040c1
noncomputable def c2265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c33c3c803e03370cd03cb03e
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4033) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2265t⟩
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tl.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265tr.values = true := by
  decide +kernel
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 1) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4033) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 2413025217
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f04cc10f073c1c3c00c100c303003c30c1
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303c0fec3f8c333c0803ec334302cc0b03e
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 3693025217
noncomputable def c2267tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3343c1cf04fc1c0040c100c00f0c3c30c1
noncomputable def c2267tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30ccf020008302cc0803e
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2267t⟩
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tl.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tr.values = true := by
  decide +kernel
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 4973025217
noncomputable def c2268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcd0f073c13f040c100c00f0c3c30c1
noncomputable def c2268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0f03fb0fe30ccf02c008302cc0803e
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2268t⟩
theorem c2268tl_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tl.values = true := by
  decide +kernel
theorem c2268tr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tr.values = true := by
  decide +kernel
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 16493025217
noncomputable def c2269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc103343c1cf04fc1f0040c100c00f0c3c30c1
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fc0fec3f8c333c0bf02c008302cc0803e
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2269t⟩
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tl.values = true := by
  decide +kernel
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 17773025217
noncomputable def c2270tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3f07fc1f3043c1cf040c1c3040f000c3030c3c0cc1
noncomputable def c2270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30ccc3fc0f80fec3f8f02fc08302c337c02cc0803e
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2270t⟩
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tl.values = true := by
  decide +kernel
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tr.values = true := by
  decide +kernel
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 1133185217
noncomputable def c2271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 6 0xf8c3303340300304302
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2271t⟩
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  decide +kernel
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 1133345217
noncomputable def c2272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0xc33030803e03340300304302
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c2272t⟩
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  decide +kernel
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 2413505217
noncomputable def c2273tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3373c13f040cdc304cc100c303003043c1
noncomputable def c2273tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x303cc3303cf0f3c0f80fecc08f0200fb0fe
noncomputable def c2273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c2273tl c2273tr
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2273t⟩
theorem c2273tl_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tl.values = true := by
  decide +kernel
theorem c2273tr_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273tr.values = true := by
  decide +kernel
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c2273tl c2273tr (by decide +kernel) c2273tl_closed c2273tr_closed
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 1133825217
noncomputable def c2274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33e30ccf330f3430200c00c1033403e
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2274t⟩
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  decide +kernel
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 1134305217
noncomputable def c2275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ccff300ccc333ccc30200f80cd00c00c10f3433e
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2275t⟩
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  decide +kernel
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 1134785217
noncomputable def c2276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33fccb3323cc803ec337cc103370c100c00c13304332
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2276t⟩
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  decide +kernel
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 3695425217
noncomputable def c2277tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc804044d60bab87313582eae00449e0bab8000000006000001e0b1800001582c601cc49e0bab8
noncomputable def c2277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4b98001e1348974175641625d05d590489700076410008001e09400241758254b9905d60958970007641
noncomputable def c2277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 68563457) c2277tll c2277tlr
noncomputable def c2277trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x225cbac16c889700f05b2625c03c16c80002eb05920008782d238002560b48e000003c16492e6000099e
noncomputable def c2277trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x7312bac1cbdcc480f072f0112bac1cbdcc980003834b98782d3592e6560b4d601120000e0c04480f072f
noncomputable def c2277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1689850152370) c2277trl c2277trr
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536872078) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x105d575800f0ac16782c0038000), (unpackWindows 7 3 5 0xc4b889725cc731202240020000), c2277t⟩
theorem c2277tll_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tll.values = true := by
  decide +kernel
theorem c2277tlr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tlr.values = true := by
  decide +kernel
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 68563457) c2277tll c2277tlr (by decide +kernel) c2277tll_closed c2277tlr_closed
theorem c2277trl_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277trl.values = true := by
  decide +kernel
theorem c2277trr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277trr.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1689850152370) c2277trl c2277trr (by decide +kernel) c2277trl_closed c2277trr_closed
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 2) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536872078) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 4975425217
noncomputable def c2278tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x300c803320033403cd03f343ff0003040cf0000c030f00cfc003c1
noncomputable def c2278tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330f0fc3c0cfe0c0cc300f33fc8003e303c8ccf230fc800fe
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2278t⟩
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278tl.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278tr.values = true := by
  decide +kernel
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 2) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 15215425217
noncomputable def c2279tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3fcd0cf340fcd0c33403c10033403cd3ffc0fcf03cfc0f0f0000c0f030033c000c1
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc3f3f0ffcc3cf30cfcc303f0c0cc00fe033f8033e03cc8003e03cf830f3
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 818) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2279t⟩
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tl.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 2) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 818) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 19055425217
noncomputable def c2280tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f8f3efcf803eff343320cf83cd3337ccd0f0403003c00c10334fcd
noncomputable def c2280tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3f3ccff3fcccc33f0ccf3333ccc3f
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2280t⟩
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tl.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280tr.values = true := by
  decide +kernel
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 1) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 1135585217
noncomputable def c2281t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fcc33e30ccf330f3433200c00c1033403e
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2281t⟩
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  decide +kernel
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 15215905217
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33203f343fcd00f3400cd0c33433cd00304f3f03ffc0f0f0000c0f0303f3c003c1
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccfc3f3f0ffcc3cf30cfcc303f0c3cc0cfe0c0cc0f3e000f8033e003f80cf3
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3890) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 2 3 2 0xc0), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 2) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3890) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 1132873217
noncomputable def c2283t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf33fccc330cccf330f3403e00c00c1033433e
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 1 2 2 0x0), c2283t⟩
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  decide +kernel
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 1135449277
noncomputable def c2284t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc0f8c33c0c83fdcff403e03f40c1c304c0c00c0cf033330fd
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2284t⟩
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  decide +kernel
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 1135929277
noncomputable def c2285t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cccf300fb3fdc0cb03ec3f70c103f4ccc00c0c0c03043fd
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c2285t⟩
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  decide +kernel
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 1135449457
noncomputable def c2286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x304cfcf3f3c01f3c0c3c00c3c3033c3c3c
noncomputable def c2286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc33fff703200f83fd03f4cfdf3f4ffd
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2286t⟩
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tl.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tr.values = true := by
  decide +kernel
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 1135929457
noncomputable def c2287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f7c010307c3df0f0cfc00c3c3030f3cfc
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf300f8c3333cfffdf3f43fd3ff7032
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2287t⟩
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tl.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 1) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 3692889537
noncomputable def c2288tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33ff333fc03ff0c3fc303f330fc0cff3303c0ffc0303c0cfc00030cc0c003f003fc000fc
noncomputable def c2288tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xff3c30cf0cf3c0ffe000f803fe0c0cc0ffd303f4c3fd300f73ffc003040fc1003f4cffd
noncomputable def c2288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16380) c2288tl c2288tr
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0x3300), c2288t⟩
theorem c2288tl_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tl.values = true := by
  decide +kernel
theorem c2288tr_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288tr.values = true := by
  decide +kernel
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 2) c2288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16380) c2288tl c2288tr (by decide +kernel) c2288tl_closed c2288tr_closed
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 4972889537
noncomputable def c2289tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1cd726699d4000899a67508b726699d45b9a0bcf2e1ae6cd33cb801160bcf2e1ae682f3cb8011734cf2e16ea8000b9c6baa0002e7000002f3890000000006000004d33890012a0002e716e6cd33cb8
noncomputable def c2289tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x99c48040005e712016baa0bcd39004a82f34e45baa0bcd39000000032015bab34cd391cd700179d4012b34cd39000200179d422dd79a6751cd75e699d422dc005e751aeacd334e4
noncomputable def c2289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 635869652) c2289tll c2289tlr
noncomputable def c2289trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x735c0bcda980024d335c6735d34cda98002000058e22dd34cda988b702f36a622dd79e6ad48b72679ab5735c99e6ad48b70007ab5000899e6ab40025e79aad735c001ead5cd75e79ab5
noncomputable def c2289trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5b9a005dd3dae6801774f6b9b79a5d3c045de6974f5b9b79a5d3c045801774f5b9a99a5d3dae68000383011699a5d3c045800038322dc0001b79cd700006de5b9a0000e0dae6a66974f
noncomputable def c2289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 539964870) c2289trl c2289trr
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 536902317) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0xb82f39a6779a53348000), (unpackWindows 7 3 5 0xe6b88b735cd5b9a022c0020000), c2289t⟩
theorem c2289tll_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tll.values = true := by
  decide +kernel
theorem c2289tlr_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tlr.values = true := by
  decide +kernel
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 635869652) c2289tll c2289tlr (by decide +kernel) c2289tll_closed c2289tlr_closed
theorem c2289trl_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289trl.values = true := by
  decide +kernel
theorem c2289trr_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289trr.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 539964870) c2289trl c2289trr (by decide +kernel) c2289trl_closed c2289trr_closed
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 2) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 536902317) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 16492889537
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xfffc03ff03ffc3cff3f0fc0cff3f3fc003f0303cfc0f003f0000c3f03003fc0f0fc
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff0c0cc03fe03ff830ff3fff4f0fd3cff4f03d003040fc1003f4003e
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262140) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 3 3 2 0xf0c0), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 2) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262140) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 17772889537
noncomputable def c2291tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x896e6799ac6adb99e66b0896de399ac000978e669000266799a46adb78e66b004a8000b9c4b6a0002e7000047337900000000060000002f179000013ccde416da8000b9c
noncomputable def c2291tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x3201000178bc80489680178d45b573ccf2d000200178d46ada005e3516d5c733cb401133ccf2d0044c733cb44b560bc72d16d582f1cb44b571ccf2d12d5cf33cb4
noncomputable def c2291tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 18390916276) c2291tll c2291tlr
noncomputable def c2291trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x896c7335e66adb1ccd79889682f15e6225a0001779ab680005de6ada0bc579800202f14be00091ccd2f9ab68007aad0008001ea948968007aad000800012380024f334be
noncomputable def c2291trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x12d5e6796cf5b5799e5b3d6d5de396cf011378e5b3d2d5de396cf011399e5b3c04480176c74b56005db1d2d580003836adb3ccd79804480003835b560000e0d6d580176c7
noncomputable def c2291tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 590238397926) c2291trl c2291trr
noncomputable def c2291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 107409921) c2291tl c2291tr
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x199e6f1c80179e671ccc1788000), (unpackWindows 7 3 5 0xd5b4896adab4b5602240020000), c2291t⟩
theorem c2291tll_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tll.values = true := by
  decide +kernel
theorem c2291tlr_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tlr.values = true := by
  decide +kernel
theorem c2291tl_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 18390916276) c2291tll c2291tlr (by decide +kernel) c2291tll_closed c2291tlr_closed
theorem c2291trl_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291trl.values = true := by
  decide +kernel
theorem c2291trr_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291trr.values = true := by
  decide +kernel
theorem c2291tr_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 590238397926) c2291trl c2291trr (by decide +kernel) c2291trl_closed c2291trr_closed
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 2) c2291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 107409921) c2291tl c2291tr (by decide +kernel) c2291tl_closed c2291tr_closed
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 1135457217
noncomputable def c2292t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30cf03200f8ffdf3f43fdfff40fd30f7c3df00403033c3cf00304cfd
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2292t⟩
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  decide +kernel
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 1135937217
noncomputable def c2293t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3ccc3333cf0323ff7ffd00fbcfd03f4cfd30f4030f0040c1f0f43fd
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2293t⟩
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  decide +kernel
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 3692929217
noncomputable def c2294tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd303f400c103f04c03d0cfc00ff0000c030f000fc03ff0
noncomputable def c2294tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3c30330c33c33cf000f803fe30ff40ffd33ff40ffe
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2294t⟩
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tl.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294tr.values = true := by
  decide +kernel
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 2) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 4972929217
noncomputable def c2295tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1deb2010112f9be6c12c4be6f9b00000000c80404480ef9b00000000060000000ef5900000f9bd6412c480ef9b0
noncomputable def c2295tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2258001df148964df37a5625937cde958961df37a50008001de940021df37a5225877cde940024df37a5
noncomputable def c2295tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 81703425) c2295tll c2295tlr
noncomputable def c2295trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x2258f9bd33889600ef4ce625803bd33800200ef4ae00080001238896000089e625800022780023e6f4ae
noncomputable def c2295trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x4b1337cd8fd2c49df363f011337cd8fd2c4800763f01120000e0d2c880003830112001d8fc0449df363f
noncomputable def c2295tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1689598227662) c2295trl c2295trr
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1689532790725) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x26f99df37cde03bc0038000), (unpackWindows 6 3 5 0x1896112c4b1202240020000), c2295t⟩
theorem c2295tll_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tll.values = true := by
  decide +kernel
theorem c2295tlr_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tlr.values = true := by
  decide +kernel
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 81703425) c2295tll c2295tlr (by decide +kernel) c2295tll_closed c2295tlr_closed
theorem c2295trl_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295trl.values = true := by
  decide +kernel
theorem c2295trr_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295trr.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1689598227662) c2295trl c2295trr (by decide +kernel) c2295trl_closed c2295trr_closed
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 2) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1689532790725) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 6252929217
noncomputable def c2296tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0fb3fd00fb0fd3f040fd0ff43c1c304cc13fc00300fc33f003073c1
noncomputable def c2296tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfcf0f3f3cfc33cc0f033cccf003f03330cf3fec3f83fe00cf00f
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c2296t⟩
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tl.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tr.values = true := by
  decide +kernel
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 8812929257
noncomputable def c2297t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc33c003e00ff83033003040fc1000c003f000c3000fd
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 1 3 2 0x0), c2297t⟩
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 2) c2297t.values = true := by
  decide +kernel
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 8812929457
noncomputable def c2298tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0xb46d36ba290048adab6d8000936ba29091b2dae8a4b46cb6ba29091b4dae8a4b46c03ba29000200ee8a4246c03ba2900004dab690000000006000002dab690000003cda400022dae8a4
noncomputable def c2298tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x2368b56db39012279b6ce63688007b390008001e6940488007b390122d5b6ce400000032010000d5b480404880f36d8012336adb62368cdab6d88da203cdb600001e6d201
noncomputable def c2298tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433281079000) c2298tll c2298tlr
noncomputable def c2298trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x246cb6ad2dad1b2dab4b6b46c0002a78002000048e246c0002a780022dab4b6246c001e75491b1e6d5c5b46c79b5716d1b356d5c50008d5b571491b356d5c5000879b5716d1b00079d5
noncomputable def c2298trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x44800774f8d92001dd3c0449e6d72f0112d5b5cbe364b56d72f8d9279b5cbed1b00f34b601120000e0c00200f34b6246d36ad2dad1b4dab4b6246c03cd2da36a8000383
noncomputable def c2298tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 618312886) c2298trl c2298trr
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2433265097529) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x3ccf36b56d9b56b6ac0038000), (unpackWindows 6 3 5 0x2d1b12368da202440020000), c2298t⟩
theorem c2298tll_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tll.values = true := by
  decide +kernel
theorem c2298tlr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tlr.values = true := by
  decide +kernel
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433281079000) c2298tll c2298tlr (by decide +kernel) c2298tll_closed c2298tlr_closed
theorem c2298trl_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trl.values = true := by
  decide +kernel
theorem c2298trr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298trr.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 618312886) c2298trl c2298trr (by decide +kernel) c2298trl_closed c2298trr_closed
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 2) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2433265097529) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 15212929577
noncomputable def c2299tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3fc3c3f3f0fc0cff0f03c000c3f03000fc3f03c
noncomputable def c2299tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3f8003e0c3f8f0fd003040fc1003f7f0fd
noncomputable def c2299tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c2299tll c2299tlr
noncomputable def c2299trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffff83ffe3fffbf3fe00ff833fe3cff80ffe
noncomputable def c2299trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfcffc33ff3cffcf0ff3c0fff03f0c3fff0ff
noncomputable def c2299tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12339) c2299trl c2299trr
noncomputable def c2299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258302) c2299tl c2299tr
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2299t⟩
theorem c2299tll_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tll.values = true := by
  decide +kernel
theorem c2299tlr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tlr.values = true := by
  decide +kernel
theorem c2299tl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c2299tll c2299tlr (by decide +kernel) c2299tll_closed c2299tlr_closed
theorem c2299trl_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299trl.values = true := by
  decide +kernel
theorem c2299trr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299trr.values = true := by
  decide +kernel
theorem c2299tr_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12339) c2299trl c2299trr (by decide +kernel) c2299trl_closed c2299trr_closed
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 2) c2299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258302) c2299tl c2299tr (by decide +kernel) c2299tl_closed c2299tr_closed
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 16492929237
noncomputable def c2300tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfc1c3f0700c1cc33000c130304c3f03003003f0000c30030c0fc030cc
noncomputable def c2300tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fcc3fe00ffb03fe0c0cf00fd000f8f03d0ff073fc1003f7003e
noncomputable def c2300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53185) c2300tl c2300tr
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x330ccc00), c2300t⟩
theorem c2300tl_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300tl.values = true := by
  decide +kernel
theorem c2300tr_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300tr.values = true := by
  decide +kernel
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 2) c2300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53185) c2300tl c2300tr (by decide +kernel) c2300tl_closed c2300tr_closed
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 16492929257
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3c0f400fd03f043fcc00304c03d0c3300ff00ffc003f0000c030f00cfc033cc
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc3fff0c0cc03fe03ff830ff3fff40ffd33ff4c3fd3c3f403fd3cff4003e
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 2) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 16492929277
noncomputable def c2302tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x11603d5b8178880f56e05e22005f132388b6a9c4c0116005f1323888017c4c0116daa71317889ea9c4c8e227aa713000055b57900000000060000000f579001167aa7131788b6a9c4c
noncomputable def c2302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x8b980f54b5c46603d52d40021eadaadc4660002e740020007aad0008dab6ab40001eaf2010000dabc806388d5b56e0011756d5b81788d5b56e00000000c8048b98000b9d
noncomputable def c2302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2441824130784) c2302tll c2302tlr
noncomputable def c2302trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x803d56f800255b55be22f156d62988bc00f58a6c47003d629b11c55b58a6c470dab6b1711c1eadac522f0dab6b1711c0007ac5c46756d52d48bc0007ac522f07ab6b14002000058e
noncomputable def c2302trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1788b6ad9d78e22dab675e3889ead9d701167ab675d7889ead9d70116dab675c04580079d75e22001e75d7888000383c470000237804580003838e220000e0e38880079d7
noncomputable def c2302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 600221681886) c2302trl c2302trr
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599640462517) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x2ada80f56d5a7ab40038000), (unpackWindows 7 3 5 0x188e08bc47115e22022c0020000), c2302t⟩
theorem c2302tll_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302tll.values = true := by
  decide +kernel
theorem c2302tlr_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302tlr.values = true := by
  decide +kernel
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2441824130784) c2302tll c2302tlr (by decide +kernel) c2302tll_closed c2302tlr_closed
theorem c2302trl_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302trl.values = true := by
  decide +kernel
theorem c2302trr_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302trr.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 600221681886) c2302trl c2302trr (by decide +kernel) c2302trl_closed c2302trr_closed
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 2) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599640462517) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 16492929337
noncomputable def c2303tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f0f400c103f04f03d00c3030cc000c00c3000fc03ccc
noncomputable def c2303tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3fc3c330cccc30ff030f803fe003f40cfd000f83033
noncomputable def c2303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62269) c2303tl c2303tr
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0x3f30ccc00), (unpackWindows 2 3 2 0xc0), c2303t⟩
theorem c2303tl_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tl.values = true := by
  decide +kernel
theorem c2303tr_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303tr.values = true := by
  decide +kernel
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 2) c2303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62269) c2303tl c2303tr (by decide +kernel) c2303tl_closed c2303tr_closed
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 16492929377
noncomputable def c2304tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3fd3cff400fd03f04f03d3c3f433cc0ff300ff0000c003f00c33000c1
noncomputable def c2304tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ff0fffc3ff30c3cc33f30c3fc03fe03ff8033e3fff4003e03cf83033
noncomputable def c2304t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c2304tl c2304tr
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2304t⟩
theorem c2304tl_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tl.values = true := by
  decide +kernel
theorem c2304tr_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304tr.values = true := by
  decide +kernel
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 2) c2304t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c2304tl c2304tr (by decide +kernel) c2304tl_closed c2304tr_closed
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 16492929397
noncomputable def c2305tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb2f57f5ec2ecb80f57b0012f57f5ec000075fd7900000000060000000f5790000157f5e4004b80f57b0
noncomputable def c2305tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xc8040458019d4cbb220067530045bfa9d4cbb2fd7f5ec00459ea9d4cbb227aa7532ec8bfa9d4c
noncomputable def c2305tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 20390598576) c2305tlll c2305tllr
noncomputable def c2305tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x646757f52f591980f54bd22e757f52f40020007aad0000febc8048b98000c9d646600032748b980f54bd
noncomputable def c2305tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25d8febfb759761eafedd0008febfb740021eafedd6467d7f52f49760007ac565d8001eb149761eafedd
noncomputable def c2305tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 599674311869) c2305tlrl c2305tlrr
noncomputable def c2305tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32174593) c2305tll c2305tlr
noncomputable def c2305trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25d803d629aecb80196690008000163aecbbfa9669012e7aa59a6ecb9ea9669012efea59a404b8019669
noncomputable def c2305trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25d8000239800255fd5be0009d7f56f997675fd8a625d957f629997655fd8a625d9d7f629800200f55be
noncomputable def c2305trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749663307942) c2305trll c2305trlr
noncomputable def c2305trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x25d9d4eaf1c976553abc765d954eaf1c002753abaf01160000e0eec88000383000954eaebc002033abaf
noncomputable def c2305trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xbb22febe7deec89eaf9f70116febe7deec880079d725d80ceaf1d976033abc70116001e75c0459eaf9f7
noncomputable def c2305trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749785226183) c2305trrl c2305trrr
noncomputable def c2305tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749662304486) c2305trl c2305trr
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1749729083101) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 10 3 5 0x3afed5fd003203d5fd79eaf7f527aa40038000), (unpackWindows 8 3 5 0xbb2e025eec8b2ec25d8022c0020000), c2305t⟩
theorem c2305tlll_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tlll.values = true := by
  decide +kernel
theorem c2305tllr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tllr.values = true := by
  decide +kernel
theorem c2305tll_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 20390598576) c2305tlll c2305tllr (by decide +kernel) c2305tlll_closed c2305tllr_closed
theorem c2305tlrl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tlrl.values = true := by
  decide +kernel
theorem c2305tlrr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tlrr.values = true := by
  decide +kernel
theorem c2305tlr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 599674311869) c2305tlrl c2305tlrr (by decide +kernel) c2305tlrl_closed c2305tlrr_closed
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32174593) c2305tll c2305tlr (by decide +kernel) c2305tll_closed c2305tlr_closed
theorem c2305trll_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305trll.values = true := by
  decide +kernel
theorem c2305trlr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305trlr.values = true := by
  decide +kernel
theorem c2305trl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749663307942) c2305trll c2305trlr (by decide +kernel) c2305trll_closed c2305trlr_closed
theorem c2305trrl_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305trrl.values = true := by
  decide +kernel
theorem c2305trrr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305trrr.values = true := by
  decide +kernel
theorem c2305trr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749785226183) c2305trrl c2305trrr (by decide +kernel) c2305trrl_closed c2305trrr_closed
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749662304486) c2305trl c2305trr (by decide +kernel) c2305trl_closed c2305trr_closed
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 2) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1749729083101) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 16492929437
noncomputable def c2306tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cff0f0fcfc3f033fc3c0f3f03c000c3f03000fc030fc
noncomputable def c2306tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3fc003e00ff83033003f4f0fd003040fc13c0f7f0fd
noncomputable def c2306t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259068) c2306tl c2306tr
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2306t⟩
theorem c2306tl_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306tl.values = true := by
  decide +kernel
theorem c2306tr_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306tr.values = true := by
  decide +kernel
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 2) c2306t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259068) c2306tl c2306tr (by decide +kernel) c2306tl_closed c2306tr_closed
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 16492929457
noncomputable def c2307t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fc00fd000f803fe003040fc1000c003f00c3f0f03d
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2307t⟩
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307t.values = true := by
  decide +kernel
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 16492929537
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfc13c0f40ffc0fff000c10c3f003fc000c003f003fc033fc
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff000f803fe3c3f4f3fd3fff40ffe
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 253) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 2) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 253) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 16492929557
noncomputable def c2309tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xfd3c3f400c103f04f03d0c3f033fc000c003f003fc03ffc
noncomputable def c2309tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfffc30330c3fc33ff000f803fe3cff40ffd3fff40ffe
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1021) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2309t⟩
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tl.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309tr.values = true := by
  decide +kernel
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 2) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1021) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
noncomputable def c2310M : Machine 4 := unpackMachine4 16492929577
noncomputable def c2310t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30330c3fc00fd000f803fe003040fc1000c003f00c3f0f03d
noncomputable def c2310S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c2310t⟩
theorem c2310t_closed : every (GhostNGram.checkLocal c2310M c2310S 2) c2310t.values = true := by
  decide +kernel
noncomputable def c2310 : VerifiedNonhalting4 := ⟨c2310M,
  GhostNGram.check_neverHalts c2310M c2310S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2310t_closed)⟩
noncomputable def c2311M : Machine 4 := unpackMachine4 16492929597
noncomputable def c2311tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fd3c3f4f03d003040fc1003f433fc03ff030fc000c003f000ff03ffc
noncomputable def c2311tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfff0fffc03ff03fcc30ff0cffc03fe03ff8fffd3cff43ffd000f83033
noncomputable def c2311t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c2311tl c2311tr
noncomputable def c2311S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 2 3 2 0xc0), c2311t⟩
theorem c2311tl_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tl.values = true := by
  decide +kernel
theorem c2311tr_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311tr.values = true := by
  decide +kernel
theorem c2311t_closed : every (GhostNGram.checkLocal c2311M c2311S 2) c2311t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c2311tl c2311tr (by decide +kernel) c2311tl_closed c2311tr_closed
noncomputable def c2311 : VerifiedNonhalting4 := ⟨c2311M,
  GhostNGram.check_neverHalts c2311M c2311S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2311t_closed)⟩
noncomputable def c2312M : Machine 4 := unpackMachine4 17772929237
noncomputable def c2312tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30fc133f0700c1ccf3000c103f07000c3033303f0000c003f030fc033cc
noncomputable def c2312tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffcc3fc3033c0ff8c3fefc0cc003e3c0fb00fdcff0400fd3c3f403fe
noncomputable def c2312t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16321) c2312tl c2312tr
noncomputable def c2312S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2312t⟩
theorem c2312tl_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tl.values = true := by
  decide +kernel
theorem c2312tr_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312tr.values = true := by
  decide +kernel
theorem c2312t_closed : every (GhostNGram.checkLocal c2312M c2312S 2) c2312t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16321) c2312tl c2312tr (by decide +kernel) c2312tl_closed c2312tr_closed
noncomputable def c2312 : VerifiedNonhalting4 := ⟨c2312M,
  GhostNGram.check_neverHalts c2312M c2312S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2312t_closed)⟩
noncomputable def c2313M : Machine 4 := unpackMachine4 17772929257
noncomputable def c2313tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x44bd6f5d84c52f5bd761314bd73b44011203bd76131480ef5d8011203ced1131480f3b440000000060000000f36900000f5cda40044bd73b44
noncomputable def c2313tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x89b00077cd8a6c001df340022deb9a52262b7ae696298adeb9a5000877ae6948989deb9a5000079b48040002e6d2010008001e6962989deb9a5
noncomputable def c2313tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 12801) c2313tll c2313tlr
noncomputable def c2313trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x229880ef4ae2262f5bd2b88988000a9e8a620002a7889880ef4ae2262001e75629880079d58a6c77adf3489b2deb7cd8a6cb7adf34002000048e
noncomputable def c2313trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x112b7ae33d314adeb8bf0112001e33c0449deb8cf4c6a0000e0d31480078bf000803cd2d80023d734b601120000e0d3149deb8bf
noncomputable def c2313tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2377463035054) c2313trl c2313trr
noncomputable def c2313t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 591394682829) c2313tl c2313tr
noncomputable def c2313S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x7ae603cdeb780ef5bd677ac0038000), (unpackWindows 6 3 5 0x229891314c5202240020000), c2313t⟩
theorem c2313tll_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tll.values = true := by
  decide +kernel
theorem c2313tlr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tlr.values = true := by
  decide +kernel
theorem c2313tl_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 12801) c2313tll c2313tlr (by decide +kernel) c2313tll_closed c2313tlr_closed
theorem c2313trl_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313trl.values = true := by
  decide +kernel
theorem c2313trr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313trr.values = true := by
  decide +kernel
theorem c2313tr_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2377463035054) c2313trl c2313trr (by decide +kernel) c2313trl_closed c2313trr_closed
theorem c2313t_closed : every (GhostNGram.checkLocal c2313M c2313S 2) c2313t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 591394682829) c2313tl c2313tr (by decide +kernel) c2313tl_closed c2313tr_closed
noncomputable def c2313 : VerifiedNonhalting4 := ⟨c2313M,
  GhostNGram.check_neverHalts c2313M c2313S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2313t_closed)⟩
noncomputable def c2314M : Machine 4 := unpackMachine4 17772929297
noncomputable def c2314tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x333ccc0f30c3cc0cf30c3f0000c003f0c0fc003cc
noncomputable def c2314tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc03f73fc1003f4cfc1c03040fc1c3f043fc1
noncomputable def c2314tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 193) c2314tll c2314tlr
noncomputable def c2314trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ff8f03e00ff8303ecc3f4f0fd000fb303e
noncomputable def c2314trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcc3fcc0ff0c3fc00ff0c0ccf033fc0cf00ff
noncomputable def c2314tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50174) c2314trl c2314trr
noncomputable def c2314t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c2314tl c2314tr
noncomputable def c2314S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30ccc00), c2314t⟩
theorem c2314tll_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tll.values = true := by
  decide +kernel
theorem c2314tlr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tlr.values = true := by
  decide +kernel
theorem c2314tl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 193) c2314tll c2314tlr (by decide +kernel) c2314tll_closed c2314tlr_closed
theorem c2314trl_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trl.values = true := by
  decide +kernel
theorem c2314trr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314trr.values = true := by
  decide +kernel
theorem c2314tr_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50174) c2314trl c2314trr (by decide +kernel) c2314trl_closed c2314trr_closed
theorem c2314t_closed : every (GhostNGram.checkLocal c2314M c2314S 2) c2314t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c2314tl c2314tr (by decide +kernel) c2314tl_closed c2314tr_closed
noncomputable def c2314 : VerifiedNonhalting4 := ⟨c2314M,
  GhostNGram.check_neverHalts c2314M c2314S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2314t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part120
