import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part079
noncomputable def c2221M : Machine 4 := unpackMachine4 17387999207
noncomputable def c2221t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc3ef0cc0ff03cbc3df0c80310003c0030f4c3e
noncomputable def c2221S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2221t⟩
theorem c2221t_closed : every (GhostNGram.checkLocal c2221M c2221S 1) c2221t.values = true := by
  decide +kernel
noncomputable def c2221 : VerifiedNonhalting4 := ⟨c2221M,
  GhostNGram.check_neverHalts c2221M c2221S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2221t_closed)⟩
noncomputable def c2222M : Machine 4 := unpackMachine4 17391199207
noncomputable def c2222t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc3ef0cc0ff03cbc3df0c80310003c0030f4c3e
noncomputable def c2222S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2222t⟩
theorem c2222t_closed : every (GhostNGram.checkLocal c2222M c2222S 1) c2222t.values = true := by
  decide +kernel
noncomputable def c2222 : VerifiedNonhalting4 := ⟨c2222M,
  GhostNGram.check_neverHalts c2222M c2222S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2222t_closed)⟩
noncomputable def c2223M : Machine 4 := unpackMachine4 17403999207
noncomputable def c2223tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3e03f80f20fc8c3e30f7c3d0003c0000c7c32
noncomputable def c2223tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ffc0ff33ffcfffffbc33f3f83fe3ff8c3f
noncomputable def c2223t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2223tl c2223tr
noncomputable def c2223S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2223t⟩
theorem c2223tl_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tl.values = true := by
  decide +kernel
theorem c2223tr_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223tr.values = true := by
  decide +kernel
theorem c2223t_closed : every (GhostNGram.checkLocal c2223M c2223S 1) c2223t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2223tl c2223tr (by decide +kernel) c2223tl_closed c2223tr_closed
noncomputable def c2223 : VerifiedNonhalting4 := ⟨c2223M,
  GhostNGram.check_neverHalts c2223M c2223S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2223t_closed)⟩
noncomputable def c2224M : Machine 4 := unpackMachine4 17407199207
noncomputable def c2224t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33ffcff30ffc3ef0cc0ff03cbc3df0c80310003c0030f4c3e
noncomputable def c2224S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2224t⟩
theorem c2224t_closed : every (GhostNGram.checkLocal c2224M c2224S 1) c2224t.values = true := by
  decide +kernel
noncomputable def c2224 : VerifiedNonhalting4 := ⟨c2224M,
  GhostNGram.check_neverHalts c2224M c2224S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2224t_closed)⟩
noncomputable def c2225M : Machine 4 := unpackMachine4 17413447547
noncomputable def c2225tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f133c7cf1f0c403130c40f10ff00fcc3f003c0003000c0f33fc
noncomputable def c2225tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xfff30fccffff383ce3f3bc33333bc0e03380f2ffc7c320fcbcce
noncomputable def c2225t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c2225tl c2225tr
noncomputable def c2225S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2225t⟩
theorem c2225tl_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tl.values = true := by
  decide +kernel
theorem c2225tr_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225tr.values = true := by
  decide +kernel
theorem c2225t_closed : every (GhostNGram.checkLocal c2225M c2225S 1) c2225t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c2225tl c2225tr (by decide +kernel) c2225tl_closed c2225tr_closed
noncomputable def c2225 : VerifiedNonhalting4 := ⟨c2225M,
  GhostNGram.check_neverHalts c2225M c2225S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2225t_closed)⟩
noncomputable def c2226M : Machine 4 := unpackMachine4 17429447227
noncomputable def c2226tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x3be059365616f8164d9583be000165416f8000595000205936561eb780b482c01df26da0b000049b681c00000000401eb780b481c01de02d20b1eb7c9b682c
noncomputable def c2226tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ade0000e080000045382000126c9b04077c9b26c17adf26c9b04000000228101de02c9b05e7480002813be0d9365616f8364d9587ad20000a05eb780b26c1
noncomputable def c2226tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2204424536) c2226tll c2226tlr
noncomputable def c2226trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x7ade0015728077964d5ca000ed936cf8ef5b64db3e5bd6d936cf8003964db3e3bd65936cf8ef58005a2601de00016296f38005a265bd600168996f5964db3e
noncomputable def c2226trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xef5c9b27b75bd726c9edcef580b27b75bd602c9edc003c9b27b73bd6000120d6f5800079701ded935729eb7b64d5ca5bce000120c0038002797
noncomputable def c2226tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110865593802) c2226trl c2226trr
noncomputable def c2226t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 56939394) c2226tl c2226tr
noncomputable def c2226S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 5 0x126c8059364d2c9a00140010000), (unpackWindows 7 3 5 0xf5bc077adeb3bd6b79c0038000), c2226t⟩
theorem c2226tll_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tll.values = true := by
  decide +kernel
theorem c2226tlr_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tlr.values = true := by
  decide +kernel
theorem c2226tl_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2204424536) c2226tll c2226tlr (by decide +kernel) c2226tll_closed c2226tlr_closed
theorem c2226trl_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226trl.values = true := by
  decide +kernel
theorem c2226trr_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226trr.values = true := by
  decide +kernel
theorem c2226tr_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110865593802) c2226trl c2226trr (by decide +kernel) c2226trl_closed c2226trr_closed
theorem c2226t_closed : every (GhostNGram.checkLocal c2226M c2226S 2) c2226t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 56939394) c2226tl c2226tr (by decide +kernel) c2226tl_closed c2226tr_closed
noncomputable def c2226 : VerifiedNonhalting4 := ⟨c2226M,
  GhostNGram.check_neverHalts c2226M c2226S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2226t_closed)⟩
noncomputable def c2227M : Machine 4 := unpackMachine4 17429447247
noncomputable def c2227tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3203c80f1c0c7c31c3c4f0cfc33c0c0000c0c0c30031
noncomputable def c2227tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0ccc3ff0ffc0e3338ff2f3c83f2ffcbcce
noncomputable def c2227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c2227tl c2227tr
noncomputable def c2227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2227t⟩
theorem c2227tl_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tl.values = true := by
  decide +kernel
theorem c2227tr_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227tr.values = true := by
  decide +kernel
theorem c2227t_closed : every (GhostNGram.checkLocal c2227M c2227S 1) c2227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c2227tl c2227tr (by decide +kernel) c2227tl_closed c2227tr_closed
noncomputable def c2227 : VerifiedNonhalting4 := ⟨c2227M,
  GhostNGram.check_neverHalts c2227M c2227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2227t_closed)⟩
noncomputable def c2228M : Machine 4 := unpackMachine4 17429447267
noncomputable def c2228tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3200c7031f0c4f0c000030ccc33f0c
noncomputable def c2228tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fcccec3c8cf2f3cbcce
noncomputable def c2228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2228tl c2228tr
noncomputable def c2228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2228t⟩
theorem c2228tl_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tl.values = true := by
  decide +kernel
theorem c2228tr_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228tr.values = true := by
  decide +kernel
theorem c2228t_closed : every (GhostNGram.checkLocal c2228M c2228S 1) c2228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2228tl c2228tr (by decide +kernel) c2228tl_closed c2228tr_closed
noncomputable def c2228 : VerifiedNonhalting4 := ⟨c2228M,
  GhostNGram.check_neverHalts c2228M c2228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2228t_closed)⟩
noncomputable def c2229M : Machine 4 := unpackMachine4 17429447327
noncomputable def c2229tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a422818ade5a49b64003b692b448ad20000a04000000228101e202d24b0078c9b492c000000004000004ad21000001495a4700039692b44
noncomputable def c2229tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c574959f2cf158000483000e000a25c003da4289701e32b49628f158005a2600000114e08000484538201e20001628f15d24da3e
noncomputable def c2229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385777338073) c2229tl c2229tr
noncomputable def c2229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1495a4da00b495a4da48b49524d000b69080010000), (unpackWindows 4 3 5 0x1e278ac0038000), c2229t⟩
theorem c2229tl_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tl.values = true := by
  decide +kernel
theorem c2229tr_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229tr.values = true := by
  decide +kernel
theorem c2229t_closed : every (GhostNGram.checkLocal c2229M c2229S 2) c2229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385777338073) c2229tl c2229tr (by decide +kernel) c2229tl_closed c2229tr_closed
noncomputable def c2229 : VerifiedNonhalting4 := ⟨c2229M,
  GhostNGram.check_neverHalts c2229M c2229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2229t_closed)⟩
noncomputable def c2230M : Machine 4 := unpackMachine4 17429447367
noncomputable def c2230tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da5a42764000004538201db484e744076c2739d101db39ce74407780b482c7ad20000a040004e7481c00000000400000427481c0001485a0700000002281
noncomputable def c2230tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf39d1b0c003d2166c33bd6000120c0038002797000f09d1b0c003c273a36000f39ce8d8ef58005a2600010b40e08077800058a000f484e8d80039690b3e
noncomputable def c2230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 82379650) c2230tl c2230tr
noncomputable def c2230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1485a73a4274016939ce139d2132d2000140010000), (unpackWindows 4 3 5 0x1de77ac0038000), c2230t⟩
theorem c2230tl_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tl.values = true := by
  decide +kernel
theorem c2230tr_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230tr.values = true := by
  decide +kernel
theorem c2230t_closed : every (GhostNGram.checkLocal c2230M c2230S 2) c2230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 82379650) c2230tl c2230tr (by decide +kernel) c2230tl_closed c2230tr_closed
noncomputable def c2230 : VerifiedNonhalting4 := ⟨c2230M,
  GhostNGram.check_neverHalts c2230M c2230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2230t_closed)⟩
noncomputable def c2231M : Machine 4 := unpackMachine4 17429447467
noncomputable def c2231t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ff0ccc3f3338cf2f3cbccef0c8031f0c4f3c000033cfcf00f2
noncomputable def c2231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2231t⟩
theorem c2231t_closed : every (GhostNGram.checkLocal c2231M c2231S 1) c2231t.values = true := by
  decide +kernel
noncomputable def c2231 : VerifiedNonhalting4 := ⟨c2231M,
  GhostNGram.check_neverHalts c2231M c2231S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2231t_closed)⟩
noncomputable def c2232M : Machine 4 := unpackMachine4 17429447527
noncomputable def c2232tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xf15cd8cbbc01e2c65e6b0078cd979ac3c56c632ef00005e7799c000000004000004ef3100000149de67007880b49ac
noncomputable def c2232tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x13114e080005e6228100000114e0a2b480002813c5779b2ef00039693bc4000ecbcef100000002281
noncomputable def c2232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1036649941948) c2232tll c2232tlr
noncomputable def c2232trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x8ade5a4d97a2b7d26c65e8adf79b197a2b7b18c65e01e2cbcd628078cef358a3c56001689a2b7cd8c65e
noncomputable def c2232trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3c5779ddf3cf15cd977cf3c5749ddf3c003de628978adf3bcd978f158000483000e000a25cf15b1977cf
noncomputable def c2232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385773540958) c2232trl c2232trr
noncomputable def c2232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 32346473866) c2232tl c2232tr
noncomputable def c2232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 16 3 5 0xbcef49de6cbb19701693bcd9799693bcd949b26c6318c000b79880010000), (unpackWindows 4 3 5 0x1e278ac0038000), c2232t⟩
theorem c2232tll_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tll.values = true := by
  decide +kernel
theorem c2232tlr_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tlr.values = true := by
  decide +kernel
theorem c2232tl_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1036649941948) c2232tll c2232tlr (by decide +kernel) c2232tll_closed c2232tlr_closed
theorem c2232trl_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232trl.values = true := by
  decide +kernel
theorem c2232trr_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232trr.values = true := by
  decide +kernel
theorem c2232tr_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385773540958) c2232trl c2232trr (by decide +kernel) c2232trl_closed c2232trr_closed
theorem c2232t_closed : every (GhostNGram.checkLocal c2232M c2232S 2) c2232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 32346473866) c2232tl c2232tr (by decide +kernel) c2232tl_closed c2232tr_closed
noncomputable def c2232 : VerifiedNonhalting4 := ⟨c2232M,
  GhostNGram.check_neverHalts c2232M c2232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2232t_closed)⟩
noncomputable def c2233M : Machine 4 := unpackMachine4 17429447567
noncomputable def c2233tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x79d20000a05b36d2368cc01db68da331b36da368cc000168da27007780b48ac00000000401b3780b489c000148da270076d2368cc
noncomputable def c2233tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xed9c6d1b369bce0016898ef58005a26000f1b46cd800046d138200000008a05b37800038200000114e08077800058a
noncomputable def c2233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2110036902529) c2233tll c2233tlr
noncomputable def c2233trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3bd6000120c076c6d19da6cdb1b4676a6f380004836cda001674807696919da000e5a46cf8ed99691b3e9b665a46cf9b3696919da
noncomputable def c2233trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x26d9da366c79b6748d9b1c003da366c73b6768d9b1c003d2366c7000e0009e5ced980b46c79b6602d1b1ced9d2366c7
noncomputable def c2233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669724829591) c2233trl c2233trr
noncomputable def c2233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2669799086902) c2233tl c2233tr
noncomputable def c2233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0xb46d48d805a46d12d2200140010000), (unpackWindows 10 3 5 0x26d99db36cde03bdb3680ed3bd7379c0038000), c2233t⟩
theorem c2233tll_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233tll.values = true := by
  decide +kernel
theorem c2233tlr_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233tlr.values = true := by
  decide +kernel
theorem c2233tl_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2110036902529) c2233tll c2233tlr (by decide +kernel) c2233tll_closed c2233tlr_closed
theorem c2233trl_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233trl.values = true := by
  decide +kernel
theorem c2233trr_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233trr.values = true := by
  decide +kernel
theorem c2233tr_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669724829591) c2233trl c2233trr (by decide +kernel) c2233trl_closed c2233trr_closed
theorem c2233t_closed : every (GhostNGram.checkLocal c2233M c2233S 2) c2233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2669799086902) c2233tl c2233tr (by decide +kernel) c2233tl_closed c2233tr_closed
noncomputable def c2233 : VerifiedNonhalting4 := ⟨c2233M,
  GhostNGram.check_neverHalts c2233M c2233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2233t_closed)⟩
noncomputable def c2234M : Machine 4 := unpackMachine4 17432655207
noncomputable def c2234tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f03133303ccc0000c7c0c00000000c0303000cc0
noncomputable def c2234tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c0c8f30dfcc34030d0ccc4f331fccc4330d
noncomputable def c2234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 817) c2234tll c2234tlr
noncomputable def c2234trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc33bfcf23c3380cf2003c8f0f2fc3c8fcf2
noncomputable def c2234trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfff03f0ccfff0330f338fcceff338303f
noncomputable def c2234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3278) c2234trl c2234trr
noncomputable def c2234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258098) c2234tl c2234tr
noncomputable def c2234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2234t⟩
theorem c2234tll_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tll.values = true := by
  decide +kernel
theorem c2234tlr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tlr.values = true := by
  decide +kernel
theorem c2234tl_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 817) c2234tll c2234tlr (by decide +kernel) c2234tll_closed c2234tlr_closed
theorem c2234trl_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234trl.values = true := by
  decide +kernel
theorem c2234trr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234trr.values = true := by
  decide +kernel
theorem c2234tr_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3278) c2234trl c2234trr (by decide +kernel) c2234trl_closed c2234trr_closed
theorem c2234t_closed : every (GhostNGram.checkLocal c2234M c2234S 2) c2234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258098) c2234tl c2234tr (by decide +kernel) c2234tl_closed c2234tr_closed
noncomputable def c2234 : VerifiedNonhalting4 := ⟨c2234M,
  GhostNGram.check_neverHalts c2234M c2234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2234t_closed)⟩
noncomputable def c2235M : Machine 4 := unpackMachine4 17432735207
noncomputable def c2235t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ccc3f333bc3203cbcce3cf7c310cf7cc00000cc000c7f3d
noncomputable def c2235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2235t⟩
theorem c2235t_closed : every (GhostNGram.checkLocal c2235M c2235S 1) c2235t.values = true := by
  decide +kernel
noncomputable def c2235 : VerifiedNonhalting4 := ⟨c2235M,
  GhostNGram.check_neverHalts c2235M c2235S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2235t_closed)⟩
noncomputable def c2236M : Machine 4 := unpackMachine4 17435847207
noncomputable def c2236tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1da00016280003a3471e00000114e08000468e3820000eb38e08079ba318d101e718c6344000000228100000000401ab4800028101e74746344079968e8d9
noncomputable def c2236tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xf18d26ec003d1d69bb3b56000120c0038002697000ee8d26ec003d1d1a4e000ee8c693807680b472e00014759c78ed58005a26000e5a3acd8003c631a4e
noncomputable def c2236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 73615134) c2236tl c2236tr
noncomputable def c2236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1475a31a3a34016918c5d18d1d12d1c00140010000), (unpackWindows 4 3 5 0x1da76ac0038000), c2236t⟩
theorem c2236tl_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tl.values = true := by
  decide +kernel
theorem c2236tr_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236tr.values = true := by
  decide +kernel
theorem c2236t_closed : every (GhostNGram.checkLocal c2236M c2236S 2) c2236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 73615134) c2236tl c2236tr (by decide +kernel) c2236tl_closed c2236tr_closed
noncomputable def c2236 : VerifiedNonhalting4 := ⟨c2236M,
  GhostNGram.check_neverHalts c2236M c2236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2236t_closed)⟩
noncomputable def c2237M : Machine 4 := unpackMachine4 17439047207
noncomputable def c2237t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f3f0cfcf3f30ffccef0cfc3ff3c80f233cbc310000031f0c8cce
noncomputable def c2237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2237t⟩
theorem c2237t_closed : every (GhostNGram.checkLocal c2237M c2237S 1) c2237t.values = true := by
  decide +kernel
noncomputable def c2237 : VerifiedNonhalting4 := ⟨c2237M,
  GhostNGram.check_neverHalts c2237M c2237S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2237t_closed)⟩
noncomputable def c2238M : Machine 4 := unpackMachine4 17445447327
noncomputable def c2238t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc3f03c8cfef3f8031f0c4c0c000000cf033c32
noncomputable def c2238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2238t⟩
theorem c2238t_closed : every (GhostNGram.checkLocal c2238M c2238S 1) c2238t.values = true := by
  decide +kernel
noncomputable def c2238 : VerifiedNonhalting4 := ⟨c2238M,
  GhostNGram.check_neverHalts c2238M c2238S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2238t_closed)⟩
noncomputable def c2239M : Machine 4 := unpackMachine4 17445447527
noncomputable def c2239tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0xaae33cb72f2ab8dfadcbcaae2d6b72f2ab8e5adcbcaae3d6b72f000076fdb9c01ea09e6eb2abd8000994000000004000005fb710000019bf6e7007ab73dbac
noncomputable def c2239tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x5c5f96b5b91717f5ad6e45c5fdbf5b71717b73d6dc5c5ed6b5b90003e7b7ed45c5e09e5b70f55f5b9ec43d56d6e7b10f55e5b9ec4000f3cdfb51717e6fd6dc
noncomputable def c2239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2935853079740) c2239tll c2239tlr
noncomputable def c2239trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x1eb9edd628f558005da600017114e0807a800058a01eb7edd62800000022810001db88a04f558013cec5c5f7eb5b91717e7ad6e4aad20000a040000045382
noncomputable def c2239trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xf55f6fd8df3d56dcf637c0038002a97000fdb8aa5cf55e6fd8dfaae396e5fdaab8f5b97f6aae37eddfdaab8e7b77f6aae2d6e5fd8f558000483
noncomputable def c2239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2935827429366) c2239trl c2239trr
noncomputable def c2239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586939221732) c2239tl c2239tr
noncomputable def c2239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 5 0x6e7bdbf737e8279eb7396e5adce7b7bf6f3cdc009e7adbf5b3cb7ad6e5ad6b5bdb880010000), (unpackWindows 5 3 5 0xf5aae27aac0038000), c2239t⟩
theorem c2239tll_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tll.values = true := by
  decide +kernel
theorem c2239tlr_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tlr.values = true := by
  decide +kernel
theorem c2239tl_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2935853079740) c2239tll c2239tlr (by decide +kernel) c2239tll_closed c2239tlr_closed
theorem c2239trl_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239trl.values = true := by
  decide +kernel
theorem c2239trr_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239trr.values = true := by
  decide +kernel
theorem c2239tr_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2935827429366) c2239trl c2239trr (by decide +kernel) c2239trl_closed c2239trr_closed
theorem c2239t_closed : every (GhostNGram.checkLocal c2239M c2239S 2) c2239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586939221732) c2239tl c2239tr (by decide +kernel) c2239tl_closed c2239tr_closed
noncomputable def c2239 : VerifiedNonhalting4 := ⟨c2239M,
  GhostNGram.check_neverHalts c2239M c2239S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2239t_closed)⟩
noncomputable def c2240M : Machine 4 := unpackMachine4 17461447227
noncomputable def c2240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4fccff30031c3303cc000000c03333cc
noncomputable def c2240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcfef0ccc3f33cbcf2f0c80f2c3c8cfe
noncomputable def c2240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15409) c2240tl c2240tr
noncomputable def c2240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2240t⟩
theorem c2240tl_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tl.values = true := by
  decide +kernel
theorem c2240tr_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240tr.values = true := by
  decide +kernel
theorem c2240t_closed : every (GhostNGram.checkLocal c2240M c2240S 1) c2240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15409) c2240tl c2240tr (by decide +kernel) c2240tl_closed c2240tr_closed
noncomputable def c2240 : VerifiedNonhalting4 := ⟨c2240M,
  GhostNGram.check_neverHalts c2240M c2240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2240t_closed)⟩
noncomputable def c2241M : Machine 4 := unpackMachine4 17461447287
noncomputable def c2241tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cbc3200c7031f0c73cc3f330cc00000cc0f33fcc
noncomputable def c2241tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ff0ff00fcc3ff0fccfef3fbcf2c3c8cf230fbc33
noncomputable def c2241t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2241tl c2241tr
noncomputable def c2241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2241t⟩
theorem c2241tl_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tl.values = true := by
  decide +kernel
theorem c2241tr_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241tr.values = true := by
  decide +kernel
theorem c2241t_closed : every (GhostNGram.checkLocal c2241M c2241S 1) c2241t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2241tl c2241tr (by decide +kernel) c2241tl_closed c2241tr_closed
noncomputable def c2241 : VerifiedNonhalting4 := ⟨c2241M,
  GhostNGram.check_neverHalts c2241M c2241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2241t_closed)⟩
noncomputable def c2242M : Machine 4 := unpackMachine4 17461447327
noncomputable def c2242tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x5a422818ade5ac9b64003b6b2b448ad20000a04000000228101e202d64b0078c9b592c000000004000004ad21000001595a47000396b2b44
noncomputable def c2242tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3c575959f2cf158000483000e000a25c003da4289701e32b49628f158005aa600000114e08000484538201e20001628f15d64dabe
noncomputable def c2242t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2385777469145) c2242tl c2242tr
noncomputable def c2242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1595a4da80b595a4dac8b59564d000b69080010000), (unpackWindows 4 3 5 0x1e278ac0038000), c2242t⟩
theorem c2242tl_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242tl.values = true := by
  decide +kernel
theorem c2242tr_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242tr.values = true := by
  decide +kernel
theorem c2242t_closed : every (GhostNGram.checkLocal c2242M c2242S 2) c2242t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2385777469145) c2242tl c2242tr (by decide +kernel) c2242tl_closed c2242tr_closed
noncomputable def c2242 : VerifiedNonhalting4 := ⟨c2242M,
  GhostNGram.check_neverHalts c2242M c2242S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2242t_closed)⟩
noncomputable def c2243M : Machine 4 := unpackMachine4 17461447387
noncomputable def c2243tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf3f2fc3c833f2003c8f032fc0c8f0f2000c4f3ccfcf33f0cc00000f0cc0cf33f031
noncomputable def c2243tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3f0ffffcfcf0ff0fcfff33f03cfcff3f0ccfc303ffc0fff0fefc0f8f0fefc0ccf33f
noncomputable def c2243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259058) c2243tl c2243tr
noncomputable def c2243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c2243t⟩
theorem c2243tl_closed : every (GhostNGram.checkLocal c2243M c2243S 2) c2243tl.values = true := by
  decide +kernel
theorem c2243tr_closed : every (GhostNGram.checkLocal c2243M c2243S 2) c2243tr.values = true := by
  decide +kernel
theorem c2243t_closed : every (GhostNGram.checkLocal c2243M c2243S 2) c2243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259058) c2243tl c2243tr (by decide +kernel) c2243tl_closed c2243tr_closed
noncomputable def c2243 : VerifiedNonhalting4 := ⟨c2243M,
  GhostNGram.check_neverHalts c2243M c2243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2243t_closed)⟩
noncomputable def c2244M : Machine 4 := unpackMachine4 17461447467
noncomputable def c2244t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0ccc3f03c8cfef3f8031f0c4ffc00003fcfff3c32
noncomputable def c2244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2244t⟩
theorem c2244t_closed : every (GhostNGram.checkLocal c2244M c2244S 1) c2244t.values = true := by
  decide +kernel
noncomputable def c2244 : VerifiedNonhalting4 := ⟨c2244M,
  GhostNGram.check_neverHalts c2244M c2244S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2244t_closed)⟩
noncomputable def c2245M : Machine 4 := unpackMachine4 17461447487
noncomputable def c2245tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c32fff0031f0c43fc0000cfcf3f0ffc
noncomputable def c2245tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ffc3f33ffc33f0f8cfef3f8c3f
noncomputable def c2245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2245tl c2245tr
noncomputable def c2245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2245t⟩
theorem c2245tl_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tl.values = true := by
  decide +kernel
theorem c2245tr_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245tr.values = true := by
  decide +kernel
theorem c2245t_closed : every (GhostNGram.checkLocal c2245M c2245S 1) c2245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2245tl c2245tr (by decide +kernel) c2245tl_closed c2245tr_closed
noncomputable def c2245 : VerifiedNonhalting4 := ⟨c2245M,
  GhostNGram.check_neverHalts c2245M c2245S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2245t_closed)⟩
noncomputable def c2246M : Machine 4 := unpackMachine4 17461447527
noncomputable def c2246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf032fc0c40f31ffff03ffc3fff00031fcff033fc3cff0f0fc000000fc0fc3f00ffc
noncomputable def c2246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfcfffffff0fcfff0330c0fff0fffcff8f0fefc3f8fff2033c8f3f2fc0fbfffe
noncomputable def c2246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 242) c2246tl c2246tr
noncomputable def c2246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2246t⟩
theorem c2246tl_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tl.values = true := by
  decide +kernel
theorem c2246tr_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246tr.values = true := by
  decide +kernel
theorem c2246t_closed : every (GhostNGram.checkLocal c2246M c2246S 2) c2246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 242) c2246tl c2246tr (by decide +kernel) c2246tl_closed c2246tr_closed
noncomputable def c2246 : VerifiedNonhalting4 := ⟨c2246M,
  GhostNGram.check_neverHalts c2246M c2246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2246t_closed)⟩
noncomputable def c2247M : Machine 4 := unpackMachine4 17461447567
noncomputable def c2247tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3ffc3cff3f3fc03ff3f0fc000000fc03c3f033fc
noncomputable def c2247tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xff2003c80cf23cfc80f31ffff00031fc0c4f032
noncomputable def c2247tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65532) c2247tll c2247tlr
noncomputable def c2247trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xfffefcff80ffe0fff833fefc0f8f0fefc3f8f3fe
noncomputable def c2247trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xffffff3ff0fffff0fffc0cc303f0fcfc33ff
noncomputable def c2247tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262142) c2247trl c2247trr
noncomputable def c2247t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65522) c2247tl c2247tr
noncomputable def c2247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 4 3 2 0xfcf0c0), c2247t⟩
theorem c2247tll_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tll.values = true := by
  decide +kernel
theorem c2247tlr_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tlr.values = true := by
  decide +kernel
theorem c2247tl_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65532) c2247tll c2247tlr (by decide +kernel) c2247tll_closed c2247tlr_closed
theorem c2247trl_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247trl.values = true := by
  decide +kernel
theorem c2247trr_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247trr.values = true := by
  decide +kernel
theorem c2247tr_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262142) c2247trl c2247trr (by decide +kernel) c2247trl_closed c2247trr_closed
theorem c2247t_closed : every (GhostNGram.checkLocal c2247M c2247S 2) c2247t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65522) c2247tl c2247tr (by decide +kernel) c2247tl_closed c2247tr_closed
noncomputable def c2247 : VerifiedNonhalting4 := ⟨c2247M,
  GhostNGram.check_neverHalts c2247M c2247S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2247t_closed)⟩
noncomputable def c2248M : Machine 4 := unpackMachine4 17467847207
noncomputable def c2248t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3ffcc3f33ffffe0ff8ffef0cccfe0fcbc3ef0c800000c7c3103cbcfe
noncomputable def c2248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2248t⟩
theorem c2248t_closed : every (GhostNGram.checkLocal c2248M c2248S 1) c2248t.values = true := by
  decide +kernel
noncomputable def c2248 : VerifiedNonhalting4 := ⟨c2248M,
  GhostNGram.check_neverHalts c2248M c2248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2248t_closed)⟩
noncomputable def c2249M : Machine 4 := unpackMachine4 17471047207
noncomputable def c2249t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffff0ccc3f0ffc0f233fbc310000031f0cbcfe
noncomputable def c2249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2249t⟩
theorem c2249t_closed : every (GhostNGram.checkLocal c2249M c2249S 1) c2249t.values = true := by
  decide +kernel
noncomputable def c2249 : VerifiedNonhalting4 := ⟨c2249M,
  GhostNGram.check_neverHalts c2249M c2249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2249t_closed)⟩
noncomputable def c2250M : Machine 4 := unpackMachine4 17666247227
noncomputable def c2250t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3cb0f233cbc33f0c8031c0c4ccc000300cf3300f2
noncomputable def c2250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2250t⟩
theorem c2250t_closed : every (GhostNGram.checkLocal c2250M c2250S 1) c2250t.values = true := by
  decide +kernel
noncomputable def c2250 : VerifiedNonhalting4 := ⟨c2250M,
  GhostNGram.check_neverHalts c2250M c2250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2250t_closed)⟩
noncomputable def c2251M : Machine 4 := unpackMachine4 17666255247
noncomputable def c2251t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3cb0f233cbc33f0cb031c037ccc0000ccc00c40f2
noncomputable def c2251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2251t⟩
theorem c2251t_closed : every (GhostNGram.checkLocal c2251M c2251S 1) c2251t.values = true := by
  decide +kernel
noncomputable def c2251 : VerifiedNonhalting4 := ⟨c2251M,
  GhostNGram.check_neverHalts c2251M c2251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2251t_closed)⟩
noncomputable def c2252M : Machine 4 := unpackMachine4 17666295247
noncomputable def c2252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0c4cccf3300310030c0c0000c00f003c0c
noncomputable def c2252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffcf2f0ccc3ff0c80f2c034c0df034cf2
noncomputable def c2252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13) c2252tl c2252tr
noncomputable def c2252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2252t⟩
theorem c2252tl_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tl.values = true := by
  decide +kernel
theorem c2252tr_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252tr.values = true := by
  decide +kernel
theorem c2252t_closed : every (GhostNGram.checkLocal c2252M c2252S 1) c2252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13) c2252tl c2252tr (by decide +kernel) c2252tl_closed c2252tr_closed
noncomputable def c2252 : VerifiedNonhalting4 := ⟨c2252M,
  GhostNGram.check_neverHalts c2252M c2252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2252t_closed)⟩
noncomputable def c2253M : Machine 4 := unpackMachine4 17666319247
noncomputable def c2253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcc370cdc034331003430dff33ccc3f300cc00000c03330031
noncomputable def c2253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ffccfcf3f0fcc33f0cfcf2fcc80f200ccf33
noncomputable def c2253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2253tl c2253tr
noncomputable def c2253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2253t⟩
theorem c2253tl_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tl.values = true := by
  decide +kernel
theorem c2253tr_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253tr.values = true := by
  decide +kernel
theorem c2253t_closed : every (GhostNGram.checkLocal c2253M c2253S 1) c2253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2253tl c2253tr (by decide +kernel) c2253tl_closed c2253tr_closed
noncomputable def c2253 : VerifiedNonhalting4 := ⟨c2253M,
  GhostNGram.check_neverHalts c2253M c2253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2253t_closed)⟩
noncomputable def c2254M : Machine 4 := unpackMachine4 17666375247
noncomputable def c2254tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c330fcc0ff3000cc000000f0c0fc3003cc0
noncomputable def c2254tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xcf40331f00f7fccc033303ccc3f3300031
noncomputable def c2254tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258252) c2254tll c2254tlr
noncomputable def c2254trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c3cbf032003cbf33df0cf4333d3ccf4f032
noncomputable def c2254trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfccfff03f0ccfff033033c8fcf2ff3c8303f
noncomputable def c2254tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258290) c2254trl c2254trr
noncomputable def c2254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49981) c2254tl c2254tr
noncomputable def c2254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2254t⟩
theorem c2254tll_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tll.values = true := by
  decide +kernel
theorem c2254tlr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tlr.values = true := by
  decide +kernel
theorem c2254tl_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258252) c2254tll c2254tlr (by decide +kernel) c2254tll_closed c2254tlr_closed
theorem c2254trl_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254trl.values = true := by
  decide +kernel
theorem c2254trr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254trr.values = true := by
  decide +kernel
theorem c2254tr_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258290) c2254trl c2254trr (by decide +kernel) c2254trl_closed c2254trr_closed
theorem c2254t_closed : every (GhostNGram.checkLocal c2254M c2254S 2) c2254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49981) c2254tl c2254tr (by decide +kernel) c2254tl_closed c2254tr_closed
noncomputable def c2254 : VerifiedNonhalting4 := ⟨c2254M,
  GhostNGram.check_neverHalts c2254M c2254S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2254t_closed)⟩
noncomputable def c2255M : Machine 4 := unpackMachine4 17679047267
noncomputable def c2255tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33331000c700310ccc4f0cc00000c0c0f0303f0cc
noncomputable def c2255tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc3c8c0f2f03c800f2fccc4f032fc0cb00f2
noncomputable def c2255tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62257) c2255tll c2255tlr
noncomputable def c2255trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fcce0f33b3cce3f338cccef00380ccec333bccce
noncomputable def c2255trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0cff033f30cfcf03ffc0cc303fcc0fc033f
noncomputable def c2255tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196659) c2255trl c2255trr
noncomputable def c2255t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209138) c2255tl c2255tr
noncomputable def c2255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c2255t⟩
theorem c2255tll_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tll.values = true := by
  decide +kernel
theorem c2255tlr_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tlr.values = true := by
  decide +kernel
theorem c2255tl_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62257) c2255tll c2255tlr (by decide +kernel) c2255tll_closed c2255tlr_closed
theorem c2255trl_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255trl.values = true := by
  decide +kernel
theorem c2255trr_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255trr.values = true := by
  decide +kernel
theorem c2255tr_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196659) c2255trl c2255trr (by decide +kernel) c2255trl_closed c2255trr_closed
theorem c2255t_closed : every (GhostNGram.checkLocal c2255M c2255S 2) c2255t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209138) c2255tl c2255tr (by decide +kernel) c2255tl_closed c2255tr_closed
noncomputable def c2255 : VerifiedNonhalting4 := ⟨c2255M,
  GhostNGram.check_neverHalts c2255M c2255S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2255t_closed)⟩
noncomputable def c2256M : Machine 4 := unpackMachine4 17695047267
noncomputable def c2256tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3c800efcc8331f0c80f2ff33ccc3f300cc00000c03330031
noncomputable def c2256tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfcc3ffccfcf3f0fcc33f0cf0ce0c3b30e00ccf33
noncomputable def c2256t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c2256tl c2256tr
noncomputable def c2256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c2256t⟩
theorem c2256tl_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tl.values = true := by
  decide +kernel
theorem c2256tr_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256tr.values = true := by
  decide +kernel
theorem c2256t_closed : every (GhostNGram.checkLocal c2256M c2256S 1) c2256t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c2256tl c2256tr (by decide +kernel) c2256tl_closed c2256tr_closed
noncomputable def c2256 : VerifiedNonhalting4 := ⟨c2256M,
  GhostNGram.check_neverHalts c2256M c2256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2256t_closed)⟩
noncomputable def c2257M : Machine 4 := unpackMachine4 17727047267
noncomputable def c2257tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3313f33fcc00c7ccc00003c033303cc
noncomputable def c2257tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfef0fb33efcfbff2fcc80f2f3cb03e
noncomputable def c2257tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2257tll c2257tlr
noncomputable def c2257trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3fccccf3f3cfffef3f83fecffbc33
noncomputable def c2257trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33ffcff3ffcf3fffccc3ff0fff3f
noncomputable def c2257tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4083) c2257trl c2257trr
noncomputable def c2257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12542) c2257tl c2257tr
noncomputable def c2257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2257t⟩
theorem c2257tll_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tll.values = true := by
  decide +kernel
theorem c2257tlr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tlr.values = true := by
  decide +kernel
theorem c2257tl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2257tll c2257tlr (by decide +kernel) c2257tll_closed c2257tlr_closed
theorem c2257trl_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trl.values = true := by
  decide +kernel
theorem c2257trr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257trr.values = true := by
  decide +kernel
theorem c2257tr_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4083) c2257trl c2257trr (by decide +kernel) c2257trl_closed c2257trr_closed
theorem c2257t_closed : every (GhostNGram.checkLocal c2257M c2257S 1) c2257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12542) c2257tl c2257tr (by decide +kernel) c2257tl_closed c2257tr_closed
noncomputable def c2257 : VerifiedNonhalting4 := ⟨c2257M,
  GhostNGram.check_neverHalts c2257M c2257S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2257t_closed)⟩
noncomputable def c2258M : Machine 4 := unpackMachine4 17666247327
noncomputable def c2258tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c8f3323ff3000313c0c8f0cc3f330330c000000c0c0fc30f3cc
noncomputable def c2258tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0f0fffcf3fcfcffff3fcccfff33003cbf033ff0cff0f3
noncomputable def c2258t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c2258tl c2258tr
noncomputable def c2258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2258t⟩
theorem c2258tl_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258tl.values = true := by
  decide +kernel
theorem c2258tr_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258tr.values = true := by
  decide +kernel
theorem c2258t_closed : every (GhostNGram.checkLocal c2258M c2258S 2) c2258t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c2258tl c2258tr (by decide +kernel) c2258tl_closed c2258tr_closed
noncomputable def c2258 : VerifiedNonhalting4 := ⟨c2258M,
  GhostNGram.check_neverHalts c2258M c2258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2258t_closed)⟩
noncomputable def c2259M : Machine 4 := unpackMachine4 17666271347
noncomputable def c2259tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c3430dcc340310000cccf333031
noncomputable def c2259tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fccf2f0c80f2c3cbcf2
noncomputable def c2259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c2259tl c2259tr
noncomputable def c2259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2259t⟩
theorem c2259tl_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tl.values = true := by
  decide +kernel
theorem c2259tr_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259tr.values = true := by
  decide +kernel
theorem c2259t_closed : every (GhostNGram.checkLocal c2259M c2259S 1) c2259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c2259tl c2259tr (by decide +kernel) c2259tl_closed c2259tr_closed
noncomputable def c2259 : VerifiedNonhalting4 := ⟨c2259M,
  GhostNGram.check_neverHalts c2259M c2259S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2259t_closed)⟩
noncomputable def c2260M : Machine 4 := unpackMachine4 17666295347
noncomputable def c2260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c8f3320cc343f0d3c0c8f3cc3ff30f0cc000000c0c3f3300031
noncomputable def c2260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0f0fffcf3fcfcffff3fcccfff33003cbf033ff0cff0f3
noncomputable def c2260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c2260tl c2260tr
noncomputable def c2260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2260t⟩
theorem c2260tl_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260tl.values = true := by
  decide +kernel
theorem c2260tr_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260tr.values = true := by
  decide +kernel
theorem c2260t_closed : every (GhostNGram.checkLocal c2260M c2260S 2) c2260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c2260tl c2260tr (by decide +kernel) c2260tl_closed c2260tr_closed
noncomputable def c2260 : VerifiedNonhalting4 := ⟨c2260M,
  GhostNGram.check_neverHalts c2260M c2260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2260t_closed)⟩
noncomputable def c2261M : Machine 4 := unpackMachine4 17666303347
noncomputable def c2261tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3f0c8f3320cc343f0d3c0c8ffcc000c4fccc00000f0cc3cf300c0d
noncomputable def c2261tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x303f0f0fffcf3fcfcffff3fcccfff33003cbf033ff0cff0f3
noncomputable def c2261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65330) c2261tl c2261tr
noncomputable def c2261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0xf0c0), c2261t⟩
theorem c2261tl_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tl.values = true := by
  decide +kernel
theorem c2261tr_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261tr.values = true := by
  decide +kernel
theorem c2261t_closed : every (GhostNGram.checkLocal c2261M c2261S 2) c2261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65330) c2261tl c2261tr (by decide +kernel) c2261tl_closed c2261tr_closed
noncomputable def c2261 : VerifiedNonhalting4 := ⟨c2261M,
  GhostNGram.check_neverHalts c2261M c2261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2261t_closed)⟩
noncomputable def c2262M : Machine 4 := unpackMachine4 17666319347
noncomputable def c2262tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x7db5ad94400000008a04efab5ad94401f696b651000ab5ad9447aeed6b651000aa5ad9443bea96b6510077800992c000000004000004b09100002a04b6511ebba5ad944
noncomputable def c2262tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xaa5b28e23bea96ca388077cb0958a00009114e08077800058a002a04ca388ef5b5b2c5d000ed6cb1b400035b2c55000e04cb0f400025b2c5501ded6cb1540000045382
noncomputable def c2262tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 101851777) c2262tll c2262tlr
noncomputable def c2262trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xef5b658ba701ded962abc0002658a9f000e0009e5c003e1227970000d962a7c07db5b28e23bd6000120cefab5b28e201f696ca38800ab5b28e27aeed6ca3880003658483
noncomputable def c2262trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x1778b5ad6cb3ee2d6b5b2c158b5ad6cb5de296b5b2cfb8a5ad6cb7d62d6b5b2cfb8812d6cb056296b5b2df58812d6cb05620025b2c158812d6cb5de204b5b2df58a5ad6cb
noncomputable def c2262tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 996511167) c2262trl c2262trr
noncomputable def c2262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2111955478754) c2262tl c2262tr
noncomputable def c2262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x6cb0d6c92d901326b5a96b4096cb09001384880010000), (unpackWindows 8 3 5 0x1f6f5dcefa801501de77ac0038000), c2262t⟩
theorem c2262tll_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tll.values = true := by
  decide +kernel
theorem c2262tlr_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tlr.values = true := by
  decide +kernel
theorem c2262tl_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 101851777) c2262tll c2262tlr (by decide +kernel) c2262tll_closed c2262tlr_closed
theorem c2262trl_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262trl.values = true := by
  decide +kernel
theorem c2262trr_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262trr.values = true := by
  decide +kernel
theorem c2262tr_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 996511167) c2262trl c2262trr (by decide +kernel) c2262trl_closed c2262trr_closed
theorem c2262t_closed : every (GhostNGram.checkLocal c2262M c2262S 2) c2262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2111955478754) c2262tl c2262tr (by decide +kernel) c2262tl_closed c2262tr_closed
noncomputable def c2262 : VerifiedNonhalting4 := ⟨c2262M,
  GhostNGram.check_neverHalts c2262M c2262S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2262t_closed)⟩
noncomputable def c2263M : Machine 4 := unpackMachine4 17666335347
noncomputable def c2263t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330ffc323cf7f3d03cbccc00c7cc00000cc0333033d
noncomputable def c2263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2263t⟩
theorem c2263t_closed : every (GhostNGram.checkLocal c2263M c2263S 1) c2263t.values = true := by
  decide +kernel
noncomputable def c2263 : VerifiedNonhalting4 := ⟨c2263M,
  GhostNGram.check_neverHalts c2263M c2263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2263t_closed)⟩
noncomputable def c2264M : Machine 4 := unpackMachine4 17666351347
noncomputable def c2264t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3c80f233cbc33fcf433d3cf7ccc0000ccc00c7c32
noncomputable def c2264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2264t⟩
theorem c2264t_closed : every (GhostNGram.checkLocal c2264M c2264S 1) c2264t.values = true := by
  decide +kernel
noncomputable def c2264 : VerifiedNonhalting4 := ⟨c2264M,
  GhostNGram.check_neverHalts c2264M c2264S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2264t_closed)⟩
noncomputable def c2265M : Machine 4 := unpackMachine4 17666375347
noncomputable def c2265tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333d3ccf40331ff330003100cf40ccc0f330f0cc000000cc0fc330fccc
noncomputable def c2265tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x333ffccfc303fff3cbf033fc0fff0f2033c800f23c0cbf0323c3c8fcf2
noncomputable def c2265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258877) c2265tl c2265tr
noncomputable def c2265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xfcf0c0), c2265t⟩
theorem c2265tl_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tl.values = true := by
  decide +kernel
theorem c2265tr_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265tr.values = true := by
  decide +kernel
theorem c2265t_closed : every (GhostNGram.checkLocal c2265M c2265S 2) c2265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258877) c2265tl c2265tr (by decide +kernel) c2265tl_closed c2265tr_closed
noncomputable def c2265 : VerifiedNonhalting4 := ⟨c2265M,
  GhostNGram.check_neverHalts c2265M c2265S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2265t_closed)⟩
noncomputable def c2266M : Machine 4 := unpackMachine4 17672647367
noncomputable def c2266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf2f3cb0f1f0c80f200c70310000cccf3300f1
noncomputable def c2266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfff3ffc3330ffc3f0c38f0e3fcbff2f03bf0e
noncomputable def c2266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1010) c2266tl c2266tr
noncomputable def c2266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2266t⟩
theorem c2266tl_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tl.values = true := by
  decide +kernel
theorem c2266tr_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266tr.values = true := by
  decide +kernel
theorem c2266t_closed : every (GhostNGram.checkLocal c2266M c2266S 1) c2266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1010) c2266tl c2266tr (by decide +kernel) c2266tl_closed c2266tr_closed
noncomputable def c2266 : VerifiedNonhalting4 := ⟨c2266M,
  GhostNGram.check_neverHalts c2266M c2266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2266t_closed)⟩
noncomputable def c2267M : Machine 4 := unpackMachine4 17685447367
noncomputable def c2267tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf300cc3333cccf030f0c000000c3033f0c
noncomputable def c2267tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x380f2f3cbff2f0c8332ff3003100cbf32
noncomputable def c2267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c2267tll c2267tlr
noncomputable def c2267trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcccc33f0ccf33fc3bccef03830e3c3bfce
noncomputable def c2267trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff3cfff3ff3fcc3ff3ccff3ffcfc3f
noncomputable def c2267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2267trl c2267trr
noncomputable def c2267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2267tl c2267tr
noncomputable def c2267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2267t⟩
theorem c2267tll_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tll.values = true := by
  decide +kernel
theorem c2267tlr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tlr.values = true := by
  decide +kernel
theorem c2267tl_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c2267tll c2267tlr (by decide +kernel) c2267tll_closed c2267tlr_closed
theorem c2267trl_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267trl.values = true := by
  decide +kernel
theorem c2267trr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267trr.values = true := by
  decide +kernel
theorem c2267tr_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2267trl c2267trr (by decide +kernel) c2267trl_closed c2267trr_closed
theorem c2267t_closed : every (GhostNGram.checkLocal c2267M c2267S 1) c2267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2267tl c2267tr (by decide +kernel) c2267tl_closed c2267tr_closed
noncomputable def c2267 : VerifiedNonhalting4 := ⟨c2267M,
  GhostNGram.check_neverHalts c2267M c2267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2267t_closed)⟩
noncomputable def c2268M : Machine 4 := unpackMachine4 17695047367
noncomputable def c2268tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03bcf2ffcbf32f0c8f3203c8331ff30031f3300000300ccc3f30c32
noncomputable def c2268tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3f00fcc3f3cffcf3f0cff33ff38f0efc3bcce00cfff3
noncomputable def c2268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c2268tl c2268tr
noncomputable def c2268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2268t⟩
theorem c2268tl_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tl.values = true := by
  decide +kernel
theorem c2268tr_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268tr.values = true := by
  decide +kernel
theorem c2268t_closed : every (GhostNGram.checkLocal c2268M c2268S 1) c2268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c2268tl c2268tr (by decide +kernel) c2268tl_closed c2268tr_closed
noncomputable def c2268 : VerifiedNonhalting4 := ⟨c2268M,
  GhostNGram.check_neverHalts c2268M c2268S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2268t_closed)⟩
noncomputable def c2269M : Machine 4 := unpackMachine4 17717447367
noncomputable def c2269tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff303cc3f30ccc00000c00333ccc
noncomputable def c2269tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fbcf2ffcbf320cc7c320cc80f2
noncomputable def c2269tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2269tll c2269tlr
noncomputable def c2269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3fffccc3f3cffcf3fccccf3fff8f3efcfbcfef0ccff3
noncomputable def c2269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c2269tl c2269tr
noncomputable def c2269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2269t⟩
theorem c2269tll_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tll.values = true := by
  decide +kernel
theorem c2269tlr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tlr.values = true := by
  decide +kernel
theorem c2269tl_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2269tll c2269tlr (by decide +kernel) c2269tll_closed c2269tlr_closed
theorem c2269tr_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269tr.values = true := by
  decide +kernel
theorem c2269t_closed : every (GhostNGram.checkLocal c2269M c2269S 1) c2269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c2269tl c2269tr (by decide +kernel) c2269tl_closed c2269tr_closed
noncomputable def c2269 : VerifiedNonhalting4 := ⟨c2269M,
  GhostNGram.check_neverHalts c2269M c2269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2269t_closed)⟩
noncomputable def c2270M : Machine 4 := unpackMachine4 17727047367
noncomputable def c2270tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7fcc00c7ccc00003c03330fcc
noncomputable def c2270tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cfbc3e0cfbff2fcc80f2f3c8c3e
noncomputable def c2270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2270tll c2270tlr
noncomputable def c2270tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffc0ff3cfff3f33fcc3ff3cfff3fccfcfefffbc3303cfc3f
noncomputable def c2270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2270tl c2270tr
noncomputable def c2270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2270t⟩
theorem c2270tll_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tll.values = true := by
  decide +kernel
theorem c2270tlr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tlr.values = true := by
  decide +kernel
theorem c2270tl_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2270tll c2270tlr (by decide +kernel) c2270tll_closed c2270tlr_closed
theorem c2270tr_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270tr.values = true := by
  decide +kernel
theorem c2270t_closed : every (GhostNGram.checkLocal c2270M c2270S 1) c2270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2270tl c2270tr (by decide +kernel) c2270tl_closed c2270tr_closed
noncomputable def c2270 : VerifiedNonhalting4 := ⟨c2270M,
  GhostNGram.check_neverHalts c2270M c2270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2270t_closed)⟩
noncomputable def c2271M : Machine 4 := unpackMachine4 17666247387
noncomputable def c2271t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfff3ff0ffc3330fc33f33cbc3203cbccc0000ccc00c7cf2
noncomputable def c2271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2271t⟩
theorem c2271t_closed : every (GhostNGram.checkLocal c2271M c2271S 1) c2271t.values = true := by
  decide +kernel
noncomputable def c2271 : VerifiedNonhalting4 := ⟨c2271M,
  GhostNGram.check_neverHalts c2271M c2271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2271t_closed)⟩
noncomputable def c2272M : Machine 4 := unpackMachine4 17666295427
noncomputable def c2272t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x30fc0f2f0cfc0d0034c0df0cbcfcf0f0cfc00f00003003c0030f0031
noncomputable def c2272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2272t⟩
theorem c2272t_closed : every (GhostNGram.checkLocal c2272M c2272S 1) c2272t.values = true := by
  decide +kernel
noncomputable def c2272 : VerifiedNonhalting4 := ⟨c2272M,
  GhostNGram.check_neverHalts c2272M c2272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2272t_closed)⟩
noncomputable def c2273M : Machine 4 := unpackMachine4 17666303427
noncomputable def c2273t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3330ffc323037c0d03cbcfc00c7c3c0003c0033f000d
noncomputable def c2273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2273t⟩
theorem c2273t_closed : every (GhostNGram.checkLocal c2273M c2273S 1) c2273t.values = true := by
  decide +kernel
noncomputable def c2273 : VerifiedNonhalting4 := ⟨c2273M,
  GhostNGram.check_neverHalts c2273M c2273S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2273t_closed)⟩
noncomputable def c2274M : Machine 4 := unpackMachine4 17666319427
noncomputable def c2274t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3f00fcc3f03c8c32f0cbc333037cfc00c7c3c0003c0033f3c0d
noncomputable def c2274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2274t⟩
theorem c2274t_closed : every (GhostNGram.checkLocal c2274M c2274S 1) c2274t.values = true := by
  decide +kernel
noncomputable def c2274 : VerifiedNonhalting4 := ⟨c2274M,
  GhostNGram.check_neverHalts c2274M c2274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2274t_closed)⟩
noncomputable def c2275M : Machine 4 := unpackMachine4 17666375427
noncomputable def c2275t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0ccc3ff0c8c3df0f40f2f3f00fc33f0c3c0003c00f0f0031
noncomputable def c2275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2275t⟩
theorem c2275t_closed : every (GhostNGram.checkLocal c2275M c2275S 1) c2275t.values = true := by
  decide +kernel
noncomputable def c2275 : VerifiedNonhalting4 := ⟨c2275M,
  GhostNGram.check_neverHalts c2275M c2275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2275t_closed)⟩
noncomputable def c2276M : Machine 4 := unpackMachine4 17666303447
noncomputable def c2276t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330ffc0df0c80f200c400d0000cfcf3f0c0d
noncomputable def c2276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 3 2 2 0xf30), c2276t⟩
theorem c2276t_closed : every (GhostNGram.checkLocal c2276M c2276S 1) c2276t.values = true := by
  decide +kernel
noncomputable def c2276 : VerifiedNonhalting4 := ⟨c2276M,
  GhostNGram.check_neverHalts c2276M c2276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2276t_closed)⟩
noncomputable def c2277M : Machine 4 := unpackMachine4 17685447527
noncomputable def c2277tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc8331f0cbffc0ff0ffc00c4cfcfcf00fcf0f00000f00c3c3cf3cfc
noncomputable def c2277tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3ffc3fffccc3f3cfff33ff3bc33fc3bcf2ffcbc0ef33bcf3
noncomputable def c2277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2277tl c2277tr
noncomputable def c2277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2277t⟩
theorem c2277tl_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tl.values = true := by
  decide +kernel
theorem c2277tr_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277tr.values = true := by
  decide +kernel
theorem c2277t_closed : every (GhostNGram.checkLocal c2277M c2277S 1) c2277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2277tl c2277tr (by decide +kernel) c2277tl_closed c2277tr_closed
noncomputable def c2277 : VerifiedNonhalting4 := ⟨c2277M,
  GhostNGram.check_neverHalts c2277M c2277S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2277t_closed)⟩
noncomputable def c2278M : Machine 4 := unpackMachine4 17691847527
noncomputable def c2278tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfff03fc3ff0cfc00003c003f3cfc
noncomputable def c2278tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3bcf2ffcbf320cc4032f0c80f2
noncomputable def c2278tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 49) c2278tll c2278tlr
noncomputable def c2278trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3cccc33f0cfccef038f0efc3bfce
noncomputable def c2278trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff3cfff330fcf3f
noncomputable def c2278tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2278trl c2278trr
noncomputable def c2278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c2278tl c2278tr
noncomputable def c2278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2278t⟩
theorem c2278tll_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tll.values = true := by
  decide +kernel
theorem c2278tlr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tlr.values = true := by
  decide +kernel
theorem c2278tl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 49) c2278tll c2278tlr (by decide +kernel) c2278tll_closed c2278tlr_closed
theorem c2278trl_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278trl.values = true := by
  decide +kernel
theorem c2278trr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278trr.values = true := by
  decide +kernel
theorem c2278tr_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2278trl c2278trr (by decide +kernel) c2278trl_closed c2278trr_closed
theorem c2278t_closed : every (GhostNGram.checkLocal c2278M c2278S 1) c2278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c2278tl c2278tr (by decide +kernel) c2278tl_closed c2278tr_closed
noncomputable def c2278 : VerifiedNonhalting4 := ⟨c2278M,
  GhostNGram.check_neverHalts c2278M c2278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2278t_closed)⟩
noncomputable def c2279M : Machine 4 := unpackMachine4 17695047527
noncomputable def c2279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff2fcc8331f0c80f2fff03fc3ff0cfc00003c0f3f0031
noncomputable def c2279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3f30ffc3ffcfff33f3cffcefc3bccef0cfff3
noncomputable def c2279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2279tl c2279tr
noncomputable def c2279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2279t⟩
theorem c2279tl_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tl.values = true := by
  decide +kernel
theorem c2279tr_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279tr.values = true := by
  decide +kernel
theorem c2279t_closed : every (GhostNGram.checkLocal c2279M c2279S 1) c2279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2279tl c2279tr (by decide +kernel) c2279tl_closed c2279tr_closed
noncomputable def c2279 : VerifiedNonhalting4 := ⟨c2279M,
  GhostNGram.check_neverHalts c2279M c2279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2279t_closed)⟩
noncomputable def c2280M : Machine 4 := unpackMachine4 17701447527
noncomputable def c2280tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26b8e5adbbc9ae35cb6ef26b8812dbbc9ae296b6ef26b8b5adbbc00019ae6a700798009aac00000000400000573510000009ae6a70079b6f9aac
noncomputable def c2280tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1717812d6dc5c5e96b5b71717a6b96d45c5f9ae5b51717b6f96d4000e04d7330003df35ccc3cd696df310f35b5b7cc43cd796df31171780096d4
noncomputable def c2280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660966259644) c2280tll c2280tlr
noncomputable def c2280trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x79df3558a9ae204d5f98000544538201e60001628079d73558a00000008a0400066a22815c5f96b5b71717d72d6dc5c5f7cb5b700000045382
noncomputable def c2280trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x3cd6dbe635c003e6a29973cd69ae635cf35e6b98d79ae396ddf98f3580004839ae37cd5f9a6b8a5b77e69ae2d6ddf980038002997
noncomputable def c2280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2660957902822) c2280trl c2280trr
noncomputable def c2280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1586912483036) c2280tl c2280tr
noncomputable def c2280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 5 0xdbe735ca6b9cb6ed6dd2dbdf35ae6a04d6f96d72dcb5ad6b52d6812d00139a880010000), (unpackWindows 5 3 5 0xf39ae279ac0038000), c2280t⟩
theorem c2280tll_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tll.values = true := by
  decide +kernel
theorem c2280tlr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tlr.values = true := by
  decide +kernel
theorem c2280tl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660966259644) c2280tll c2280tlr (by decide +kernel) c2280tll_closed c2280tlr_closed
theorem c2280trl_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trl.values = true := by
  decide +kernel
theorem c2280trr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280trr.values = true := by
  decide +kernel
theorem c2280tr_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2660957902822) c2280trl c2280trr (by decide +kernel) c2280trl_closed c2280trr_closed
theorem c2280t_closed : every (GhostNGram.checkLocal c2280M c2280S 2) c2280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1586912483036) c2280tl c2280tr (by decide +kernel) c2280tl_closed c2280tr_closed
noncomputable def c2280 : VerifiedNonhalting4 := ⟨c2280M,
  GhostNGram.check_neverHalts c2280M c2280S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2280t_closed)⟩
noncomputable def c2281M : Machine 4 := unpackMachine4 17707847527
noncomputable def c2281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff2fcc8331f0c80f2fff03fc3ff0cfc00003c0f3f0031
noncomputable def c2281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3f30ffc3ffcfff33f3cfffefcfbcfef0cfff3
noncomputable def c2281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2281tl c2281tr
noncomputable def c2281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2281t⟩
theorem c2281tl_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tl.values = true := by
  decide +kernel
theorem c2281tr_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281tr.values = true := by
  decide +kernel
theorem c2281t_closed : every (GhostNGram.checkLocal c2281M c2281S 1) c2281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2281tl c2281tr (by decide +kernel) c2281tl_closed c2281tr_closed
noncomputable def c2281 : VerifiedNonhalting4 := ⟨c2281M,
  GhostNGram.check_neverHalts c2281M c2281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2281t_closed)⟩
noncomputable def c2282M : Machine 4 := unpackMachine4 17711047527
noncomputable def c2282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff2fcc8331f0c80f2fff03fc3ff0cfc00003c0f3f0031
noncomputable def c2282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3f30ffc3ffcfff33f3cfffefcfbcfef0cfff3
noncomputable def c2282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2282tl c2282tr
noncomputable def c2282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2282t⟩
theorem c2282tl_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tl.values = true := by
  decide +kernel
theorem c2282tr_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282tr.values = true := by
  decide +kernel
theorem c2282t_closed : every (GhostNGram.checkLocal c2282M c2282S 1) c2282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2282tl c2282tr (by decide +kernel) c2282tl_closed c2282tr_closed
noncomputable def c2282 : VerifiedNonhalting4 := ⟨c2282M,
  GhostNGram.check_neverHalts c2282M c2282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2282t_closed)⟩
noncomputable def c2283M : Machine 4 := unpackMachine4 17717447527
noncomputable def c2283tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3cbff2fcc8331f0c80f2fff03fc3ff0cfc00003c0f3f0031
noncomputable def c2283tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cfffffcf3f30ffc3ffcfff33f3cfffefcfbcfef0cfff3
noncomputable def c2283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c2283tl c2283tr
noncomputable def c2283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2283t⟩
theorem c2283tl_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tl.values = true := by
  decide +kernel
theorem c2283tr_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283tr.values = true := by
  decide +kernel
theorem c2283t_closed : every (GhostNGram.checkLocal c2283M c2283S 1) c2283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c2283tl c2283tr (by decide +kernel) c2283tl_closed c2283tr_closed
noncomputable def c2283 : VerifiedNonhalting4 := ⟨c2283M,
  GhostNGram.check_neverHalts c2283M c2283S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2283t_closed)⟩
noncomputable def c2284M : Machine 4 := unpackMachine4 17723847527
noncomputable def c2284tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc4ffcfff3cfc00003c033f03fc
noncomputable def c2284tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcfbff2f0fbcf2f0cbf3203c83f2
noncomputable def c2284tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 817) c2284tll c2284tlr
noncomputable def c2284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3fccfcf3fffbcfe0ff8ffef0ccc3f
noncomputable def c2284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2284tl c2284tr
noncomputable def c2284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2284t⟩
theorem c2284tll_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tll.values = true := by
  decide +kernel
theorem c2284tlr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tlr.values = true := by
  decide +kernel
theorem c2284tl_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 817) c2284tll c2284tlr (by decide +kernel) c2284tll_closed c2284tlr_closed
theorem c2284tr_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284tr.values = true := by
  decide +kernel
theorem c2284t_closed : every (GhostNGram.checkLocal c2284M c2284S 1) c2284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2284tl c2284tr (by decide +kernel) c2284tl_closed c2284tr_closed
noncomputable def c2284 : VerifiedNonhalting4 := ⟨c2284M,
  GhostNGram.check_neverHalts c2284M c2284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2284t_closed)⟩
noncomputable def c2285M : Machine 4 := unpackMachine4 17727047527
noncomputable def c2285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3ef3cbff2fcc8331f0c80f2fff03fc3ff0cfc00003c0f3f0031
noncomputable def c2285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff33fcf3ffcffcff30ffcf3ffcfc33f3fbffefccfc3f
noncomputable def c2285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2285tl c2285tr
noncomputable def c2285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2285t⟩
theorem c2285tl_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tl.values = true := by
  decide +kernel
theorem c2285tr_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285tr.values = true := by
  decide +kernel
theorem c2285t_closed : every (GhostNGram.checkLocal c2285M c2285S 1) c2285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2285tl c2285tr (by decide +kernel) c2285tl_closed c2285tr_closed
noncomputable def c2285 : VerifiedNonhalting4 := ⟨c2285M,
  GhostNGram.check_neverHalts c2285M c2285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2285t_closed)⟩
noncomputable def c2286M : Machine 4 := unpackMachine4 17666263547
noncomputable def c2286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf340cdc3343cd00c70310000cfcf3f000d
noncomputable def c2286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ff3cbc3330ff0f2ff37c3203c8cf2
noncomputable def c2286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c2286tl c2286tr
noncomputable def c2286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2286t⟩
theorem c2286tl_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tl.values = true := by
  decide +kernel
theorem c2286tr_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286tr.values = true := by
  decide +kernel
theorem c2286t_closed : every (GhostNGram.checkLocal c2286M c2286S 1) c2286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c2286tl c2286tr (by decide +kernel) c2286tl_closed c2286tr_closed
noncomputable def c2286 : VerifiedNonhalting4 := ⟨c2286M,
  GhostNGram.check_neverHalts c2286M c2286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2286t_closed)⟩
noncomputable def c2287M : Machine 4 := unpackMachine4 17666303547
noncomputable def c2287tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c0c80f0d0cf343fcd3fff0003100000f0fc3f3f00c31
noncomputable def c2287tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3c3ffcfcffff30c0fffc333fcc800f2fc0cfff33
noncomputable def c2287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c2287tl c2287tr
noncomputable def c2287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0xf0c0), c2287t⟩
theorem c2287tl_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tl.values = true := by
  decide +kernel
theorem c2287tr_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287tr.values = true := by
  decide +kernel
theorem c2287t_closed : every (GhostNGram.checkLocal c2287M c2287S 2) c2287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c2287tl c2287tr (by decide +kernel) c2287tl_closed c2287tr_closed
noncomputable def c2287 : VerifiedNonhalting4 := ⟨c2287M,
  GhostNGram.check_neverHalts c2287M c2287S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2287t_closed)⟩
noncomputable def c2288M : Machine 4 := unpackMachine4 17666335547
noncomputable def c2288t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330ffffdf0c80f200c43fd0000cfcf3f0ffd
noncomputable def c2288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2288t⟩
theorem c2288t_closed : every (GhostNGram.checkLocal c2288M c2288S 1) c2288t.values = true := by
  decide +kernel
noncomputable def c2288 : VerifiedNonhalting4 := ⟨c2288M,
  GhostNGram.check_neverHalts c2288M c2288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2288t_closed)⟩
noncomputable def c2289M : Machine 4 := unpackMachine4 17685447567
noncomputable def c2289tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f0f3cfcf3c3c000030030f033c
noncomputable def c2289tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc80f2f3cbc323ff3ffc00c7f32
noncomputable def c2289tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2289tll c2289tlr
noncomputable def c2289trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ccfceff3bccefc380ce33383ce
noncomputable def c2289trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfffff3ff3ffc3ff3cfff330fcf3f
noncomputable def c2289tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c2289trl c2289trr
noncomputable def c2289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c2289tl c2289tr
noncomputable def c2289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2289t⟩
theorem c2289tll_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tll.values = true := by
  decide +kernel
theorem c2289tlr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tlr.values = true := by
  decide +kernel
theorem c2289tl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2289tll c2289tlr (by decide +kernel) c2289tll_closed c2289tlr_closed
theorem c2289trl_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289trl.values = true := by
  decide +kernel
theorem c2289trr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289trr.values = true := by
  decide +kernel
theorem c2289tr_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c2289trl c2289trr (by decide +kernel) c2289trl_closed c2289trr_closed
theorem c2289t_closed : every (GhostNGram.checkLocal c2289M c2289S 1) c2289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c2289tl c2289tr (by decide +kernel) c2289tl_closed c2289tr_closed
noncomputable def c2289 : VerifiedNonhalting4 := ⟨c2289M,
  GhostNGram.check_neverHalts c2289M c2289S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2289t_closed)⟩
noncomputable def c2290M : Machine 4 := unpackMachine4 17695047567
noncomputable def c2290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf038ff2ffc8cf2fcc80f2f3c8331fff0031f3f00000300cfc3ff3c32
noncomputable def c2290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffff3ff3fc33f30ffc3f3cffcf30ccff33ff3bcce0f38fcef0cfff3
noncomputable def c2290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2290tl c2290tr
noncomputable def c2290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2290t⟩
theorem c2290tl_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tl.values = true := by
  decide +kernel
theorem c2290tr_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290tr.values = true := by
  decide +kernel
theorem c2290t_closed : every (GhostNGram.checkLocal c2290M c2290S 1) c2290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2290tl c2290tr (by decide +kernel) c2290tl_closed c2290tr_closed
noncomputable def c2290 : VerifiedNonhalting4 := ⟨c2290M,
  GhostNGram.check_neverHalts c2290M c2290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2290t_closed)⟩
noncomputable def c2291M : Machine 4 := unpackMachine4 17701447567
noncomputable def c2291t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3330fc3fe3ffbffe00c7c320000cfcf3f00f2
noncomputable def c2291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2291t⟩
theorem c2291t_closed : every (GhostNGram.checkLocal c2291M c2291S 1) c2291t.values = true := by
  decide +kernel
noncomputable def c2291 : VerifiedNonhalting4 := ⟨c2291M,
  GhostNGram.check_neverHalts c2291M c2291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2291t_closed)⟩
noncomputable def c2292M : Machine 4 := unpackMachine4 17717447567
noncomputable def c2292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0f83f2ffc80f2f0cbf32f3c80313ff3ffcf3f00000f00cfc0ff0331
noncomputable def c2292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffffcff3ffff3ff0fcf3f33ffff3fccfcf3fffbcfe0ff8ffef0ccc3f
noncomputable def c2292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16190) c2292tl c2292tr
noncomputable def c2292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2292t⟩
theorem c2292tl_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tl.values = true := by
  decide +kernel
theorem c2292tr_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292tr.values = true := by
  decide +kernel
theorem c2292t_closed : every (GhostNGram.checkLocal c2292M c2292S 1) c2292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16190) c2292tl c2292tr (by decide +kernel) c2292tl_closed c2292tr_closed
noncomputable def c2292 : VerifiedNonhalting4 := ⟨c2292M,
  GhostNGram.check_neverHalts c2292M c2292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2292t_closed)⟩
noncomputable def c2293M : Machine 4 := unpackMachine4 17727047567
noncomputable def c2293tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcc7ffc00c7cfc00003c033f0ffc
noncomputable def c2293tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3fbf3e33fbff2fcc80f2f3cbc3e
noncomputable def c2293tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2293tll c2293tlr
noncomputable def c2293tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff3cfff3ff3fcc3f0fcfff3fcccffefffbc33f3cfc3f
noncomputable def c2293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c2293tl c2293tr
noncomputable def c2293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2293t⟩
theorem c2293tll_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tll.values = true := by
  decide +kernel
theorem c2293tlr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tlr.values = true := by
  decide +kernel
theorem c2293tl_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2293tll c2293tlr (by decide +kernel) c2293tll_closed c2293tlr_closed
theorem c2293tr_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293tr.values = true := by
  decide +kernel
theorem c2293t_closed : every (GhostNGram.checkLocal c2293M c2293S 1) c2293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c2293tl c2293tr (by decide +kernel) c2293tl_closed c2293tr_closed
noncomputable def c2293 : VerifiedNonhalting4 := ⟨c2293M,
  GhostNGram.check_neverHalts c2293M c2293S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2293t_closed)⟩
noncomputable def c2294M : Machine 4 := unpackMachine4 17669447587
noncomputable def c2294tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f0cfcc0f033cccf03c0cf033000003000c30003c
noncomputable def c2294tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0cbf320cc4f31fcc403130c4ffc0ff33fcfff3c31
noncomputable def c2294tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c2294tll c2294tlr
noncomputable def c2294trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfccc0f33f3bfcef0cc0ce333bc0ef3cbff2fc3bcce
noncomputable def c2294trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3fffffffcffcff0ffcc3ff0fcff3f3cc3f3ffccf3f
noncomputable def c2294tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c2294trl c2294trr
noncomputable def c2294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 242) c2294tl c2294tr
noncomputable def c2294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2294t⟩
theorem c2294tll_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tll.values = true := by
  decide +kernel
theorem c2294tlr_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tlr.values = true := by
  decide +kernel
theorem c2294tl_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c2294tll c2294tlr (by decide +kernel) c2294tll_closed c2294tlr_closed
theorem c2294trl_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294trl.values = true := by
  decide +kernel
theorem c2294trr_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294trr.values = true := by
  decide +kernel
theorem c2294tr_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c2294trl c2294trr (by decide +kernel) c2294trl_closed c2294trr_closed
theorem c2294t_closed : every (GhostNGram.checkLocal c2294M c2294S 1) c2294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 242) c2294tl c2294tr (by decide +kernel) c2294tl_closed c2294tr_closed
noncomputable def c2294 : VerifiedNonhalting4 := ⟨c2294M,
  GhostNGram.check_neverHalts c2294M c2294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2294t_closed)⟩
noncomputable def c2295M : Machine 4 := unpackMachine4 17679047587
noncomputable def c2295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x33cbc3203cb0f200c70310000cfcf3f0c32
noncomputable def c2295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfffc3ffcffcfffc0fcc3f333bccef0cfc3f
noncomputable def c2295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15602) c2295tl c2295tr
noncomputable def c2295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2295t⟩
theorem c2295tl_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tl.values = true := by
  decide +kernel
theorem c2295tr_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295tr.values = true := by
  decide +kernel
theorem c2295t_closed : every (GhostNGram.checkLocal c2295M c2295S 1) c2295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15602) c2295tl c2295tr (by decide +kernel) c2295tl_closed c2295tr_closed
noncomputable def c2295 : VerifiedNonhalting4 := ⟨c2295M,
  GhostNGram.check_neverHalts c2295M c2295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2295t_closed)⟩
noncomputable def c2296M : Machine 4 := unpackMachine4 17685447587
noncomputable def c2296tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f0f3cfcf0cfc30f3c3c00003c000f033c
noncomputable def c2296tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf03bcf2ffc8c0ef0cbf32fff00310cc40f2
noncomputable def c2296tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4092) c2296tll c2296tlr
noncomputable def c2296trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcff3303cfcf33f3bfcefc38ccef33bc33
noncomputable def c2296trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffc0fff0fcf3ffcfccff
noncomputable def c2296tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c2296trl c2296trr
noncomputable def c2296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c2296tl c2296tr
noncomputable def c2296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2296t⟩
theorem c2296tll_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tll.values = true := by
  decide +kernel
theorem c2296tlr_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tlr.values = true := by
  decide +kernel
theorem c2296tl_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4092) c2296tll c2296tlr (by decide +kernel) c2296tll_closed c2296tlr_closed
theorem c2296trl_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296trl.values = true := by
  decide +kernel
theorem c2296trr_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296trr.values = true := by
  decide +kernel
theorem c2296tr_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c2296trl c2296trr (by decide +kernel) c2296trl_closed c2296trr_closed
theorem c2296t_closed : every (GhostNGram.checkLocal c2296M c2296S 1) c2296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c2296tl c2296tr (by decide +kernel) c2296tl_closed c2296tr_closed
noncomputable def c2296 : VerifiedNonhalting4 := ⟨c2296M,
  GhostNGram.check_neverHalts c2296M c2296S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2296t_closed)⟩
noncomputable def c2297M : Machine 4 := unpackMachine4 17691847587
noncomputable def c2297tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcbffc00c433133f3cfc00003c003f0ffc
noncomputable def c2297tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf0e303bc0e0c3bff2fcc80f2f3c800e
noncomputable def c2297tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c2297tll c2297tlr
noncomputable def c2297trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cf3f0ccf33fccffce333bcce3f38c33
noncomputable def c2297trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff3fc3ff3ffcf3fffccc3ff0fff3f
noncomputable def c2297tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c2297trl c2297trr
noncomputable def c2297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c2297tl c2297tr
noncomputable def c2297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2297t⟩
theorem c2297tll_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tll.values = true := by
  decide +kernel
theorem c2297tlr_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tlr.values = true := by
  decide +kernel
theorem c2297tl_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c2297tll c2297tlr (by decide +kernel) c2297tll_closed c2297tlr_closed
theorem c2297trl_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297trl.values = true := by
  decide +kernel
theorem c2297trr_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297trr.values = true := by
  decide +kernel
theorem c2297tr_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c2297trl c2297trr (by decide +kernel) c2297trl_closed c2297trr_closed
theorem c2297t_closed : every (GhostNGram.checkLocal c2297M c2297S 1) c2297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c2297tl c2297tr (by decide +kernel) c2297tl_closed c2297tr_closed
noncomputable def c2297 : VerifiedNonhalting4 := ⟨c2297M,
  GhostNGram.check_neverHalts c2297M c2297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2297t_closed)⟩
noncomputable def c2298M : Machine 4 := unpackMachine4 17695047587
noncomputable def c2298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcce03c8cf2f3c80310000cfcf3f3c32
noncomputable def c2298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffffcfc3ff3ffc33ff0ccc3ff0fcf3f
noncomputable def c2298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15566) c2298tl c2298tr
noncomputable def c2298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2298t⟩
theorem c2298tl_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tl.values = true := by
  decide +kernel
theorem c2298tr_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298tr.values = true := by
  decide +kernel
theorem c2298t_closed : every (GhostNGram.checkLocal c2298M c2298S 1) c2298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15566) c2298tl c2298tr (by decide +kernel) c2298tl_closed c2298tr_closed
noncomputable def c2298 : VerifiedNonhalting4 := ⟨c2298M,
  GhostNGram.check_neverHalts c2298M c2298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2298t_closed)⟩
noncomputable def c2299M : Machine 4 := unpackMachine4 17707847587
noncomputable def c2299t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffffff30ffcfef0cc3fff0fbc3203cbcfc0000cfc00c4cfe
noncomputable def c2299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2299t⟩
theorem c2299t_closed : every (GhostNGram.checkLocal c2299M c2299S 1) c2299t.values = true := by
  decide +kernel
noncomputable def c2299 : VerifiedNonhalting4 := ⟨c2299M,
  GhostNGram.check_neverHalts c2299M c2299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2299t_closed)⟩
noncomputable def c2300M : Machine 4 := unpackMachine4 17711047587
noncomputable def c2300t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fffffff0ffc3330fc3ff33fbc3203cbcfc0000cfc00c7cfe
noncomputable def c2300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2300t⟩
theorem c2300t_closed : every (GhostNGram.checkLocal c2300M c2300S 1) c2300t.values = true := by
  decide +kernel
noncomputable def c2300 : VerifiedNonhalting4 := ⟨c2300M,
  GhostNGram.check_neverHalts c2300M c2300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2300t_closed)⟩
noncomputable def c2301M : Machine 4 := unpackMachine4 17717447587
noncomputable def c2301tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcfbff2f0f80f2f0cbf32f3c80313ff3ffcf3f00000f00cfc0ff0331
noncomputable def c2301tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffff3ff0fcf3ff3ffff3f3cc3f3f0cfcfe3ffbffefcccc3f
noncomputable def c2301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3326) c2301tl c2301tr
noncomputable def c2301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c2301t⟩
theorem c2301tl_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tl.values = true := by
  decide +kernel
theorem c2301tr_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301tr.values = true := by
  decide +kernel
theorem c2301t_closed : every (GhostNGram.checkLocal c2301M c2301S 1) c2301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3326) c2301tl c2301tr (by decide +kernel) c2301tl_closed c2301tr_closed
noncomputable def c2301 : VerifiedNonhalting4 := ⟨c2301M,
  GhostNGram.check_neverHalts c2301M c2301S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2301t_closed)⟩
noncomputable def c2302M : Machine 4 := unpackMachine4 17723847587
noncomputable def c2302tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe03c83f2f0f80310000cfcf3f3c32
noncomputable def c2302tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fff33fc3ff3fffc330ff8ffefff8c3f
noncomputable def c2302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c2302tl c2302tr
noncomputable def c2302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c2302t⟩
theorem c2302tl_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tl.values = true := by
  decide +kernel
theorem c2302tr_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302tr.values = true := by
  decide +kernel
theorem c2302t_closed : every (GhostNGram.checkLocal c2302M c2302S 1) c2302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c2302tl c2302tr (by decide +kernel) c2302tl_closed c2302tr_closed
noncomputable def c2302 : VerifiedNonhalting4 := ⟨c2302M,
  GhostNGram.check_neverHalts c2302M c2302S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2302t_closed)⟩
noncomputable def c2303M : Machine 4 := unpackMachine4 17727047587
noncomputable def c2303t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffcc3ff3fbc330fffc3203cbcfc0000cfc00c4cfe
noncomputable def c2303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c2303t⟩
theorem c2303t_closed : every (GhostNGram.checkLocal c2303M c2303S 1) c2303t.values = true := by
  decide +kernel
noncomputable def c2303 : VerifiedNonhalting4 := ⟨c2303M,
  GhostNGram.check_neverHalts c2303M c2303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2303t_closed)⟩
noncomputable def c2304M : Machine 4 := unpackMachine4 17730255227
noncomputable def c2304t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3ff3cb0f233cbc33f0c8ccdf334031000300cc0c40f2
noncomputable def c2304S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2304t⟩
theorem c2304t_closed : every (GhostNGram.checkLocal c2304M c2304S 1) c2304t.values = true := by
  decide +kernel
noncomputable def c2304 : VerifiedNonhalting4 := ⟨c2304M,
  GhostNGram.check_neverHalts c2304M c2304S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2304t_closed)⟩
noncomputable def c2305M : Machine 4 := unpackMachine4 17730255427
noncomputable def c2305tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x333400dc0340310000c00c0f3031
noncomputable def c2305tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fccf2f0c80f2c3cbcf2
noncomputable def c2305t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2305tl c2305tr
noncomputable def c2305S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2305t⟩
theorem c2305tl_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tl.values = true := by
  decide +kernel
theorem c2305tr_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305tr.values = true := by
  decide +kernel
theorem c2305t_closed : every (GhostNGram.checkLocal c2305M c2305S 1) c2305t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2305tl c2305tr (by decide +kernel) c2305tl_closed c2305tr_closed
noncomputable def c2305 : VerifiedNonhalting4 := ⟨c2305M,
  GhostNGram.check_neverHalts c2305M c2305S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2305t_closed)⟩
noncomputable def c2306M : Machine 4 := unpackMachine4 17733471207
noncomputable def c2306t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3fc038cf2f3cbc3303cbccdf0cb031000003133370f2
noncomputable def c2306S : GhostNGram.Certificate 4 := ⟨(unpackWindows 1 2 2 0x0), (unpackWindows 4 2 2 0xf3c0), c2306t⟩
theorem c2306t_closed : every (GhostNGram.checkLocal c2306M c2306S 1) c2306t.values = true := by
  decide +kernel
noncomputable def c2306 : VerifiedNonhalting4 := ⟨c2306M,
  GhostNGram.check_neverHalts c2306M c2306S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2306t_closed)⟩
noncomputable def c2307M : Machine 4 := unpackMachine4 17749471207
noncomputable def c2307tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3031030c4c3003cc00003133000fc0000000c0003c0000300
noncomputable def c2307tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf032330c8c3cd3cf34c0323c334cccd0c0343c0d30334fccd
noncomputable def c2307tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15409) c2307tll c2307tlr
noncomputable def c2307trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xcec033bcc0ec0c3bc30ec003bc00e30cc8f332003cb0c0e
noncomputable def c2307trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ff30f3fc3cc303fff0cf3333cc0cff033cf0cff333
noncomputable def c2307tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c2307trl c2307trr
noncomputable def c2307t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64562) c2307tl c2307tr
noncomputable def c2307S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c2307t⟩
theorem c2307tll_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tll.values = true := by
  decide +kernel
theorem c2307tlr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tlr.values = true := by
  decide +kernel
theorem c2307tl_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15409) c2307tll c2307tlr (by decide +kernel) c2307tll_closed c2307tlr_closed
theorem c2307trl_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307trl.values = true := by
  decide +kernel
theorem c2307trr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307trr.values = true := by
  decide +kernel
theorem c2307tr_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c2307trl c2307trr (by decide +kernel) c2307trl_closed c2307trr_closed
theorem c2307t_closed : every (GhostNGram.checkLocal c2307M c2307S 2) c2307t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64562) c2307tl c2307tr (by decide +kernel) c2307tl_closed c2307tr_closed
noncomputable def c2307 : VerifiedNonhalting4 := ⟨c2307M,
  GhostNGram.check_neverHalts c2307M c2307S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2307t_closed)⟩
noncomputable def c2308M : Machine 4 := unpackMachine4 17781471207
noncomputable def c2308tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x333730d3c37f0d00c70310000cc0f30030d
noncomputable def c2308tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3fc0fbc3330fccf2f0c80f2c3cbcf2
noncomputable def c2308t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2308tl c2308tr
noncomputable def c2308S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2308t⟩
theorem c2308tl_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tl.values = true := by
  decide +kernel
theorem c2308tr_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308tr.values = true := by
  decide +kernel
theorem c2308t_closed : every (GhostNGram.checkLocal c2308M c2308S 1) c2308t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2308tl c2308tr (by decide +kernel) c2308tl_closed c2308tr_closed
noncomputable def c2308 : VerifiedNonhalting4 := ⟨c2308M,
  GhostNGram.check_neverHalts c2308M c2308S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2308t_closed)⟩
noncomputable def c2309M : Machine 4 := unpackMachine4 17730295267
noncomputable def c2309tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3334031c0c4f0c000030ccc33f0c
noncomputable def c2309tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc3330fccf2f0c80f2c3cbcf2
noncomputable def c2309t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c2309tl c2309tr
noncomputable def c2309S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c2309t⟩
theorem c2309tl_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tl.values = true := by
  decide +kernel
theorem c2309tr_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309tr.values = true := by
  decide +kernel
theorem c2309t_closed : every (GhostNGram.checkLocal c2309M c2309S 1) c2309t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c2309tl c2309tr (by decide +kernel) c2309tl_closed c2309tr_closed
noncomputable def c2309 : VerifiedNonhalting4 := ⟨c2309M,
  GhostNGram.check_neverHalts c2309M c2309S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c2309t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part079
