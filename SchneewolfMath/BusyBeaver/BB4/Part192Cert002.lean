import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part192
noncomputable def c227M : Machine 4 := unpackMachine4 17383879217
noncomputable def c227tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf037c3103c70f1f3c0ff000c0c3033c3ff0
noncomputable def c227tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf08c02330bcc2cf34fcdc337ccd0f37fcd
noncomputable def c227tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c227tll c227tlr
noncomputable def c227trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3ccf0330ccf33333fbcfe3f0bfc230f8ffe
noncomputable def c227trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcffc0ffc3fc3ffccfcf3f00ff03f0cfff3f
noncomputable def c227tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c227trl c227trr
noncomputable def c227t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c227tl c227tr
noncomputable def c227S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c227t⟩
theorem c227tll_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tll.values = true := by
  decide +kernel
theorem c227tlr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tlr.values = true := by
  decide +kernel
theorem c227tl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c227tll c227tlr (by decide +kernel) c227tll_closed c227tlr_closed
theorem c227trl_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trl.values = true := by
  decide +kernel
theorem c227trr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227trr.values = true := by
  decide +kernel
theorem c227tr_closed : every (GhostNGram.checkLocal c227M c227S 1) c227tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c227trl c227trr (by decide +kernel) c227trl_closed c227trr_closed
theorem c227t_closed : every (GhostNGram.checkLocal c227M c227S 1) c227t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c227tl c227tr (by decide +kernel) c227tl_closed c227tr_closed
noncomputable def c227 : VerifiedNonhalting4 := ⟨c227M,
  GhostNGram.check_neverHalts c227M c227S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c227t_closed)⟩
noncomputable def c228M : Machine 4 := unpackMachine4 17390279217
noncomputable def c228tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0f340f1c3c4ccdf3c0ff000c3c3033c3ff0
noncomputable def c228tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc230f83c2cf08fc2f008cc23f37fcd300bcc2
noncomputable def c228tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13261) c228tll c228tlr
noncomputable def c228trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fc0ff3333ccff33fffbc3333fbcfe3ff8333
noncomputable def c228trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x33ffffff0fff3fc3ff3cfff3ff0fc33fccfc0ff
noncomputable def c228tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3135) c228trl c228trr
noncomputable def c228t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c228tl c228tr
noncomputable def c228S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c228t⟩
theorem c228tll_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tll.values = true := by
  decide +kernel
theorem c228tlr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tlr.values = true := by
  decide +kernel
theorem c228tl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13261) c228tll c228tlr (by decide +kernel) c228tll_closed c228tlr_closed
theorem c228trl_closed : every (GhostNGram.checkLocal c228M c228S 1) c228trl.values = true := by
  decide +kernel
theorem c228trr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228trr.values = true := by
  decide +kernel
theorem c228tr_closed : every (GhostNGram.checkLocal c228M c228S 1) c228tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3135) c228trl c228trr (by decide +kernel) c228trl_closed c228trr_closed
theorem c228t_closed : every (GhostNGram.checkLocal c228M c228S 1) c228t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c228tl c228tr (by decide +kernel) c228tl_closed c228tr_closed
noncomputable def c228 : VerifiedNonhalting4 := ⟨c228M,
  GhostNGram.check_neverHalts c228M c228S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c228t_closed)⟩
noncomputable def c229M : Machine 4 := unpackMachine4 18625479217
noncomputable def c229tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f0cd0c33730cd3c33433f0000c0f030fc0c000f1
noncomputable def c229tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fff00fcf03f0c3fc0f3300f0b3033fc0ccc03f
noncomputable def c229t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c229tl c229tr
noncomputable def c229S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c229t⟩
theorem c229tl_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tl.values = true := by
  decide +kernel
theorem c229tr_closed : every (GhostNGram.checkLocal c229M c229S 2) c229tr.values = true := by
  decide +kernel
theorem c229t_closed : every (GhostNGram.checkLocal c229M c229S 2) c229t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c229tl c229tr (by decide +kernel) c229tl_closed c229tr_closed
noncomputable def c229 : VerifiedNonhalting4 := ⟨c229M,
  GhostNGram.check_neverHalts c229M c229S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c229t_closed)⟩
noncomputable def c230M : Machine 4 := unpackMachine4 25025479237
noncomputable def c230tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cc3cf30c0ccf033033cc3cfc3f3f0000c033f0ccfc3000c
noncomputable def c230tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ffcd00f083fcdcff34ffcdc3f34cfcd003c700f103f37cfcd
noncomputable def c230tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c230tll c230tlr
noncomputable def c230trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3ff3303fcc3f33cfcccff33c3ccccf3330f0bc3c203ccfcf33
noncomputable def c230trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0ffc03ffc0ffcc3ffcffccfff333fcfcff30ffcffff3
noncomputable def c230tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200691) c230trl c230trr
noncomputable def c230t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 197570) c230tl c230tr
noncomputable def c230S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c230t⟩
theorem c230tll_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tll.values = true := by
  decide +kernel
theorem c230tlr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tlr.values = true := by
  decide +kernel
theorem c230tl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c230tll c230tlr (by decide +kernel) c230tll_closed c230tlr_closed
theorem c230trl_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trl.values = true := by
  decide +kernel
theorem c230trr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230trr.values = true := by
  decide +kernel
theorem c230tr_closed : every (GhostNGram.checkLocal c230M c230S 2) c230tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200691) c230trl c230trr (by decide +kernel) c230trl_closed c230trr_closed
theorem c230t_closed : every (GhostNGram.checkLocal c230M c230S 2) c230t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 197570) c230tl c230tr (by decide +kernel) c230tl_closed c230tr_closed
noncomputable def c230 : VerifiedNonhalting4 := ⟨c230M,
  GhostNGram.check_neverHalts c230M c230S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c230t_closed)⟩
noncomputable def c231M : Machine 4 := unpackMachine4 705535237
noncomputable def c231tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0333000c30330f3f0000c033f0ccfc3f3f0
noncomputable def c231tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33ff40ffdc3ff400f1ccf30f3ccfcf3300f1
noncomputable def c231tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c231tll c231tlr
noncomputable def c231tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xffccf3f333fccfcf33c3ccccf330fccfc3c2c0f08c3c2ffff43ffdcfff4fffd00f080f33
noncomputable def c231t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c231tl c231tr
noncomputable def c231S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c231t⟩
theorem c231tll_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tll.values = true := by
  decide +kernel
theorem c231tlr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tlr.values = true := by
  decide +kernel
theorem c231tl_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c231tll c231tlr (by decide +kernel) c231tll_closed c231tlr_closed
theorem c231tr_closed : every (GhostNGram.checkLocal c231M c231S 2) c231tr.values = true := by
  decide +kernel
theorem c231t_closed : every (GhostNGram.checkLocal c231M c231S 2) c231t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c231tl c231tr (by decide +kernel) c231tl_closed c231tr_closed
noncomputable def c231 : VerifiedNonhalting4 := ⟨c231M,
  GhostNGram.check_neverHalts c231M c231S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c231t_closed)⟩
noncomputable def c232M : Machine 4 := unpackMachine4 1985535257
noncomputable def c232tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30ff0c0fc033f003fc300f0000c33030003c003f0
noncomputable def c232tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f1cff30c031003c733cccc03330cc0cf303fcc
noncomputable def c232tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16368) c232tll c232tlr
noncomputable def c232trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330c203ff4cffd0c308c0fd03fc4cff1300f4c3fd
noncomputable def c232trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x33c3cc30f03c3c0f3303f083fc2cff08030f
noncomputable def c232tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c232trl c232trr
noncomputable def c232t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50161) c232tl c232tr
noncomputable def c232S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 4 3 2 0xcc3300), c232t⟩
theorem c232tll_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tll.values = true := by
  decide +kernel
theorem c232tlr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tlr.values = true := by
  decide +kernel
theorem c232tl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16368) c232tll c232tlr (by decide +kernel) c232tll_closed c232tlr_closed
theorem c232trl_closed : every (GhostNGram.checkLocal c232M c232S 2) c232trl.values = true := by
  decide +kernel
theorem c232trr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232trr.values = true := by
  decide +kernel
theorem c232tr_closed : every (GhostNGram.checkLocal c232M c232S 2) c232tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c232trl c232trr (by decide +kernel) c232trl_closed c232trr_closed
theorem c232t_closed : every (GhostNGram.checkLocal c232M c232S 2) c232t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50161) c232tl c232tr (by decide +kernel) c232tl_closed c232tr_closed
noncomputable def c232 : VerifiedNonhalting4 := ⟨c232M,
  GhostNGram.check_neverHalts c232M c232S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c232t_closed)⟩
noncomputable def c233M : Machine 4 := unpackMachine4 8385535257
noncomputable def c233tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcffc0300cccfc33cf00cfc03ff0cfcc33c30cccc00c30000c330300f0c330f0
noncomputable def c233tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x30cc4cf31300c43fcccff30cc310cf3330cccf333330c0f0333c0ccfc3333cc
noncomputable def c233tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c233tll c233tlr
noncomputable def c233trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3ff4cffd333f400fd303f4c3fd30cf4c03d330f4c3f1303c4ccf133fc4cf3d
noncomputable def c233trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0f33c3c030fcff080f3330c3c33c2ccf0b3cc2cc3083cc200f083fc2
noncomputable def c233tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c233trl c233trr
noncomputable def c233t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c233tl c233tr
noncomputable def c233S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c233t⟩
theorem c233tll_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tll.values = true := by
  decide +kernel
theorem c233tlr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tlr.values = true := by
  decide +kernel
theorem c233tl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c233tll c233tlr (by decide +kernel) c233tll_closed c233tlr_closed
theorem c233trl_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trl.values = true := by
  decide +kernel
theorem c233trr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233trr.values = true := by
  decide +kernel
theorem c233tr_closed : every (GhostNGram.checkLocal c233M c233S 2) c233tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c233trl c233trr (by decide +kernel) c233trl_closed c233trr_closed
theorem c233t_closed : every (GhostNGram.checkLocal c233M c233S 2) c233t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c233tl c233tr (by decide +kernel) c233tl_closed c233tr_closed
noncomputable def c233 : VerifiedNonhalting4 := ⟨c233M,
  GhostNGram.check_neverHalts c233M c233S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c233t_closed)⟩
noncomputable def c234M : Machine 4 := unpackMachine4 10945535257
noncomputable def c234tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xf030300ccc0303ff00cfc333f0cffc330f0cccc33f300f0c000300c0c33030cf0c33cf0
noncomputable def c234tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x30fc4c0f1333c4cf31330c4c331003c73fccccf303fcccf333330ccfc3330cc0cf30c031
noncomputable def c234tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 211980) c234tll c234tlr
noncomputable def c234trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xcf0080c020f008300233ff40002cc008c3fd303f4ccfd33cf4c03d330f4c33d003f40ffd
noncomputable def c234trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x33c3cc30f03c3cc00f03ccc000f00c3f3fc2ccf083fc200f0b30c20f30b3cc20cf080033
noncomputable def c234tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12482) c234trl c234trr
noncomputable def c234t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c234tl c234tr
noncomputable def c234S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 4 3 2 0xcc3300), c234t⟩
theorem c234tll_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tll.values = true := by
  decide +kernel
theorem c234tlr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tlr.values = true := by
  decide +kernel
theorem c234tl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 211980) c234tll c234tlr (by decide +kernel) c234tll_closed c234tlr_closed
theorem c234trl_closed : every (GhostNGram.checkLocal c234M c234S 2) c234trl.values = true := by
  decide +kernel
theorem c234trr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234trr.values = true := by
  decide +kernel
theorem c234tr_closed : every (GhostNGram.checkLocal c234M c234S 2) c234tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12482) c234trl c234trr (by decide +kernel) c234trl_closed c234trr_closed
theorem c234t_closed : every (GhostNGram.checkLocal c234M c234S 2) c234t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c234tl c234tr (by decide +kernel) c234tl_closed c234tr_closed
noncomputable def c234 : VerifiedNonhalting4 := ⟨c234M,
  GhostNGram.check_neverHalts c234M c234S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c234t_closed)⟩
noncomputable def c235M : Machine 4 := unpackMachine4 21185535257
noncomputable def c235tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc033330cccfc03ff0cffc03cf0cf3c330f0000c33030033c033f0
noncomputable def c235tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303c4ccf1cff30c031003c433ccccf303ccc0c33330cccf3303fcc
noncomputable def c235tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212748) c235tll c235tlr
noncomputable def c235trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x33ff430c200ff4c3fd03ff4cf3d303f4c03d30fc4cff130cf4ccfd
noncomputable def c235trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3f33cfc0f3300cfcc33f03f083fc200f0833c2ccf0b3fc2
noncomputable def c235tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209090) c235trl c235trr
noncomputable def c235t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 1009) c235tl c235tr
noncomputable def c235S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c235t⟩
theorem c235tll_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tll.values = true := by
  decide +kernel
theorem c235tlr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tlr.values = true := by
  decide +kernel
theorem c235tl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212748) c235tll c235tlr (by decide +kernel) c235tll_closed c235tlr_closed
theorem c235trl_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trl.values = true := by
  decide +kernel
theorem c235trr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235trr.values = true := by
  decide +kernel
theorem c235tr_closed : every (GhostNGram.checkLocal c235M c235S 2) c235tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209090) c235trl c235trr (by decide +kernel) c235trl_closed c235trr_closed
theorem c235t_closed : every (GhostNGram.checkLocal c235M c235S 2) c235t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 1009) c235tl c235tr (by decide +kernel) c235tl_closed c235tr_closed
noncomputable def c235 : VerifiedNonhalting4 := ⟨c235M,
  GhostNGram.check_neverHalts c235M c235S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c235t_closed)⟩
noncomputable def c236M : Machine 4 := unpackMachine4 23745535257
noncomputable def c236tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3330ccfc333ff0ccfc03ff0cc0303cf0cf3c030f0000c33030cc3c033f0
noncomputable def c236tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c4c3f1300c400f1303c733cc0ff333ccccc3303ccc0cf333fcc
noncomputable def c236tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12492) c236tll c236tlr
noncomputable def c236trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcc3080cc203ff4cffd0c308ccfd00ff4cf3d300f4c33d303f4c3fd
noncomputable def c236trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cfccf3f03ccc033f30cfc3fc2cff0833c2cf30803c2ccf080333
noncomputable def c236tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 15554) c236trl c236trr
noncomputable def c236t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53233) c236tl c236tr
noncomputable def c236S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 4 3 2 0xcc3300), c236t⟩
theorem c236tll_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tll.values = true := by
  decide +kernel
theorem c236tlr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tlr.values = true := by
  decide +kernel
theorem c236tl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12492) c236tll c236tlr (by decide +kernel) c236tll_closed c236tlr_closed
theorem c236trl_closed : every (GhostNGram.checkLocal c236M c236S 2) c236trl.values = true := by
  decide +kernel
theorem c236trr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236trr.values = true := by
  decide +kernel
theorem c236tr_closed : every (GhostNGram.checkLocal c236M c236S 2) c236tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 15554) c236trl c236trr (by decide +kernel) c236trl_closed c236trr_closed
theorem c236t_closed : every (GhostNGram.checkLocal c236M c236S 2) c236t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53233) c236tl c236tr (by decide +kernel) c236tl_closed c236tr_closed
noncomputable def c236 : VerifiedNonhalting4 := ⟨c236M,
  GhostNGram.check_neverHalts c236M c236S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c236t_closed)⟩
noncomputable def c237M : Machine 4 := unpackMachine4 708735277
noncomputable def c237tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f00c0cf30300cfcfc3000c3c03033f0ccfc0f030000c03030fc0c0f3f0
noncomputable def c237tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x30ffd33ff7f0fdcc3f4f0fd03ff400fdc03f400f13cf33f3ccc03c430fd
noncomputable def c237tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c237tll c237tlr
noncomputable def c237trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc0cef0338c3c200f0b03c2f0f08000230008fffd0fff73ffdffff7c002
noncomputable def c237trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xff33ffccc3f3333ccfcf33cfccff03303ccf3033c00cc30333c0cf0f33
noncomputable def c237tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 51) c237trl c237trr
noncomputable def c237t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c237tl c237tr
noncomputable def c237S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c237t⟩
theorem c237tll_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tll.values = true := by
  decide +kernel
theorem c237tlr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tlr.values = true := by
  decide +kernel
theorem c237tl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c237tll c237tlr (by decide +kernel) c237tll_closed c237tlr_closed
theorem c237trl_closed : every (GhostNGram.checkLocal c237M c237S 2) c237trl.values = true := by
  decide +kernel
theorem c237trr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237trr.values = true := by
  decide +kernel
theorem c237tr_closed : every (GhostNGram.checkLocal c237M c237S 2) c237tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 51) c237trl c237trr (by decide +kernel) c237trl_closed c237trr_closed
theorem c237t_closed : every (GhostNGram.checkLocal c237M c237S 2) c237t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c237tl c237tr (by decide +kernel) c237tl_closed c237tr_closed
noncomputable def c237 : VerifiedNonhalting4 := ⟨c237M,
  GhostNGram.check_neverHalts c237M c237S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c237t_closed)⟩
noncomputable def c238M : Machine 4 := unpackMachine4 711935277
noncomputable def c238tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x33ccccf30f00cfcfc0300cfc03033f0ccfc0f030000c03030fc0c0f3f0
noncomputable def c238tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ff70ffdcc3f4f0fdfc3f400fdc03f700f1fcf3000f1c00f430fd
noncomputable def c238tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62412) c238tll c238tlr
noncomputable def c238trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xf0f08c0ce00f0b03c230f0bfffd3000b3ffdf3ff43ffd3fff7c002
noncomputable def c238trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccfff33f3ccc3f33cfccc0f33c3cccf0330c0cf3033fc0cccf33
noncomputable def c238tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245966) c238trl c238trr
noncomputable def c238t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c238tl c238tr
noncomputable def c238S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c238t⟩
theorem c238tll_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tll.values = true := by
  decide +kernel
theorem c238tlr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tlr.values = true := by
  decide +kernel
theorem c238tl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62412) c238tll c238tlr (by decide +kernel) c238tll_closed c238tlr_closed
theorem c238trl_closed : every (GhostNGram.checkLocal c238M c238S 2) c238trl.values = true := by
  decide +kernel
theorem c238trr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238trr.values = true := by
  decide +kernel
theorem c238tr_closed : every (GhostNGram.checkLocal c238M c238S 2) c238tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245966) c238trl c238trr (by decide +kernel) c238trl_closed c238trr_closed
theorem c238t_closed : every (GhostNGram.checkLocal c238M c238S 2) c238t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c238tl c238tr (by decide +kernel) c238tl_closed c238tr_closed
noncomputable def c238 : VerifiedNonhalting4 := ⟨c238M,
  GhostNGram.check_neverHalts c238M c238S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c238t_closed)⟩
noncomputable def c239M : Machine 4 := unpackMachine4 724735277
noncomputable def c239tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff033c3cf03fc0f3000c0c30f0c3f30
noncomputable def c239tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd3f33fcc03c4cccf030f0cfc33ccc
noncomputable def c239tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3084) c239tll c239tlr
noncomputable def c239trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33c2cc0b0c20f0bffdf3f43fd3ff7002
noncomputable def c239trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccc3333cccc33cc3b0cecf3bc33
noncomputable def c239tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12302) c239trl c239trr
noncomputable def c239t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c239tl c239tr
noncomputable def c239S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c239t⟩
theorem c239tll_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tll.values = true := by
  decide +kernel
theorem c239tlr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tlr.values = true := by
  decide +kernel
theorem c239tl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3084) c239tll c239tlr (by decide +kernel) c239tll_closed c239tlr_closed
theorem c239trl_closed : every (GhostNGram.checkLocal c239M c239S 1) c239trl.values = true := by
  decide +kernel
theorem c239trr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239trr.values = true := by
  decide +kernel
theorem c239tr_closed : every (GhostNGram.checkLocal c239M c239S 1) c239tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12302) c239trl c239trr (by decide +kernel) c239trl_closed c239trr_closed
theorem c239t_closed : every (GhostNGram.checkLocal c239M c239S 1) c239t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c239tl c239tr (by decide +kernel) c239tl_closed c239tr_closed
noncomputable def c239 : VerifiedNonhalting4 := ⟨c239M,
  GhostNGram.check_neverHalts c239M c239S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c239t_closed)⟩
noncomputable def c240M : Machine 4 := unpackMachine4 727935277
noncomputable def c240tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf130c43313cc4ccc00c0cf03fc0fcc
noncomputable def c240tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccf0cecf3b30e03083c2c0380ce
noncomputable def c240t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c240tl c240tr
noncomputable def c240S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c240t⟩
theorem c240tl_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tl.values = true := by
  decide +kernel
theorem c240tr_closed : every (GhostNGram.checkLocal c240M c240S 1) c240tr.values = true := by
  decide +kernel
theorem c240t_closed : every (GhostNGram.checkLocal c240M c240S 1) c240t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c240tl c240tr (by decide +kernel) c240tl_closed c240tr_closed
noncomputable def c240 : VerifiedNonhalting4 := ⟨c240M,
  GhostNGram.check_neverHalts c240M c240S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c240t_closed)⟩
noncomputable def c241M : Machine 4 := unpackMachine4 756735277
noncomputable def c241t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff83330f0b03ec3f8fcc03c4ff000c0cf033303fd
noncomputable def c241S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c241t⟩
theorem c241t_closed : every (GhostNGram.checkLocal c241M c241S 1) c241t.values = true := by
  decide +kernel
noncomputable def c241 : VerifiedNonhalting4 := ⟨c241M,
  GhostNGram.check_neverHalts c241M c241S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c241t_closed)⟩
noncomputable def c242M : Machine 4 := unpackMachine4 759935277
noncomputable def c242t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccc3fecffb03e0ff43c2c3f83f103c4cf1333003033c0ff03f30ff1
noncomputable def c242S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c242t⟩
theorem c242t_closed : every (GhostNGram.checkLocal c242M c242S 1) c242t.values = true := by
  decide +kernel
noncomputable def c242 : VerifiedNonhalting4 := ⟨c242M,
  GhostNGram.check_neverHalts c242M c242S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c242t_closed)⟩
noncomputable def c243M : Machine 4 := unpackMachine4 1985535297
noncomputable def c243tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3300c0cf33f3f0c0030300c0cfc333f0000c03030cc0c0f3f0
noncomputable def c243tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc3ff4c0fdf03f40ffdc03c400fd3cf33f3cc003c700fd
noncomputable def c243tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c243tll c243tlr
noncomputable def c243trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf03c230f0bc3c23fff7fffdf3ff43ffdcfff403c2
noncomputable def c243trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf033cff33ffcccc0cff3ccc3f3303ccf0f3333ccf3f33
noncomputable def c243tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c243trl c243trr
noncomputable def c243t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 53245) c243tl c243tr
noncomputable def c243S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c243t⟩
theorem c243tll_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tll.values = true := by
  decide +kernel
theorem c243tlr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tlr.values = true := by
  decide +kernel
theorem c243tl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c243tll c243tlr (by decide +kernel) c243tll_closed c243tlr_closed
theorem c243trl_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trl.values = true := by
  decide +kernel
theorem c243trr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243trr.values = true := by
  decide +kernel
theorem c243tr_closed : every (GhostNGram.checkLocal c243M c243S 2) c243tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c243trl c243trr (by decide +kernel) c243trl_closed c243trr_closed
theorem c243t_closed : every (GhostNGram.checkLocal c243M c243S 2) c243t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 53245) c243tl c243tr (by decide +kernel) c243tl_closed c243tr_closed
noncomputable def c243 : VerifiedNonhalting4 := ⟨c243M,
  GhostNGram.check_neverHalts c243M c243S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c243t_closed)⟩
noncomputable def c244M : Machine 4 := unpackMachine4 8385535297
noncomputable def c244tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x33cccc030330cccc333330000c330300ccc033f0
noncomputable def c244tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0cf300cc0f33303cc0ffd303f40cfd333f403c2
noncomputable def c244t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c244tl c244tr
noncomputable def c244S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3300), (unpackWindows 4 3 2 0xcc3300), c244t⟩
theorem c244tl_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tl.values = true := by
  decide +kernel
theorem c244tr_closed : every (GhostNGram.checkLocal c244M c244S 2) c244tr.values = true := by
  decide +kernel
theorem c244t_closed : every (GhostNGram.checkLocal c244M c244S 2) c244t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c244tl c244tr (by decide +kernel) c244tl_closed c244tr_closed
noncomputable def c244 : VerifiedNonhalting4 := ⟨c244M,
  GhostNGram.check_neverHalts c244M c244S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c244t_closed)⟩
noncomputable def c245M : Machine 4 := unpackMachine4 10945535297
noncomputable def c245tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x300ccccc330f00cfc03c30000c03030cc0c33c30
noncomputable def c245tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xccfd003c400fd303f730cc0f0333c0cccc3033cc
noncomputable def c245tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208908) c245tll c245tlr
noncomputable def c245trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc033ccc0803c2000cf300203ff400020c0083302
noncomputable def c245trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3033c0c0f3303c000f30ccc0f33303ccc00f
noncomputable def c245tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52275) c245trl c245trr
noncomputable def c245t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c245tl c245tr
noncomputable def c245S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xf0ccc00), (unpackWindows 4 3 2 0xcc3300), c245t⟩
theorem c245tll_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tll.values = true := by
  decide +kernel
theorem c245tlr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tlr.values = true := by
  decide +kernel
theorem c245tl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208908) c245tll c245tlr (by decide +kernel) c245tll_closed c245tlr_closed
theorem c245trl_closed : every (GhostNGram.checkLocal c245M c245S 2) c245trl.values = true := by
  decide +kernel
theorem c245trr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245trr.values = true := by
  decide +kernel
theorem c245tr_closed : every (GhostNGram.checkLocal c245M c245S 2) c245tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52275) c245trl c245trr (by decide +kernel) c245trl_closed c245trr_closed
theorem c245t_closed : every (GhostNGram.checkLocal c245M c245S 2) c245t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c245tl c245tr (by decide +kernel) c245tl_closed c245tr_closed
noncomputable def c245 : VerifiedNonhalting4 := ⟨c245M,
  GhostNGram.check_neverHalts c245M c245S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c245t_closed)⟩
noncomputable def c246M : Machine 4 := unpackMachine4 16065535297
noncomputable def c246tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3303d3c03033cc003c433f0000c330303c0c3300c
noncomputable def c246tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xc0ff300cfc03303ccc0ffdf03f430fdcc3f403c2
noncomputable def c246t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49405) c246tl c246tr
noncomputable def c246S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0x3f30fc300), c246t⟩
theorem c246tl_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tl.values = true := by
  decide +kernel
theorem c246tr_closed : every (GhostNGram.checkLocal c246M c246S 2) c246tr.values = true := by
  decide +kernel
theorem c246t_closed : every (GhostNGram.checkLocal c246M c246S 2) c246t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49405) c246tl c246tr (by decide +kernel) c246tl_closed c246tr_closed
noncomputable def c246 : VerifiedNonhalting4 := ⟨c246M,
  GhostNGram.check_neverHalts c246M c246S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c246t_closed)⟩
noncomputable def c247M : Machine 4 := unpackMachine4 21185535297
noncomputable def c247t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3ff3ff0f08333c0fcfcc03c4ff000c0cf033303fd
noncomputable def c247S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c247t⟩
theorem c247t_closed : every (GhostNGram.checkLocal c247M c247S 1) c247t.values = true := by
  decide +kernel
noncomputable def c247 : VerifiedNonhalting4 := ⟨c247M,
  GhostNGram.check_neverHalts c247M c247S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c247t_closed)⟩
noncomputable def c248M : Machine 4 := unpackMachine4 23745535297
noncomputable def c248tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3080f10ff4ccc00c0cf03fc0fcc
noncomputable def c248tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcfff33fc3ff03f0f08fc20ccc33f
noncomputable def c248t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c248tl c248tr
noncomputable def c248S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c248t⟩
theorem c248tl_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tl.values = true := by
  decide +kernel
theorem c248tr_closed : every (GhostNGram.checkLocal c248M c248S 1) c248tr.values = true := by
  decide +kernel
theorem c248t_closed : every (GhostNGram.checkLocal c248M c248S 1) c248t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c248tl c248tr (by decide +kernel) c248tl_closed c248tr_closed
noncomputable def c248 : VerifiedNonhalting4 := ⟨c248M,
  GhostNGram.check_neverHalts c248M c248S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c248t_closed)⟩
noncomputable def c249M : Machine 4 := unpackMachine4 724735457
noncomputable def c249tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3cf3c0ff0ffc3f3000c3c300cc0cf0
noncomputable def c249tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcc7ffcf0c7cfc3cf3f3c33f0ffc
noncomputable def c249tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 828) c249tll c249tlr
noncomputable def c249trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdfcf4cfdf3f7ff133c7cf13fc7c3d
noncomputable def c249trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccfceff3bccefff43c233383ce
noncomputable def c249tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c249trl c249trr
noncomputable def c249t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c249tl c249tr
noncomputable def c249S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c249t⟩
theorem c249tll_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tll.values = true := by
  decide +kernel
theorem c249tlr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tlr.values = true := by
  decide +kernel
theorem c249tl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 828) c249tll c249tlr (by decide +kernel) c249tll_closed c249tlr_closed
theorem c249trl_closed : every (GhostNGram.checkLocal c249M c249S 1) c249trl.values = true := by
  decide +kernel
theorem c249trr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249trr.values = true := by
  decide +kernel
theorem c249tr_closed : every (GhostNGram.checkLocal c249M c249S 1) c249tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c249trl c249trr (by decide +kernel) c249trl_closed c249trr_closed
theorem c249t_closed : every (GhostNGram.checkLocal c249M c249S 1) c249t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c249tl c249tr (by decide +kernel) c249tl_closed c249tr_closed
noncomputable def c249 : VerifiedNonhalting4 := ⟨c249M,
  GhostNGram.check_neverHalts c249M c249S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c249t_closed)⟩
noncomputable def c250M : Machine 4 := unpackMachine4 727935457
noncomputable def c250tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c3103c4ffc33f3cfcfff0ff0ffc0cf000c3c30f3c3c3c
noncomputable def c250tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf338333fff43c2333bcfd0ff7f3d0cf4f3d33f4ffd
noncomputable def c250t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c250tl c250tr
noncomputable def c250S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c250t⟩
theorem c250tl_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tl.values = true := by
  decide +kernel
theorem c250tr_closed : every (GhostNGram.checkLocal c250M c250S 1) c250tr.values = true := by
  decide +kernel
theorem c250t_closed : every (GhostNGram.checkLocal c250M c250S 1) c250t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c250tl c250tr (by decide +kernel) c250tl_closed c250tr_closed
noncomputable def c250 : VerifiedNonhalting4 := ⟨c250M,
  GhostNGram.check_neverHalts c250M c250S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c250t_closed)⟩
noncomputable def c251M : Machine 4 := unpackMachine4 731135457
noncomputable def c251tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3cf0f3cf03fc3ff03cc3f3000c0c30f0c0cf0
noncomputable def c251tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffc7f3103c7cf13ff3ffcfcf0cfcf3f3c31
noncomputable def c251tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c251tll c251tlr
noncomputable def c251trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3bffd00083c2f3f43fdfcf40fd33f4ffd
noncomputable def c251trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcccfceff38033fc38ccef03830e3c3bcce
noncomputable def c251tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c251trl c251trr
noncomputable def c251t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c251tl c251tr
noncomputable def c251S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c251t⟩
theorem c251tll_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tll.values = true := by
  decide +kernel
theorem c251tlr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tlr.values = true := by
  decide +kernel
theorem c251tl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c251tll c251tlr (by decide +kernel) c251tll_closed c251tlr_closed
theorem c251trl_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trl.values = true := by
  decide +kernel
theorem c251trr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251trr.values = true := by
  decide +kernel
theorem c251tr_closed : every (GhostNGram.checkLocal c251M c251S 1) c251tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c251trl c251trr (by decide +kernel) c251trl_closed c251trr_closed
theorem c251t_closed : every (GhostNGram.checkLocal c251M c251S 1) c251t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c251tl c251tr (by decide +kernel) c251tl_closed c251tr_closed
noncomputable def c251 : VerifiedNonhalting4 := ⟨c251M,
  GhostNGram.check_neverHalts c251M c251S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c251t_closed)⟩
noncomputable def c252M : Machine 4 := unpackMachine4 756735457
noncomputable def c252tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0c7cfc0ff0ffc3fc3c3c00c3c3033c0cfc
noncomputable def c252tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3c233fbcfe0ff4ffdf0f4cfdf3f7ffd
noncomputable def c252t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c252tl c252tr
noncomputable def c252S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c252t⟩
theorem c252tl_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tl.values = true := by
  decide +kernel
theorem c252tr_closed : every (GhostNGram.checkLocal c252M c252S 1) c252tr.values = true := by
  decide +kernel
theorem c252t_closed : every (GhostNGram.checkLocal c252M c252S 1) c252t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c252tl c252tr (by decide +kernel) c252tl_closed c252tr_closed
noncomputable def c252 : VerifiedNonhalting4 := ⟨c252M,
  GhostNGram.check_neverHalts c252M c252S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c252t_closed)⟩
noncomputable def c253M : Machine 4 := unpackMachine4 759935457
noncomputable def c253tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0c7cfc3ff3ffc3fc3c3c00c3c3033c0cfc
noncomputable def c253tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc3c233fbcfe0ff4ffdf0f4cfdf3f7ffd
noncomputable def c253t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c253tl c253tr
noncomputable def c253S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c253t⟩
theorem c253tl_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tl.values = true := by
  decide +kernel
theorem c253tr_closed : every (GhostNGram.checkLocal c253M c253S 1) c253tr.values = true := by
  decide +kernel
theorem c253t_closed : every (GhostNGram.checkLocal c253M c253S 1) c253t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c253tl c253tr (by decide +kernel) c253tl_closed c253tr_closed
noncomputable def c253 : VerifiedNonhalting4 := ⟨c253M,
  GhostNGram.check_neverHalts c253M c253S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c253t_closed)⟩
noncomputable def c254M : Machine 4 := unpackMachine4 763135457
noncomputable def c254tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c3103c7cfc3ff3ffc3fc3c3c00c3c3033c0cfc
noncomputable def c254tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffe0ccfcfe0ff8ffefff43c233f7cfd0ff4cfe
noncomputable def c254t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c254tl c254tr
noncomputable def c254S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c254t⟩
theorem c254tl_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tl.values = true := by
  decide +kernel
theorem c254tr_closed : every (GhostNGram.checkLocal c254M c254S 1) c254tr.values = true := by
  decide +kernel
theorem c254t_closed : every (GhostNGram.checkLocal c254M c254S 1) c254t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c254tl c254tr (by decide +kernel) c254tl_closed c254tr_closed
noncomputable def c254 : VerifiedNonhalting4 := ⟨c254M,
  GhostNGram.check_neverHalts c254M c254S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c254t_closed)⟩
noncomputable def c255M : Machine 4 := unpackMachine4 756735477
noncomputable def c255t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfff83330f0bc3ef3f8ffc03c4ff000c0cf033f03fd
noncomputable def c255S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c255t⟩
theorem c255t_closed : every (GhostNGram.checkLocal c255M c255S 1) c255t.values = true := by
  decide +kernel
noncomputable def c255 : VerifiedNonhalting4 := ⟨c255M,
  GhostNGram.check_neverHalts c255M c255S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c255t_closed)⟩
noncomputable def c256M : Machine 4 := unpackMachine4 763135477
noncomputable def c256t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333ffbffef3fbc3e33f83fe0ff4ffc03c4ff000c0cf033f03c2
noncomputable def c256S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c256t⟩
theorem c256t_closed : every (GhostNGram.checkLocal c256M c256S 1) c256t.values = true := by
  decide +kernel
noncomputable def c256 : VerifiedNonhalting4 := ⟨c256M,
  GhostNGram.check_neverHalts c256M c256S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c256t_closed)⟩
noncomputable def c257M : Machine 4 := unpackMachine4 1985535497
noncomputable def c257tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf13c0f3f03c0cff033f0000c0f030fc0c3c03c
noncomputable def c257tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf0cfcc0cff03303ccc0ffdcc3f4f0fdfc3f403c2
noncomputable def c257t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12541) c257tl c257tr
noncomputable def c257S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c257t⟩
theorem c257tl_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tl.values = true := by
  decide +kernel
theorem c257tr_closed : every (GhostNGram.checkLocal c257M c257S 2) c257tr.values = true := by
  decide +kernel
theorem c257t_closed : every (GhostNGram.checkLocal c257M c257S 2) c257t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12541) c257tl c257tr (by decide +kernel) c257tl_closed c257tr_closed
noncomputable def c257 : VerifiedNonhalting4 := ⟨c257M,
  GhostNGram.check_neverHalts c257M c257S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c257t_closed)⟩
noncomputable def c258M : Machine 4 := unpackMachine4 16065535497
noncomputable def c258t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cccf0ff00f0bf0fd03ff7f033fc0f433fc003c433f0000c3f030fc0f0f0fd
noncomputable def c258S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c258t⟩
theorem c258t_closed : every (GhostNGram.checkLocal c258M c258S 2) c258t.values = true := by
  decide +kernel
noncomputable def c258 : VerifiedNonhalting4 := ⟨c258M,
  GhostNGram.check_neverHalts c258M c258S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c258t_closed)⟩
noncomputable def c259M : Machine 4 := unpackMachine4 708743257
noncomputable def c259tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3f400f1fc0f4f0fdf00330031000c3f0f00cfc3f031
noncomputable def c259tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3ccff0ce3cccff333f030803c23cff7f3fd03ff4f0ce
noncomputable def c259t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c259tl c259tr
noncomputable def c259S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 5 3 2 0x3f3c3f00), c259t⟩
theorem c259tl_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tl.values = true := by
  decide +kernel
theorem c259tr_closed : every (GhostNGram.checkLocal c259M c259S 2) c259tr.values = true := by
  decide +kernel
theorem c259t_closed : every (GhostNGram.checkLocal c259M c259S 2) c259t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c259tl c259tr (by decide +kernel) c259tl_closed c259tr_closed
noncomputable def c259 : VerifiedNonhalting4 := ⟨c259M,
  GhostNGram.check_neverHalts c259M c259S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c259t_closed)⟩
noncomputable def c260M : Machine 4 := unpackMachine4 708743277
noncomputable def c260tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x303f7c0fd003c7303dfc0f7c00c3c0c433f0000c3303030033f031
noncomputable def c260tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c03303cccf0cefc338c03300f0830ce0cff40ffdc000b30ce
noncomputable def c260t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c260tl c260tr
noncomputable def c260S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 7 3 2 0x3f3f30fc300), c260t⟩
theorem c260tl_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tl.values = true := by
  decide +kernel
theorem c260tr_closed : every (GhostNGram.checkLocal c260M c260S 2) c260tr.values = true := by
  decide +kernel
theorem c260t_closed : every (GhostNGram.checkLocal c260M c260S 2) c260t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c260tl c260tr (by decide +kernel) c260tl_closed c260tr_closed
noncomputable def c260 : VerifiedNonhalting4 := ⟨c260M,
  GhostNGram.check_neverHalts c260M c260S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c260t_closed)⟩
noncomputable def c261M : Machine 4 := unpackMachine4 708743297
noncomputable def c261tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f031003c4c00cf0030f031ccfc0f3f0000c030300cfc3f3f0
noncomputable def c261tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f3fd03ff433fdccff4f3fdc03f4f0fd0c0f7f03d003f7f0fd
noncomputable def c261tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196849) c261tll c261tlr
noncomputable def c261trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3c3c20c33803c2c0f08c3c2cfff4fffd33ff7cffd0fff7fffd
noncomputable def c261trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xff33ffccfcf330fccf3f3303ccf0f333c33bf0cec00cccf33
noncomputable def c261tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209102) c261trl c261trr
noncomputable def c261t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 200701) c261tl c261tr
noncomputable def c261S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c261t⟩
theorem c261tll_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tll.values = true := by
  decide +kernel
theorem c261tlr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tlr.values = true := by
  decide +kernel
theorem c261tl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196849) c261tll c261tlr (by decide +kernel) c261tll_closed c261tlr_closed
theorem c261trl_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trl.values = true := by
  decide +kernel
theorem c261trr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261trr.values = true := by
  decide +kernel
theorem c261tr_closed : every (GhostNGram.checkLocal c261M c261S 2) c261tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209102) c261trl c261trr (by decide +kernel) c261trl_closed c261trr_closed
theorem c261t_closed : every (GhostNGram.checkLocal c261M c261S 2) c261t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 200701) c261tl c261tr (by decide +kernel) c261tl_closed c261tr_closed
noncomputable def c261 : VerifiedNonhalting4 := ⟨c261M,
  GhostNGram.check_neverHalts c261M c261S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c261t_closed)⟩
noncomputable def c262M : Machine 4 := unpackMachine4 708743337
noncomputable def c262tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f7c3103c4c3d33c0ff000c0c30f0c300c
noncomputable def c262tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f08ccef338ffd33f7cfd0ff7ffd
noncomputable def c262t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 253) c262tl c262tr
noncomputable def c262S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c262t⟩
theorem c262tl_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tl.values = true := by
  decide +kernel
theorem c262tr_closed : every (GhostNGram.checkLocal c262M c262S 1) c262tr.values = true := by
  decide +kernel
theorem c262t_closed : every (GhostNGram.checkLocal c262M c262S 1) c262t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 253) c262tl c262tr (by decide +kernel) c262tl_closed c262tr_closed
noncomputable def c262 : VerifiedNonhalting4 := ⟨c262M,
  GhostNGram.check_neverHalts c262M c262S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c262t_closed)⟩
noncomputable def c263M : Machine 4 := unpackMachine4 708743357
noncomputable def c263tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0f4c31f0c40f1003300c00c0cf03fc0031
noncomputable def c263tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccc0ce333bccefff40c2f3f43fd3ff43c2
noncomputable def c263t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c263tl c263tr
noncomputable def c263S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c263t⟩
theorem c263tl_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tl.values = true := by
  decide +kernel
theorem c263tr_closed : every (GhostNGram.checkLocal c263M c263S 1) c263tr.values = true := by
  decide +kernel
theorem c263t_closed : every (GhostNGram.checkLocal c263M c263S 1) c263t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c263tl c263tr (by decide +kernel) c263tl_closed c263tr_closed
noncomputable def c263 : VerifiedNonhalting4 := ⟨c263M,
  GhostNGram.check_neverHalts c263M c263S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c263t_closed)⟩
noncomputable def c264M : Machine 4 := unpackMachine4 708743497
noncomputable def c264tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x30fd003c4f03dfc0f7c03c000c0f0300cfc3f031
noncomputable def c264tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3ccff0cecc0cc03c23c3f433fd03ff4f0ce
noncomputable def c264t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209149) c264tl c264tr
noncomputable def c264S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c264t⟩
theorem c264tl_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tl.values = true := by
  decide +kernel
theorem c264tr_closed : every (GhostNGram.checkLocal c264M c264S 2) c264tr.values = true := by
  decide +kernel
theorem c264t_closed : every (GhostNGram.checkLocal c264M c264S 2) c264t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209149) c264tl c264tr (by decide +kernel) c264tl_closed c264tr_closed
noncomputable def c264 : VerifiedNonhalting4 := ⟨c264M,
  GhostNGram.check_neverHalts c264M c264S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c264t_closed)⟩
noncomputable def c265M : Machine 4 := unpackMachine4 708743537
noncomputable def c265tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7c3103c4ff000c0cf0f3c303c
noncomputable def c265tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcccccef33bffdf3f43fd3ff43c2
noncomputable def c265t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c265tl c265tr
noncomputable def c265S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c265t⟩
theorem c265tl_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tl.values = true := by
  decide +kernel
theorem c265tr_closed : every (GhostNGram.checkLocal c265M c265S 1) c265tr.values = true := by
  decide +kernel
theorem c265t_closed : every (GhostNGram.checkLocal c265M c265S 1) c265t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c265tl c265tr (by decide +kernel) c265tl_closed c265tr_closed
noncomputable def c265 : VerifiedNonhalting4 := ⟨c265M,
  GhostNGram.check_neverHalts c265M c265S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c265t_closed)⟩
noncomputable def c266M : Machine 4 := unpackMachine4 708743557
noncomputable def c266tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xfc4ff133c7c3103c7cf10ff00fcc3f0ff000c0cf0c0f33fc
noncomputable def c266tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0ccc3ce333bcce3f38ffdfff7cfdf0f4cfd0ff43c2
noncomputable def c266t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c266tl c266tr
noncomputable def c266S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c266t⟩
theorem c266tl_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tl.values = true := by
  decide +kernel
theorem c266tr_closed : every (GhostNGram.checkLocal c266M c266S 1) c266tr.values = true := by
  decide +kernel
theorem c266t_closed : every (GhostNGram.checkLocal c266M c266S 1) c266t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c266tl c266tr (by decide +kernel) c266tl_closed c266tr_closed
noncomputable def c266 : VerifiedNonhalting4 := ⟨c266M,
  GhostNGram.check_neverHalts c266M c266S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c266t_closed)⟩
noncomputable def c267M : Machine 4 := unpackMachine4 4558343217
noncomputable def c267tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f1ffc3c3103c7cf000c0c3033c0ff0
noncomputable def c267tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffd0ff73fd3ff4cfdf0f40fdc3f7cfd
noncomputable def c267tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c267tll c267tlr
noncomputable def c267trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33ff08ccef33b3c2030b0c20f08fc2
noncomputable def c267trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0c3f30f3c3ff330ccf3333ccf00f
noncomputable def c267tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12339) c267trl c267trr
noncomputable def c267t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c267tl c267tr
noncomputable def c267S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c267t⟩
theorem c267tll_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tll.values = true := by
  decide +kernel
theorem c267tlr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tlr.values = true := by
  decide +kernel
theorem c267tl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c267tll c267tlr (by decide +kernel) c267tll_closed c267tlr_closed
theorem c267trl_closed : every (GhostNGram.checkLocal c267M c267S 1) c267trl.values = true := by
  decide +kernel
theorem c267trr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267trr.values = true := by
  decide +kernel
theorem c267tr_closed : every (GhostNGram.checkLocal c267M c267S 1) c267tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12339) c267trl c267trr (by decide +kernel) c267trl_closed c267trr_closed
theorem c267t_closed : every (GhostNGram.checkLocal c267M c267S 1) c267t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c267tl c267tr (by decide +kernel) c267tl_closed c267tr_closed
noncomputable def c267 : VerifiedNonhalting4 := ⟨c267M,
  GhostNGram.check_neverHalts c267M c267S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c267t_closed)⟩
noncomputable def c268M : Machine 4 := unpackMachine4 5838343217
noncomputable def c268tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x300f10c0f4f031fc0c400f1ccfc0f3f0000c030300cfc3f3f0
noncomputable def c268tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30ffd33ff4f3fdfcff40ffdfc3f433fd003f700fd3c3f733fd
noncomputable def c268tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258109) c268tll c268tlr
noncomputable def c268trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x330ce3c338c3c2f0f0830ceffff403c20fff73ffd3fff703c2
noncomputable def c268trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xc00ff003f3f333fccfff3333ccfcf33c00cc0f33c3ccc3f33
noncomputable def c268tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258254) c268trl c268trr
noncomputable def c268t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 249853) c268tl c268tr
noncomputable def c268S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c268t⟩
theorem c268tll_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tll.values = true := by
  decide +kernel
theorem c268tlr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tlr.values = true := by
  decide +kernel
theorem c268tl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258109) c268tll c268tlr (by decide +kernel) c268tll_closed c268tlr_closed
theorem c268trl_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trl.values = true := by
  decide +kernel
theorem c268trr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268trr.values = true := by
  decide +kernel
theorem c268tr_closed : every (GhostNGram.checkLocal c268M c268S 2) c268tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258254) c268trl c268trr (by decide +kernel) c268trl_closed c268trr_closed
theorem c268t_closed : every (GhostNGram.checkLocal c268M c268S 2) c268t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 249853) c268tl c268tr (by decide +kernel) c268tl_closed c268tr_closed
noncomputable def c268 : VerifiedNonhalting4 := ⟨c268M,
  GhostNGram.check_neverHalts c268M c268S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c268t_closed)⟩
noncomputable def c269M : Machine 4 := unpackMachine4 8398343217
noncomputable def c269tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3f40f130f7c3d33c0ff000c0c30f0c3c31
noncomputable def c269tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300f333bcce0ccfffdf3f43fd3ff43c2
noncomputable def c269t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c269tl c269tr
noncomputable def c269S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c269t⟩
theorem c269tl_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tl.values = true := by
  decide +kernel
theorem c269tr_closed : every (GhostNGram.checkLocal c269M c269S 1) c269tr.values = true := by
  decide +kernel
theorem c269t_closed : every (GhostNGram.checkLocal c269M c269S 1) c269t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c269tl c269tr (by decide +kernel) c269tl_closed c269tr_closed
noncomputable def c269 : VerifiedNonhalting4 := ⟨c269M,
  GhostNGram.check_neverHalts c269M c269S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c269t_closed)⟩
noncomputable def c270M : Machine 4 := unpackMachine4 10958343217
noncomputable def c270tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff1c3c7cf1fcc7ff0f0c40f1f3c3f3033c3c3000c0c303cc0ff0
noncomputable def c270tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c02c008c02fff73fd3ff4002f3f70fd33f7f3df0f4f3d03f43fd
noncomputable def c270tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c270tll c270tlr
noncomputable def c270trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3033ff38033f33bc0e3338fcec03bfc2003b3c2fc083c23f08c0e
noncomputable def c270trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x33cffc3f0cfcc3fc0f0c3cf0fc03ff33003f333f0cc3333cccc0f
noncomputable def c270tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c270trl c270trr
noncomputable def c270t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c270tl c270tr
noncomputable def c270S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c270t⟩
theorem c270tll_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tll.values = true := by
  decide +kernel
theorem c270tlr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tlr.values = true := by
  decide +kernel
theorem c270tl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c270tll c270tlr (by decide +kernel) c270tll_closed c270tlr_closed
theorem c270trl_closed : every (GhostNGram.checkLocal c270M c270S 1) c270trl.values = true := by
  decide +kernel
theorem c270trr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270trr.values = true := by
  decide +kernel
theorem c270tr_closed : every (GhostNGram.checkLocal c270M c270S 1) c270tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c270trl c270trr (by decide +kernel) c270trl_closed c270trr_closed
theorem c270t_closed : every (GhostNGram.checkLocal c270M c270S 1) c270t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c270tl c270tr (by decide +kernel) c270tl_closed c270tr_closed
noncomputable def c270 : VerifiedNonhalting4 := ⟨c270M,
  GhostNGram.check_neverHalts c270M c270S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c270t_closed)⟩
noncomputable def c271M : Machine 4 := unpackMachine4 14798343217
noncomputable def c271tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7ff0f0c7cf000c0c3033c0ff0
noncomputable def c271tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xcff7cfd0ff70fd30f7c3d03f4cfd
noncomputable def c271tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12529) c271tll c271tlr
noncomputable def c271tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cff03f3ccff330cfc333333bcce3f0bffd0f0b3c2ff0b333
noncomputable def c271t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c271tl c271tr
noncomputable def c271S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c271t⟩
theorem c271tll_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tll.values = true := by
  decide +kernel
theorem c271tlr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tlr.values = true := by
  decide +kernel
theorem c271tl_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12529) c271tll c271tlr (by decide +kernel) c271tll_closed c271tlr_closed
theorem c271tr_closed : every (GhostNGram.checkLocal c271M c271S 1) c271tr.values = true := by
  decide +kernel
theorem c271t_closed : every (GhostNGram.checkLocal c271M c271S 1) c271t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c271tl c271tr (by decide +kernel) c271tl_closed c271tr_closed
noncomputable def c271 : VerifiedNonhalting4 := ⟨c271M,
  GhostNGram.check_neverHalts c271M c271S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c271t_closed)⟩
noncomputable def c272M : Machine 4 := unpackMachine4 17358343217
noncomputable def c272tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc3c7c3103c4ff000c0cf0f3c3ff0
noncomputable def c272tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x330bffd300b3fd33f7cfd0ff4ffd
noncomputable def c272tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c272tll c272tlr
noncomputable def c272tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcff33f3cff03ffccc03f0cff333f338333ff083c2cf08fc23338f33
noncomputable def c272t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c272tl c272tr
noncomputable def c272S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c272t⟩
theorem c272tll_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tll.values = true := by
  decide +kernel
theorem c272tlr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tlr.values = true := by
  decide +kernel
theorem c272tl_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c272tll c272tlr (by decide +kernel) c272tll_closed c272tlr_closed
theorem c272tr_closed : every (GhostNGram.checkLocal c272M c272S 1) c272tr.values = true := by
  decide +kernel
theorem c272t_closed : every (GhostNGram.checkLocal c272M c272S 1) c272t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c272tl c272tr (by decide +kernel) c272tl_closed c272tr_closed
noncomputable def c272 : VerifiedNonhalting4 := ⟨c272M,
  GhostNGram.check_neverHalts c272M c272S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c272t_closed)⟩
noncomputable def c273M : Machine 4 := unpackMachine4 18638343217
noncomputable def c273tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x330fd3c0f7f03d0c3f7f031000c0f0300cfc000f1
noncomputable def c273tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf00ff303303cccf0ce0cff40ffd00f0bf0ce
noncomputable def c273t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c273tl c273tr
noncomputable def c273S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c273t⟩
theorem c273tl_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tl.values = true := by
  decide +kernel
theorem c273tr_closed : every (GhostNGram.checkLocal c273M c273S 2) c273tr.values = true := by
  decide +kernel
theorem c273t_closed : every (GhostNGram.checkLocal c273M c273S 2) c273t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c273tl c273tr (by decide +kernel) c273tl_closed c273tr_closed
noncomputable def c273 : VerifiedNonhalting4 := ⟨c273M,
  GhostNGram.check_neverHalts c273M c273S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c273t_closed)⟩
noncomputable def c274M : Machine 4 := unpackMachine4 21198343217
noncomputable def c274tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1f0f4ff000c0cf0f3c3c31
noncomputable def c274tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xc0ffcce0ccc3c20ff4ffdfff4cce
noncomputable def c274t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c274tl c274tr
noncomputable def c274S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c274t⟩
theorem c274tl_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tl.values = true := by
  decide +kernel
theorem c274tr_closed : every (GhostNGram.checkLocal c274M c274S 1) c274tr.values = true := by
  decide +kernel
theorem c274t_closed : every (GhostNGram.checkLocal c274M c274S 1) c274t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c274tl c274tr (by decide +kernel) c274tl_closed c274tr_closed
noncomputable def c274 : VerifiedNonhalting4 := ⟨c274M,
  GhostNGram.check_neverHalts c274M c274S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c274t_closed)⟩
noncomputable def c275M : Machine 4 := unpackMachine4 724743237
noncomputable def c275tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc40f1f3c7c313c33f0cfcc4ff00fc33f0c3c00300cc00f033c030c
noncomputable def c275tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333f3bfcef3383c233383ce3ff7cfd0ff7f3dffc7c3d33f7ffd
noncomputable def c275t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4081) c275tl c275tr
noncomputable def c275S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c275t⟩
theorem c275tl_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tl.values = true := by
  decide +kernel
theorem c275tr_closed : every (GhostNGram.checkLocal c275M c275S 1) c275tr.values = true := by
  decide +kernel
theorem c275t_closed : every (GhostNGram.checkLocal c275M c275S 1) c275t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4081) c275tl c275tr (by decide +kernel) c275tl_closed c275tr_closed
noncomputable def c275 : VerifiedNonhalting4 := ⟨c275M,
  GhostNGram.check_neverHalts c275M c275S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c275t_closed)⟩
noncomputable def c276M : Machine 4 := unpackMachine4 724743277
noncomputable def c276tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf0f4cfdfc33c3103c7ff00c33cf000c0cf03fc0f0c
noncomputable def c276tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3ccff33333bcce0ccf0c20f0bffd0ff4ffd030b3c2
noncomputable def c276t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c276tl c276tr
noncomputable def c276S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c276t⟩
theorem c276tl_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tl.values = true := by
  decide +kernel
theorem c276tr_closed : every (GhostNGram.checkLocal c276M c276S 1) c276tr.values = true := by
  decide +kernel
theorem c276t_closed : every (GhostNGram.checkLocal c276M c276S 1) c276t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c276tl c276tr (by decide +kernel) c276tl_closed c276tr_closed
noncomputable def c276 : VerifiedNonhalting4 := ⟨c276M,
  GhostNGram.check_neverHalts c276M c276S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c276t_closed)⟩
noncomputable def c277M : Machine 4 := unpackMachine4 724743297
noncomputable def c277tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcc33330c30c30030cc0c33c30c0c030f3f0fcfc033f0000c33030ccfc3300c
noncomputable def c277tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccff4f3fdfc3f7c0fd3c3f433fdfc0f700f1cc0f7f031fcc30f031003c4c0fd
noncomputable def c277tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62220) c277tll c277tlr
noncomputable def c277trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc33b30ce30f0803c2c0f0bc3c23fff43ffdcfff4cffd03ff70ffdf3ff7fffd
noncomputable def c277trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x303cfc0f3003ccff33ffccf00f30fccccf33f3ccc0f33fc338c033c3ccf3f33
noncomputable def c277tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c277trl c277trr
noncomputable def c277t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259069) c277tl c277tr
noncomputable def c277S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c277t⟩
theorem c277tll_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tll.values = true := by
  decide +kernel
theorem c277tlr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tlr.values = true := by
  decide +kernel
theorem c277tl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62220) c277tll c277tlr (by decide +kernel) c277tll_closed c277tlr_closed
theorem c277trl_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trl.values = true := by
  decide +kernel
theorem c277trr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277trr.values = true := by
  decide +kernel
theorem c277tr_closed : every (GhostNGram.checkLocal c277M c277S 2) c277tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c277trl c277trr (by decide +kernel) c277trl_closed c277trr_closed
theorem c277t_closed : every (GhostNGram.checkLocal c277M c277S 2) c277t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259069) c277tl c277tr (by decide +kernel) c277tl_closed c277tr_closed
noncomputable def c277 : VerifiedNonhalting4 := ⟨c277M,
  GhostNGram.check_neverHalts c277M c277S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c277t_closed)⟩
noncomputable def c278M : Machine 4 := unpackMachine4 724743337
noncomputable def c278tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf1f3c7c313c33f0cfcc4c0cf030ff000c0cf0003030c
noncomputable def c278tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0ccfcce0f08cce3f383fd3ff4cfdf0f7f3df3f7ffd
noncomputable def c278t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16369) c278tl c278tr
noncomputable def c278S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c278t⟩
theorem c278tl_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tl.values = true := by
  decide +kernel
theorem c278tr_closed : every (GhostNGram.checkLocal c278M c278S 1) c278tr.values = true := by
  decide +kernel
theorem c278t_closed : every (GhostNGram.checkLocal c278M c278S 1) c278t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16369) c278tl c278tr (by decide +kernel) c278tl_closed c278tr_closed
noncomputable def c278 : VerifiedNonhalting4 := ⟨c278M,
  GhostNGram.check_neverHalts c278M c278S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c278t_closed)⟩
noncomputable def c279M : Machine 4 := unpackMachine4 724743357
noncomputable def c279tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf7cf1ffc7f31f0c4f3103c40313c33f0c3fc00300cc0cf00c30c31
noncomputable def c279tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3333f3bfce33383c2033bccefff43fd3ff4cfdf0f7f3df3f40c2
noncomputable def c279t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3133) c279tl c279tr
noncomputable def c279S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c279t⟩
theorem c279tl_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tl.values = true := by
  decide +kernel
theorem c279tr_closed : every (GhostNGram.checkLocal c279M c279S 1) c279tr.values = true := by
  decide +kernel
theorem c279t_closed : every (GhostNGram.checkLocal c279M c279S 1) c279t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3133) c279tl c279tr (by decide +kernel) c279tl_closed c279tr_closed
noncomputable def c279 : VerifiedNonhalting4 := ⟨c279M,
  GhostNGram.check_neverHalts c279M c279S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c279t_closed)⟩
noncomputable def c280M : Machine 4 := unpackMachine4 724743377
noncomputable def c280tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30c0030c0cf030cf000c0c303cc0ff0
noncomputable def c280tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0f7ff130f40f1fc33c31fcc7cf1
noncomputable def c280tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3852) c280tll c280tlr
noncomputable def c280trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c23ff7ffd000bcfdfcf40fd33f43fd
noncomputable def c280trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccffce00cfcce303bc0e3338fce
noncomputable def c280tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c280trl c280trr
noncomputable def c280t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c280tl c280tr
noncomputable def c280S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c280t⟩
theorem c280tll_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tll.values = true := by
  decide +kernel
theorem c280tlr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tlr.values = true := by
  decide +kernel
theorem c280tl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3852) c280tll c280tlr (by decide +kernel) c280tll_closed c280tlr_closed
theorem c280trl_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trl.values = true := by
  decide +kernel
theorem c280trr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280trr.values = true := by
  decide +kernel
theorem c280tr_closed : every (GhostNGram.checkLocal c280M c280S 1) c280tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c280trl c280trr (by decide +kernel) c280trl_closed c280trr_closed
theorem c280t_closed : every (GhostNGram.checkLocal c280M c280S 1) c280t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c280tl c280tr (by decide +kernel) c280tl_closed c280tr_closed
noncomputable def c280 : VerifiedNonhalting4 := ⟨c280M,
  GhostNGram.check_neverHalts c280M c280S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c280t_closed)⟩
noncomputable def c281M : Machine 4 := unpackMachine4 724743437
noncomputable def c281tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3c4f3cfcf3c313fc3ff000c0cf0f3c033c
noncomputable def c281tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3330f08ccef338ffd33f7cfd0ff7ffd
noncomputable def c281t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c281tl c281tr
noncomputable def c281S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c281t⟩
theorem c281tl_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tl.values = true := by
  decide +kernel
theorem c281tr_closed : every (GhostNGram.checkLocal c281M c281S 1) c281tr.values = true := by
  decide +kernel
theorem c281t_closed : every (GhostNGram.checkLocal c281M c281S 1) c281t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c281tl c281tr (by decide +kernel) c281tl_closed c281tr_closed
noncomputable def c281 : VerifiedNonhalting4 := ⟨c281M,
  GhostNGram.check_neverHalts c281M c281S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c281t_closed)⟩
noncomputable def c282M : Machine 4 := unpackMachine4 724743457
noncomputable def c282tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc7ff133c7f3103c7cf1fcf033c3cf0cf000c03303fc3c31
noncomputable def c282tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0ccc3ce333bcce3f38ffdfff7cfdfcf4cfd0ff43c2
noncomputable def c282t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c282tl c282tr
noncomputable def c282S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c282t⟩
theorem c282tl_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tl.values = true := by
  decide +kernel
theorem c282tr_closed : every (GhostNGram.checkLocal c282M c282S 1) c282tr.values = true := by
  decide +kernel
theorem c282t_closed : every (GhostNGram.checkLocal c282M c282S 1) c282t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c282tl c282tr (by decide +kernel) c282tl_closed c282tr_closed
noncomputable def c282 : VerifiedNonhalting4 := ⟨c282M,
  GhostNGram.check_neverHalts c282M c282S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c282t_closed)⟩
noncomputable def c283M : Machine 4 := unpackMachine4 724743497
noncomputable def c283tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f7f33cfc0c400f1fc0f0333c000c3f0300cfc0f33c
noncomputable def c283tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc3cff03303cccf0f300f08f0cefc3f433fd03ff7f0ce
noncomputable def c283t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61693) c283tl c283tr
noncomputable def c283S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 4 3 2 0xfcf0c0), c283t⟩
theorem c283tl_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tl.values = true := by
  decide +kernel
theorem c283tr_closed : every (GhostNGram.checkLocal c283M c283S 2) c283tr.values = true := by
  decide +kernel
theorem c283t_closed : every (GhostNGram.checkLocal c283M c283S 2) c283t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61693) c283tl c283tr (by decide +kernel) c283tl_closed c283tr_closed
noncomputable def c283 : VerifiedNonhalting4 := ⟨c283M,
  GhostNGram.check_neverHalts c283M c283S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c283t_closed)⟩
noncomputable def c284M : Machine 4 := unpackMachine4 724743537
noncomputable def c284tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcc7ffcf0c43fc33f3cfc3ff3f3c0cf0f3c0fc003003c0cf03fc00fc
noncomputable def c284tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcccfceff38ccefff43c2f3383fd33f7cfdf0f7cf10fc7ff1fcf4ffd
noncomputable def c284t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c284tl c284tr
noncomputable def c284S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c284t⟩
theorem c284tl_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tl.values = true := by
  decide +kernel
theorem c284tr_closed : every (GhostNGram.checkLocal c284M c284S 1) c284tr.values = true := by
  decide +kernel
theorem c284t_closed : every (GhostNGram.checkLocal c284M c284S 1) c284t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c284tl c284tr (by decide +kernel) c284tl_closed c284tr_closed
noncomputable def c284 : VerifiedNonhalting4 := ⟨c284M,
  GhostNGram.check_neverHalts c284M c284S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c284t_closed)⟩
noncomputable def c285M : Machine 4 := unpackMachine4 724743557
noncomputable def c285tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xc3df0f7cf1fcc40f1ffc4f3cfcf0ff000c0cf00cf3c31
noncomputable def c285tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0ccfcce0f08cce3f383fd3ff4cfdfcf40fdf3f7ffd
noncomputable def c285t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3901) c285tl c285tr
noncomputable def c285S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c285t⟩
theorem c285tl_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tl.values = true := by
  decide +kernel
theorem c285tr_closed : every (GhostNGram.checkLocal c285M c285S 1) c285tr.values = true := by
  decide +kernel
theorem c285t_closed : every (GhostNGram.checkLocal c285M c285S 1) c285t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3901) c285tl c285tr (by decide +kernel) c285tl_closed c285tr_closed
noncomputable def c285 : VerifiedNonhalting4 := ⟨c285M,
  GhostNGram.check_neverHalts c285M c285S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c285t_closed)⟩
noncomputable def c286M : Machine 4 := unpackMachine4 724743577
noncomputable def c286tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ff1f0f40f1f0c7f31f3c433c3cf0cf000c03303fc3f3c
noncomputable def c286tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0ccfcce0338cce3f3bffd03083fd33f7cfd3ff43c2
noncomputable def c286t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c286tl c286tr
noncomputable def c286S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c286t⟩
theorem c286tl_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tl.values = true := by
  decide +kernel
theorem c286tr_closed : every (GhostNGram.checkLocal c286M c286S 1) c286tr.values = true := by
  decide +kernel
theorem c286t_closed : every (GhostNGram.checkLocal c286M c286S 1) c286t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c286tl c286tr (by decide +kernel) c286tl_closed c286tr_closed
noncomputable def c286 : VerifiedNonhalting4 := ⟨c286M,
  GhostNGram.check_neverHalts c286M c286S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c286t_closed)⟩
noncomputable def c287M : Machine 4 := unpackMachine4 727943217
noncomputable def c287tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xcf4f3dffc7cf13fc7c3d03c4331fcc4ff000c0cf0f0c4cf1
noncomputable def c287tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fce0ccc3ce333bcce3f3bffd03083fd33f7cfd3ff43c2
noncomputable def c287t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16189) c287tl c287tr
noncomputable def c287S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c287t⟩
theorem c287tl_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tl.values = true := by
  decide +kernel
theorem c287tr_closed : every (GhostNGram.checkLocal c287M c287S 1) c287tr.values = true := by
  decide +kernel
theorem c287t_closed : every (GhostNGram.checkLocal c287M c287S 1) c287t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16189) c287tl c287tr (by decide +kernel) c287tl_closed c287tr_closed
noncomputable def c287 : VerifiedNonhalting4 := ⟨c287M,
  GhostNGram.check_neverHalts c287M c287S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c287t_closed)⟩
noncomputable def c288M : Machine 4 := unpackMachine4 731143217
noncomputable def c288tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c7c31fcc4cf000c0c303cc0ff0
noncomputable def c288tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3f40fd33f4f3dffc4c3df0f7f3d
noncomputable def c288tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c288tll c288tlr
noncomputable def c288tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xccffce00cfccefc38cce3f3830e303bc0e0f08ffdfff40020038f0e
noncomputable def c288t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c288tl c288tr
noncomputable def c288S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c288t⟩
theorem c288tll_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tll.values = true := by
  decide +kernel
theorem c288tlr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tlr.values = true := by
  decide +kernel
theorem c288tl_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c288tll c288tlr (by decide +kernel) c288tll_closed c288tlr_closed
theorem c288tr_closed : every (GhostNGram.checkLocal c288M c288S 1) c288tr.values = true := by
  decide +kernel
theorem c288t_closed : every (GhostNGram.checkLocal c288M c288S 1) c288t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c288tl c288tr (by decide +kernel) c288tl_closed c288tr_closed
noncomputable def c288 : VerifiedNonhalting4 := ⟨c288M,
  GhostNGram.check_neverHalts c288M c288S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c288t_closed)⟩
noncomputable def c289M : Machine 4 := unpackMachine4 740743297
noncomputable def c289tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc0f7f031003c7303d3c033f00c000c330300cfc0f031
noncomputable def c289tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cccf0fefc3fbc03300f0830fe3c3f433fd03ff730fe
noncomputable def c289t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246013) c289tl c289tr
noncomputable def c289S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c289t⟩
theorem c289tl_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tl.values = true := by
  decide +kernel
theorem c289tr_closed : every (GhostNGram.checkLocal c289M c289S 2) c289tr.values = true := by
  decide +kernel
theorem c289t_closed : every (GhostNGram.checkLocal c289M c289S 2) c289t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246013) c289tl c289tr (by decide +kernel) c289tl_closed c289tr_closed
noncomputable def c289 : VerifiedNonhalting4 := ⟨c289M,
  GhostNGram.check_neverHalts c289M c289S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c289t_closed)⟩
noncomputable def c290M : Machine 4 := unpackMachine4 740743337
noncomputable def c290tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3df033c3103c400c00c0cf03fc0c0c
noncomputable def c290tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccccfef3fbffdf3f43fd3ff43c2
noncomputable def c290t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c290tl c290tr
noncomputable def c290S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c290t⟩
theorem c290tl_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tl.values = true := by
  decide +kernel
theorem c290tr_closed : every (GhostNGram.checkLocal c290M c290S 1) c290tr.values = true := by
  decide +kernel
theorem c290t_closed : every (GhostNGram.checkLocal c290M c290S 1) c290t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c290tl c290tr (by decide +kernel) c290tl_closed c290tr_closed
noncomputable def c290 : VerifiedNonhalting4 := ⟨c290M,
  GhostNGram.check_neverHalts c290M c290S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c290t_closed)⟩
noncomputable def c291M : Machine 4 := unpackMachine4 740743497
noncomputable def c291tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfdf0c40f1f0f4ff000c3c3033c3c3c
noncomputable def c291tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xccfcfef0cc3c20ff4ffdfff4cfe
noncomputable def c291t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c291tl c291tr
noncomputable def c291S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c291t⟩
theorem c291tl_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tl.values = true := by
  decide +kernel
theorem c291tr_closed : every (GhostNGram.checkLocal c291M c291S 1) c291tr.values = true := by
  decide +kernel
theorem c291t_closed : every (GhostNGram.checkLocal c291M c291S 1) c291t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c291tl c291tr (by decide +kernel) c291tl_closed c291tr_closed
noncomputable def c291 : VerifiedNonhalting4 := ⟨c291M,
  GhostNGram.check_neverHalts c291M c291S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c291t_closed)⟩
noncomputable def c292M : Machine 4 := unpackMachine4 740743537
noncomputable def c292tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ffcf0c7cfc0ff0ffc3fc3c3c00c0cf00fc0cfc
noncomputable def c292tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe0ccfffd0f08cfef3f43fd0fc7c3d33f4ffd
noncomputable def c292t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 241) c292tl c292tr
noncomputable def c292S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c292t⟩
theorem c292tl_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tl.values = true := by
  decide +kernel
theorem c292tr_closed : every (GhostNGram.checkLocal c292M c292S 1) c292tr.values = true := by
  decide +kernel
theorem c292t_closed : every (GhostNGram.checkLocal c292M c292S 1) c292t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 241) c292tl c292tr (by decide +kernel) c292tl_closed c292tr_closed
noncomputable def c292 : VerifiedNonhalting4 := ⟨c292M,
  GhostNGram.check_neverHalts c292M c292S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c292t_closed)⟩
noncomputable def c293M : Machine 4 := unpackMachine4 5867143217
noncomputable def c293tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcff40ffdfc0f7c0fd3c3f7f031003c433f0000c330303c0c7303d
noncomputable def c293tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf00ffc03ff0fef00cc0f330c3fb30fe00f08f03efc0f8f0fe
noncomputable def c293t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258050) c293tl c293tr
noncomputable def c293S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c293t⟩
theorem c293tl_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tl.values = true := by
  decide +kernel
theorem c293tr_closed : every (GhostNGram.checkLocal c293M c293S 2) c293tr.values = true := by
  decide +kernel
theorem c293t_closed : every (GhostNGram.checkLocal c293M c293S 2) c293t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258050) c293tl c293tr (by decide +kernel) c293tl_closed c293tr_closed
noncomputable def c293 : VerifiedNonhalting4 := ⟨c293M,
  GhostNGram.check_neverHalts c293M c293S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c293t_closed)⟩
noncomputable def c294M : Machine 4 := unpackMachine4 18667143217
noncomputable def c294tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd3fc3c3100c3c3033c00f1
noncomputable def c294tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0ffc330cccc3ff0f8cfefff7c020f0bcfe
noncomputable def c294t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c294tl c294tr
noncomputable def c294S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c294t⟩
theorem c294tl_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tl.values = true := by
  decide +kernel
theorem c294tr_closed : every (GhostNGram.checkLocal c294M c294S 1) c294tr.values = true := by
  decide +kernel
theorem c294t_closed : every (GhostNGram.checkLocal c294M c294S 1) c294t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c294tl c294tr (by decide +kernel) c294tl_closed c294tr_closed
noncomputable def c294 : VerifiedNonhalting4 := ⟨c294M,
  GhostNGram.check_neverHalts c294M c294S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c294t_closed)⟩
noncomputable def c295M : Machine 4 := unpackMachine4 4590343217
noncomputable def c295tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd3fc3c3100c3c3033c00f1
noncomputable def c295tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0f30cfc330ccccfefff70020f0bcfe
noncomputable def c295t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c295tl c295tr
noncomputable def c295S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c295t⟩
theorem c295tl_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tl.values = true := by
  decide +kernel
theorem c295tr_closed : every (GhostNGram.checkLocal c295M c295S 1) c295tr.values = true := by
  decide +kernel
theorem c295t_closed : every (GhostNGram.checkLocal c295M c295S 1) c295t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c295tl c295tr (by decide +kernel) c295tl_closed c295tr_closed
noncomputable def c295 : VerifiedNonhalting4 := ⟨c295M,
  GhostNGram.check_neverHalts c295M c295S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c295t_closed)⟩
noncomputable def c296M : Machine 4 := unpackMachine4 5870343217
noncomputable def c296tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3f7303dfc0f7c0fd3c0c7f031000c330300cfc000f1
noncomputable def c296tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03fc03303cccf00fcc3f8f0fe03ff403c20c3fbf0fe
noncomputable def c296t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13309) c296tl c296tr
noncomputable def c296S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 6 3 2 0xfcfcc3f00), c296t⟩
theorem c296tl_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tl.values = true := by
  decide +kernel
theorem c296tr_closed : every (GhostNGram.checkLocal c296M c296S 2) c296tr.values = true := by
  decide +kernel
theorem c296t_closed : every (GhostNGram.checkLocal c296M c296S 2) c296t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13309) c296tl c296tr (by decide +kernel) c296tl_closed c296tr_closed
noncomputable def c296 : VerifiedNonhalting4 := ⟨c296M,
  GhostNGram.check_neverHalts c296M c296S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c296t_closed)⟩
noncomputable def c297M : Machine 4 := unpackMachine4 10990343217
noncomputable def c297tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xff7c3d33f7cfd3fc3c3100c3c3033c00f1
noncomputable def c297tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ff3fbc330ccfc3efff43c230f8cfe
noncomputable def c297t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c297tl c297tr
noncomputable def c297S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c297t⟩
theorem c297tl_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tl.values = true := by
  decide +kernel
theorem c297tr_closed : every (GhostNGram.checkLocal c297M c297S 1) c297tr.values = true := by
  decide +kernel
theorem c297t_closed : every (GhostNGram.checkLocal c297M c297S 1) c297t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c297tl c297tr (by decide +kernel) c297tl_closed c297tr_closed
noncomputable def c297 : VerifiedNonhalting4 := ⟨c297M,
  GhostNGram.check_neverHalts c297M c297S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c297t_closed)⟩
noncomputable def c298M : Machine 4 := unpackMachine4 14830343217
noncomputable def c298tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33f40f1f0f4ff000c3c3033c3c31
noncomputable def c298tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffcfe0ccc3c20ff4ffdfff4cfe
noncomputable def c298t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c298tl c298tr
noncomputable def c298S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c298t⟩
theorem c298tl_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tl.values = true := by
  decide +kernel
theorem c298tr_closed : every (GhostNGram.checkLocal c298M c298S 1) c298tr.values = true := by
  decide +kernel
theorem c298t_closed : every (GhostNGram.checkLocal c298M c298S 1) c298t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c298tl c298tr (by decide +kernel) c298tl_closed c298tr_closed
noncomputable def c298 : VerifiedNonhalting4 := ⟨c298M,
  GhostNGram.check_neverHalts c298M c298S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c298t_closed)⟩
noncomputable def c299M : Machine 4 := unpackMachine4 17390343217
noncomputable def c299tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fdf0f4cfdf3f7c3100c0cf03fc00f1
noncomputable def c299tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0fc33330fccfefff7c020f0bcfe
noncomputable def c299t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c299tl c299tr
noncomputable def c299S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c299t⟩
theorem c299tl_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tl.values = true := by
  decide +kernel
theorem c299tr_closed : every (GhostNGram.checkLocal c299M c299S 1) c299tr.values = true := by
  decide +kernel
theorem c299t_closed : every (GhostNGram.checkLocal c299M c299S 1) c299t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c299tl c299tr (by decide +kernel) c299tl_closed c299tr_closed
noncomputable def c299 : VerifiedNonhalting4 := ⟨c299M,
  GhostNGram.check_neverHalts c299M c299S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c299t_closed)⟩
noncomputable def c300M : Machine 4 := unpackMachine4 18670343217
noncomputable def c300tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03c7c3d33f4ff000c3c3033c3c31
noncomputable def c300tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf0ffc330ccccfe3ff7ffd0f0bcfe
noncomputable def c300t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c300tl c300tr
noncomputable def c300S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c300t⟩
theorem c300tl_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tl.values = true := by
  decide +kernel
theorem c300tr_closed : every (GhostNGram.checkLocal c300M c300S 1) c300tr.values = true := by
  decide +kernel
theorem c300t_closed : every (GhostNGram.checkLocal c300M c300S 1) c300t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c300tl c300tr (by decide +kernel) c300tl_closed c300tr_closed
noncomputable def c300 : VerifiedNonhalting4 := ⟨c300M,
  GhostNGram.check_neverHalts c300M c300S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c300t_closed)⟩
noncomputable def c301M : Machine 4 := unpackMachine4 756743237
noncomputable def c301tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x333cc3cf30c0ccf033033cc3cfc3f3f0000c033f0ccfc3000c
noncomputable def c301tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfcff433fdccff4f3fdfc0f4f0fdfc0c400f1c03c7f0fd
noncomputable def c301tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 259020) c301tll c301tlr
noncomputable def c301trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30f0bfffd00f0b03c20fff73ffdc3ff4cffdf3ff4fffd
noncomputable def c301trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xffccc3f33cfcccff33c3ccccf333c3fbf0fe03ccfcf33
noncomputable def c301tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c301trl c301trr
noncomputable def c301t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4093) c301tl c301tr
noncomputable def c301S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c301t⟩
theorem c301tll_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tll.values = true := by
  decide +kernel
theorem c301tlr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tlr.values = true := by
  decide +kernel
theorem c301tl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 259020) c301tll c301tlr (by decide +kernel) c301tll_closed c301tlr_closed
theorem c301trl_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trl.values = true := by
  decide +kernel
theorem c301trr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301trr.values = true := by
  decide +kernel
theorem c301tr_closed : every (GhostNGram.checkLocal c301M c301S 2) c301tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c301trl c301trr (by decide +kernel) c301trl_closed c301trr_closed
theorem c301t_closed : every (GhostNGram.checkLocal c301M c301S 2) c301t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4093) c301tl c301tr (by decide +kernel) c301tl_closed c301tr_closed
noncomputable def c301 : VerifiedNonhalting4 := ⟨c301M,
  GhostNGram.check_neverHalts c301M c301S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c301t_closed)⟩
noncomputable def c302M : Machine 4 := unpackMachine4 756743257
noncomputable def c302tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf3ccfcf3033cc30f33c3ccccf33f3f000f3333f0000c033f03cfc303cc
noncomputable def c302tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3f0fd0cff7c0fdc03f4c0fd3c3f7303dfc0f700f1fc0c400f10c0f400fd
noncomputable def c302tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61489) c302tll c302tlr
noncomputable def c302trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x303c230f0bfffdcfff4fffd00f08cffdf3ff40ffd3cff7f3fdc3ff43ffd
noncomputable def c302trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3fccfff33f3ccc3f33cfccc0f33c3cccf0fe0c3fb30fefc3f8cf33
noncomputable def c302tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246722) c302trl c302trr
noncomputable def c302t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209917) c302tl c302tr
noncomputable def c302S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c302t⟩
theorem c302tll_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tll.values = true := by
  decide +kernel
theorem c302tlr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tlr.values = true := by
  decide +kernel
theorem c302tl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61489) c302tll c302tlr (by decide +kernel) c302tll_closed c302tlr_closed
theorem c302trl_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trl.values = true := by
  decide +kernel
theorem c302trr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302trr.values = true := by
  decide +kernel
theorem c302tr_closed : every (GhostNGram.checkLocal c302M c302S 2) c302tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246722) c302trl c302trr (by decide +kernel) c302trl_closed c302trr_closed
theorem c302t_closed : every (GhostNGram.checkLocal c302M c302S 2) c302t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209917) c302tl c302tr (by decide +kernel) c302tl_closed c302tr_closed
noncomputable def c302 : VerifiedNonhalting4 := ⟨c302M,
  GhostNGram.check_neverHalts c302M c302S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c302t_closed)⟩
noncomputable def c303M : Machine 4 := unpackMachine4 756743277
noncomputable def c303tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc7c3dff33c3103c7ff00f303f000c0cf03fc0fcc
noncomputable def c303tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcff833333fbcfe0ff83c203f8ffdf3f43fdfff70fe
noncomputable def c303t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c303tl c303tr
noncomputable def c303S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c303t⟩
theorem c303tl_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tl.values = true := by
  decide +kernel
theorem c303tr_closed : every (GhostNGram.checkLocal c303M c303S 1) c303tr.values = true := by
  decide +kernel
theorem c303t_closed : every (GhostNGram.checkLocal c303M c303S 1) c303t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c303tl c303tr (by decide +kernel) c303tl_closed c303tr_closed
noncomputable def c303 : VerifiedNonhalting4 := ⟨c303M,
  GhostNGram.check_neverHalts c303M c303S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c303t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part192
