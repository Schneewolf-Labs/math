import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part169
noncomputable def c990M : Machine 4 := unpackMachine4 4427437217
noncomputable def c990tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3c030f0cc3c33330000c33030cf0c33f30
noncomputable def c990tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf34c0cd333373ff00cfc333f00ffc000f1
noncomputable def c990tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212208) c990tll c990tlr
noncomputable def c990tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x303c0f030fc0c0c030f03800030cc0ccf3230cc80f32330c80fcd33f34c03200cc8300e
noncomputable def c990t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c990tl c990tr
noncomputable def c990S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c990t⟩
theorem c990tll_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tll.values = true := by
  decide +kernel
theorem c990tlr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tlr.values = true := by
  decide +kernel
theorem c990tl_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212208) c990tll c990tlr (by decide +kernel) c990tll_closed c990tlr_closed
theorem c990tr_closed : every (GhostNGram.checkLocal c990M c990S 2) c990tr.values = true := by
  decide +kernel
theorem c990t_closed : every (GhostNGram.checkLocal c990M c990S 2) c990t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c990tl c990tr (by decide +kernel) c990tl_closed c990tr_closed
noncomputable def c990 : VerifiedNonhalting4 := ⟨c990M,
  GhostNGram.check_neverHalts c990M c990S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c990t_closed)⟩
noncomputable def c991M : Machine 4 := unpackMachine4 8267437217
noncomputable def c991tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1303373cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c991tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f030303c300e0f0383303330c8c33230f34cfcd300c8cf32
noncomputable def c991t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c991tl c991tr
noncomputable def c991S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c991t⟩
theorem c991tl_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tl.values = true := by
  decide +kernel
theorem c991tr_closed : every (GhostNGram.checkLocal c991M c991S 2) c991tr.values = true := by
  decide +kernel
theorem c991t_closed : every (GhostNGram.checkLocal c991M c991S 2) c991t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c991tl c991tr (by decide +kernel) c991tl_closed c991tr_closed
noncomputable def c991 : VerifiedNonhalting4 := ⟨c991M,
  GhostNGram.check_neverHalts c991M c991S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c991t_closed)⟩
noncomputable def c992M : Machine 4 := unpackMachine4 9547437217
noncomputable def c992tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc3c0f330cfcc0ff30cf0c0fc30000c330303c0c33330
noncomputable def c992tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x303340031030c400f13cfc33ff0cf3c0fcf0ccfc0fff0
noncomputable def c992tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61680) c992tll c992tlr
noncomputable def c992trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf0c8c0320c0c8cc320cf34cfcd333343ccd30f343fcd
noncomputable def c992trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c3f030303c030f0c0383c0e0ccc8cf320fcc83303
noncomputable def c992tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49970) c992trl c992trr
noncomputable def c992t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12493) c992tl c992tr
noncomputable def c992S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c992t⟩
theorem c992tll_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tll.values = true := by
  decide +kernel
theorem c992tlr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tlr.values = true := by
  decide +kernel
theorem c992tl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61680) c992tll c992tlr (by decide +kernel) c992tll_closed c992tlr_closed
theorem c992trl_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trl.values = true := by
  decide +kernel
theorem c992trr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992trr.values = true := by
  decide +kernel
theorem c992tr_closed : every (GhostNGram.checkLocal c992M c992S 2) c992tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49970) c992trl c992trr (by decide +kernel) c992trl_closed c992trr_closed
theorem c992t_closed : every (GhostNGram.checkLocal c992M c992S 2) c992t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12493) c992tl c992tr (by decide +kernel) c992tl_closed c992tr_closed
noncomputable def c992 : VerifiedNonhalting4 := ⟨c992M,
  GhostNGram.check_neverHalts c992M c992S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c992t_closed)⟩
noncomputable def c993M : Machine 4 := unpackMachine4 10827437217
noncomputable def c993tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcccd00334c0cdcffc33cf0ccfc000f1cfcc33c30cccc33030000c030300f0c330f0
noncomputable def c993tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc0c0c0f00c0c00030300c33030c038c33233cc8c03233f340032330c83c0e
noncomputable def c993t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50125) c993tl c993tr
noncomputable def c993S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c993t⟩
theorem c993tl_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tl.values = true := by
  decide +kernel
theorem c993tr_closed : every (GhostNGram.checkLocal c993M c993S 2) c993tr.values = true := by
  decide +kernel
theorem c993t_closed : every (GhostNGram.checkLocal c993M c993S 2) c993t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50125) c993tl c993tr (by decide +kernel) c993tl_closed c993tr_closed
noncomputable def c993 : VerifiedNonhalting4 := ⟨c993M,
  GhostNGram.check_neverHalts c993M c993S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c993t_closed)⟩
noncomputable def c994M : Machine 4 := unpackMachine4 21067437217
noncomputable def c994tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x116ab5d36b845ab374dae116aba6d6b845aad6b5ae116acdad6b845aa374dae116a80036b845aa01b5ae00003a0b18000000000600a8380001800001082c60116a8dad6b8
noncomputable def c994tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8b3a6d7552a2c374dd54a8b35ad7552a2c01b5d54a8b0dad7552a2d36b5d5400000032810001058ca0516acdae9c045aa36ba70116ab5ae9c045aae9ba700054000371d
noncomputable def c994tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1196819933632) c994tll c994tlr
noncomputable def c994trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0xa8b35aeac22a2d36bab08a8b006eac201513742cb80543a10b2e2a2c36bab08002c20b40e01503742cb8002800040e2a2d374dd540540000382000ae82d03805435d0b2e
noncomputable def c994trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 12 0x15136ba16c0543a6e85b000b374208c0540dae85b0150d6ba16c0003a10597000a01ba08ca8b4dd0ac22a2c3742b08a8b35d0ac20000374165c002b5d0823
noncomputable def c994tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724568566466) c994trl c994trr
noncomputable def c994t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 724563736405) c994tl c994tr
noncomputable def c994S : GhostNGram.Certificate 4 := ⟨(unpackWindows 21 3 5 0x4dd36ba6374dd084dd06ba03741d374dae6b5c36b80373a6d9b5ad6b46d6806d8416e82c0018000), (unpackWindows 4 3 5 0x2a2c02a00028000), c994t⟩
theorem c994tll_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tll.values = true := by
  decide +kernel
theorem c994tlr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tlr.values = true := by
  decide +kernel
theorem c994tl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1196819933632) c994tll c994tlr (by decide +kernel) c994tll_closed c994tlr_closed
theorem c994trl_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trl.values = true := by
  decide +kernel
theorem c994trr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994trr.values = true := by
  decide +kernel
theorem c994tr_closed : every (GhostNGram.checkLocal c994M c994S 2) c994tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724568566466) c994trl c994trr (by decide +kernel) c994trl_closed c994trr_closed
theorem c994t_closed : every (GhostNGram.checkLocal c994M c994S 2) c994t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 724563736405) c994tl c994tr (by decide +kernel) c994tl_closed c994tr_closed
noncomputable def c994 : VerifiedNonhalting4 := ⟨c994M,
  GhostNGram.check_neverHalts c994M c994S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c994t_closed)⟩
noncomputable def c995M : Machine 4 := unpackMachine4 22347437217
noncomputable def c995tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf1303373cf0ccfc33ff0cccc33f30000c33030cf0c330f0
noncomputable def c995tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f03030fc300e0f0383303330c8c33230f34cfcd300c8cf32
noncomputable def c995t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 52429) c995tl c995tr
noncomputable def c995S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 2 0xfcfcc3f0cc00), (unpackWindows 3 3 2 0x3300), c995t⟩
theorem c995tl_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tl.values = true := by
  decide +kernel
theorem c995tr_closed : every (GhostNGram.checkLocal c995M c995S 2) c995tr.values = true := by
  decide +kernel
theorem c995t_closed : every (GhostNGram.checkLocal c995M c995S 2) c995t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 52429) c995tl c995tr (by decide +kernel) c995tl_closed c995tr_closed
noncomputable def c995 : VerifiedNonhalting4 := ⟨c995M,
  GhostNGram.check_neverHalts c995M c995S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c995t_closed)⟩
noncomputable def c996M : Machine 4 := unpackMachine4 1995437217
noncomputable def c996tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcf370cd0f373f1c3c43f10337ff00fc0ff033c003030c00f0f3c00f1
noncomputable def c996tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xcc3cf330c3c333cf38fcecccccce033b0cec038032c0c800e30383ce
noncomputable def c996t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4045) c996tl c996tr
noncomputable def c996S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c996t⟩
theorem c996tl_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tl.values = true := by
  decide +kernel
theorem c996tr_closed : every (GhostNGram.checkLocal c996M c996S 1) c996tr.values = true := by
  decide +kernel
theorem c996t_closed : every (GhostNGram.checkLocal c996M c996S 1) c996t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4045) c996tl c996tr (by decide +kernel) c996tl_closed c996tr_closed
noncomputable def c996 : VerifiedNonhalting4 := ⟨c996M,
  GhostNGram.check_neverHalts c996M c996S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c996t_closed)⟩
noncomputable def c997M : Machine 4 := unpackMachine4 3275437217
noncomputable def c997tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x32cf34fcdc3343f103343cd03c4ff0ffc0cf000c0c30f3c30f1
noncomputable def c997tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xc3f30fccccfce0cccf330f3b0ce3338c0e003b00e033b3ce
noncomputable def c997t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c997tl c997tr
noncomputable def c997S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0x3c0), c997t⟩
theorem c997tl_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tl.values = true := by
  decide +kernel
theorem c997tr_closed : every (GhostNGram.checkLocal c997M c997S 1) c997tr.values = true := by
  decide +kernel
theorem c997t_closed : every (GhostNGram.checkLocal c997M c997S 1) c997t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c997tl c997tr (by decide +kernel) c997tl_closed c997tr_closed
noncomputable def c997 : VerifiedNonhalting4 := ⟨c997M,
  GhostNGram.check_neverHalts c997M c997S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c997t_closed)⟩
noncomputable def c998M : Machine 4 := unpackMachine4 8395437217
noncomputable def c998tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3ffc000f1ccfc0f3f0cffc33f303c3c00c30000c33030cf0c0fcf0
noncomputable def c998tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xfccc0f0f0c0383c0e0ccccc032330c8cfcd3333433cd0ff34cf32
noncomputable def c998t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49357) c998tl c998tr
noncomputable def c998S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fcc00), (unpackWindows 3 3 2 0x3300), c998t⟩
theorem c998tl_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tl.values = true := by
  decide +kernel
theorem c998tr_closed : every (GhostNGram.checkLocal c998M c998S 2) c998tr.values = true := by
  decide +kernel
theorem c998t_closed : every (GhostNGram.checkLocal c998M c998S 2) c998t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49357) c998tl c998tr (by decide +kernel) c998tl_closed c998tr_closed
noncomputable def c998 : VerifiedNonhalting4 := ⟨c998M,
  GhostNGram.check_neverHalts c998M c998S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c998t_closed)⟩
noncomputable def c999M : Machine 4 := unpackMachine4 9675437217
noncomputable def c999t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf0f0c0383333300c833cd0ff343f32003c4fff0030c4f0f0000c330303cfc0c0cd
noncomputable def c999S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 3 3 2 0x3300), c999t⟩
theorem c999t_closed : every (GhostNGram.checkLocal c999M c999S 2) c999t.values = true := by
  decide +kernel
noncomputable def c999 : VerifiedNonhalting4 := ⟨c999M,
  GhostNGram.check_neverHalts c999M c999S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c999t_closed)⟩
noncomputable def c1000M : Machine 4 := unpackMachine4 10955437217
noncomputable def c1000tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf130334fcf00cfc03ff00c3c0f0f0000c330300fcc03cf0
noncomputable def c1000tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3c3c03330cccc0f33300c80c3200f3433cd03f34300e
noncomputable def c1000t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3277) c1000tl c1000tr
noncomputable def c1000S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3f00), (unpackWindows 3 3 2 0x3300), c1000t⟩
theorem c1000tl_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tl.values = true := by
  decide +kernel
theorem c1000tr_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000tr.values = true := by
  decide +kernel
theorem c1000t_closed : every (GhostNGram.checkLocal c1000M c1000S 2) c1000t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3277) c1000tl c1000tr (by decide +kernel) c1000tl_closed c1000tr_closed
noncomputable def c1000 : VerifiedNonhalting4 := ⟨c1000M,
  GhostNGram.check_neverHalts c1000M c1000S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1000t_closed)⟩
noncomputable def c1001M : Machine 4 := unpackMachine4 16075437217
noncomputable def c1001tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcf1ffc00f1c3c7cf000c0c3033c0ff0
noncomputable def c1001tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x32cf34fcdff370cd3fc7ff103343cd
noncomputable def c1001tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15601) c1001tll c1001tlr
noncomputable def c1001trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33cec33bcce0f3bc0e003b00e30380ce
noncomputable def c1001trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcff33f3cfff330ccf3333ccc33f
noncomputable def c1001tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16334) c1001trl c1001trr
noncomputable def c1001t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1001tl c1001tr
noncomputable def c1001S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c1001t⟩
theorem c1001tll_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tll.values = true := by
  decide +kernel
theorem c1001tlr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tlr.values = true := by
  decide +kernel
theorem c1001tl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15601) c1001tll c1001tlr (by decide +kernel) c1001tll_closed c1001tlr_closed
theorem c1001trl_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001trl.values = true := by
  decide +kernel
theorem c1001trr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001trr.values = true := by
  decide +kernel
theorem c1001tr_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16334) c1001trl c1001trr (by decide +kernel) c1001trl_closed c1001trr_closed
theorem c1001t_closed : every (GhostNGram.checkLocal c1001M c1001S 1) c1001t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1001tl c1001tr (by decide +kernel) c1001tl_closed c1001tr_closed
noncomputable def c1001 : VerifiedNonhalting4 := ⟨c1001M,
  GhostNGram.check_neverHalts c1001M c1001S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1001t_closed)⟩
noncomputable def c1002M : Machine 4 := unpackMachine4 779437217
noncomputable def c1002t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf33f03b03230383330334cf1f3c40f100c0c30c3c70cd
noncomputable def c1002S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1002t⟩
theorem c1002t_closed : every (GhostNGram.checkLocal c1002M c1002S 1) c1002t.values = true := by
  decide +kernel
noncomputable def c1002 : VerifiedNonhalting4 := ⟨c1002M,
  GhostNGram.check_neverHalts c1002M c1002S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1002t_closed)⟩
noncomputable def c1003M : Machine 4 := unpackMachine4 843437237
noncomputable def c1003tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcdc3c4cf1f3c7c0c00c303030c00f1
noncomputable def c1003tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccc0ec0c8cf2f3cbc0e
noncomputable def c1003t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12493) c1003tl c1003tr
noncomputable def c1003S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1003t⟩
theorem c1003tl_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tl.values = true := by
  decide +kernel
theorem c1003tr_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003tr.values = true := by
  decide +kernel
theorem c1003t_closed : every (GhostNGram.checkLocal c1003M c1003S 1) c1003t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12493) c1003tl c1003tr (by decide +kernel) c1003tl_closed c1003tr_closed
noncomputable def c1003 : VerifiedNonhalting4 := ⟨c1003M,
  GhostNGram.check_neverHalts c1003M c1003S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1003t_closed)⟩
noncomputable def c1004M : Machine 4 := unpackMachine4 843437277
noncomputable def c1004t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3f33ccccf333038cf2f3c8333c3370f10337c0c00c0c3003c7032
noncomputable def c1004S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1004t⟩
theorem c1004t_closed : every (GhostNGram.checkLocal c1004M c1004S 1) c1004t.values = true := by
  decide +kernel
noncomputable def c1004 : VerifiedNonhalting4 := ⟨c1004M,
  GhostNGram.check_neverHalts c1004M c1004S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1004t_closed)⟩
noncomputable def c1005M : Machine 4 := unpackMachine4 843437337
noncomputable def c1005t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc038333330334c0323c3c8f00cfc030000c000c330300c03000f1
noncomputable def c1005S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 3 2 0xc0), (unpackWindows 4 3 2 0x3c3300), c1005t⟩
theorem c1005t_closed : every (GhostNGram.checkLocal c1005M c1005S 2) c1005t.values = true := by
  decide +kernel
noncomputable def c1005 : VerifiedNonhalting4 := ⟨c1005M,
  GhostNGram.check_neverHalts c1005M c1005S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1005t_closed)⟩
noncomputable def c1006M : Machine 4 := unpackMachine4 843437377
noncomputable def c1006t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccf3333ccfc0ef3c8c0e0ccf03203370cd03c403030c3c0cc3c4cf2
noncomputable def c1006S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1006t⟩
theorem c1006t_closed : every (GhostNGram.checkLocal c1006M c1006S 1) c1006t.values = true := by
  decide +kernel
noncomputable def c1006 : VerifiedNonhalting4 := ⟨c1006M,
  GhostNGram.check_neverHalts c1006M c1006S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1006t_closed)⟩
noncomputable def c1007M : Machine 4 := unpackMachine4 843437537
noncomputable def c1007tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xb95267dbb066e20001230000267d794015499f6ec00004faf18000000000600aa38000180630e0000600bb8800048c
noncomputable def c1007tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18cd80099c4631899f6ec005d80099c4533600267132a6267dbb0665499f6ec3395267dbb02a9899f6ec14c6267dbb0
noncomputable def c1007tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1483146255280) c1007tlll c1007tllr
noncomputable def c1007tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c60003a1d0001d78ca040550003a1d5318000e8758c60133eec2a9804cfbb32a60133eec531804cfbb00000003281
noncomputable def c1007tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339ccfb7ca92e733edf2a559ccfb7ca966733edf2a54cccfb7ca901733edf2a4aaccfb7ca9cab33edf2a58cccfb7ca9
noncomputable def c1007tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 754678953) c1007tlrl c1007tlrr
noncomputable def c1007tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 672349932) c1007tll c1007tlr
noncomputable def c1007trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x550000382ca993edf2c54c64fb7cb163193edf2c73954fb7cb12e553edf2c55954fb7cb166553edf2c4aa64fb7cb1
noncomputable def c1007trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x14cd80038d2ca9800259394c6000964e0176000e3498c60000626000a0001438002cfaf50e53180001898055267d63e
noncomputable def c1007trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1702417662850) c1007trll c1007trlr
noncomputable def c1007trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x339ca67d55e2e7299f557959ca67d55e667299f55794cca67d55e017299f5578aaca67d55ecab299f55798cca67d55e
noncomputable def c1007trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x18c60074db32a9801d36cf2a60074db3531801d36ccaa60133676565404cd9d99950133676ce5404cd9d80028074dab
noncomputable def c1007trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 795912386166) c1007trrl c1007trrr
noncomputable def c1007tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1704430942418) c1007trl c1007trr
noncomputable def c1007t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 22900604081) c1007tl c1007tr
noncomputable def c1007S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x133e81339f5e00240018000), (unpackWindows 23 3 5 0xc66d4cd80bbce72cce559c97396332a6672ac95590172c6314c6654c2a999ca99952b2a2e5402a80028000), c1007t⟩
theorem c1007tlll_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tlll.values = true := by
  decide +kernel
theorem c1007tllr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tllr.values = true := by
  decide +kernel
theorem c1007tll_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1483146255280) c1007tlll c1007tllr (by decide +kernel) c1007tlll_closed c1007tllr_closed
theorem c1007tlrl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tlrl.values = true := by
  decide +kernel
theorem c1007tlrr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tlrr.values = true := by
  decide +kernel
theorem c1007tlr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 754678953) c1007tlrl c1007tlrr (by decide +kernel) c1007tlrl_closed c1007tlrr_closed
theorem c1007tl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 672349932) c1007tll c1007tlr (by decide +kernel) c1007tll_closed c1007tlr_closed
theorem c1007trll_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trll.values = true := by
  decide +kernel
theorem c1007trlr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trlr.values = true := by
  decide +kernel
theorem c1007trl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1702417662850) c1007trll c1007trlr (by decide +kernel) c1007trll_closed c1007trlr_closed
theorem c1007trrl_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trrl.values = true := by
  decide +kernel
theorem c1007trrr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trrr.values = true := by
  decide +kernel
theorem c1007trr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 795912386166) c1007trrl c1007trrr (by decide +kernel) c1007trrl_closed c1007trrr_closed
theorem c1007tr_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1704430942418) c1007trl c1007trr (by decide +kernel) c1007trl_closed c1007trr_closed
theorem c1007t_closed : every (GhostNGram.checkLocal c1007M c1007S 2) c1007t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 22900604081) c1007tl c1007tr (by decide +kernel) c1007tl_closed c1007tr_closed
noncomputable def c1007 : VerifiedNonhalting4 := ⟨c1007M,
  GhostNGram.check_neverHalts c1007M c1007S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1007t_closed)⟩
noncomputable def c1008M : Machine 4 := unpackMachine4 843437577
noncomputable def c1008tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x303203370cd00c80f100c0c30f0f30f1
noncomputable def c1008tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f330ccf3333cccccef3cb00e303bcce
noncomputable def c1008t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3314) c1008tl c1008tr
noncomputable def c1008S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1008t⟩
theorem c1008tl_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tl.values = true := by
  decide +kernel
theorem c1008tr_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008tr.values = true := by
  decide +kernel
theorem c1008t_closed : every (GhostNGram.checkLocal c1008M c1008S 1) c1008t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3314) c1008tl c1008tr (by decide +kernel) c1008tl_closed c1008tr_closed
noncomputable def c1008 : VerifiedNonhalting4 := ⟨c1008M,
  GhostNGram.check_neverHalts c1008M c1008S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1008t_closed)⟩
noncomputable def c1009M : Machine 4 := unpackMachine4 2187437217
noncomputable def c1009tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30cd33c7cf103340f100c303030c30f1
noncomputable def c1009tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0ffccccf3f3cf333303bc0e0cccf33
noncomputable def c1009t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12338) c1009tl c1009tr
noncomputable def c1009S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1009t⟩
theorem c1009tl_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tl.values = true := by
  decide +kernel
theorem c1009tr_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009tr.values = true := by
  decide +kernel
theorem c1009t_closed : every (GhostNGram.checkLocal c1009M c1009S 1) c1009t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12338) c1009tl c1009tr (by decide +kernel) c1009tl_closed c1009tr_closed
noncomputable def c1009 : VerifiedNonhalting4 := ⟨c1009M,
  GhostNGram.check_neverHalts c1009M c1009S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1009t_closed)⟩
noncomputable def c1010M : Machine 4 := unpackMachine4 3467437217
noncomputable def c1010tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0c8c32c334ccdf3340f1c3c7c3000c0c30c0c40cd
noncomputable def c1010tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xf0ffc3fc0f0c3f30ffccccf30ccf3333ccfcf3
noncomputable def c1010t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1010tl c1010tr
noncomputable def c1010S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1010t⟩
theorem c1010tl_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tl.values = true := by
  decide +kernel
theorem c1010tr_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010tr.values = true := by
  decide +kernel
theorem c1010t_closed : every (GhostNGram.checkLocal c1010M c1010S 1) c1010t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1010tl c1010tr (by decide +kernel) c1010tl_closed c1010tr_closed
noncomputable def c1010 : VerifiedNonhalting4 := ⟨c1010M,
  GhostNGram.check_neverHalts c1010M c1010S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1010t_closed)⟩
noncomputable def c1011M : Machine 4 := unpackMachine4 4747437217
noncomputable def c1011t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c0f33cfcf33ccc333cccff33c0c80cdc3340f100c0c30c3c4c0e
noncomputable def c1011S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1011t⟩
theorem c1011t_closed : every (GhostNGram.checkLocal c1011M c1011S 1) c1011t.values = true := by
  decide +kernel
noncomputable def c1011 : VerifiedNonhalting4 := ⟨c1011M,
  GhostNGram.check_neverHalts c1011M c1011S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1011t_closed)⟩
noncomputable def c1012M : Machine 4 := unpackMachine4 9867437217
noncomputable def c1012tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x30c4fff0000c4f0f0000c330303c0c0f3f0
noncomputable def c1012tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xff3430cd0cf37f00d00034300d3c034c0cd
noncomputable def c1012tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 241) c1012tll c1012tlr
noncomputable def c1012tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0x3c3ff00f00c3c300f3c3cc000f3c03ff0330c0ccf0330c03830320ccc83f32000cc3333
noncomputable def c1012t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49202) c1012tl c1012tr
noncomputable def c1012S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 5 3 2 0x3f3c3300), c1012t⟩
theorem c1012tll_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tll.values = true := by
  decide +kernel
theorem c1012tlr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tlr.values = true := by
  decide +kernel
theorem c1012tl_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 241) c1012tll c1012tlr (by decide +kernel) c1012tll_closed c1012tlr_closed
theorem c1012tr_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012tr.values = true := by
  decide +kernel
theorem c1012t_closed : every (GhostNGram.checkLocal c1012M c1012S 2) c1012t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49202) c1012tl c1012tr (by decide +kernel) c1012tl_closed c1012tr_closed
noncomputable def c1012 : VerifiedNonhalting4 := ⟨c1012M,
  GhostNGram.check_neverHalts c1012M c1012S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1012t_closed)⟩
noncomputable def c1013M : Machine 4 := unpackMachine4 11147437217
noncomputable def c1013t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf03ccf3f3ccf330ccf333fcccc0ec337032c3c403030c00f10337c0e
noncomputable def c1013S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1013t⟩
theorem c1013t_closed : every (GhostNGram.checkLocal c1013M c1013S 1) c1013t.values = true := by
  decide +kernel
noncomputable def c1013 : VerifiedNonhalting4 := ⟨c1013M,
  GhostNGram.check_neverHalts c1013M c1013S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1013t_closed)⟩
noncomputable def c1014M : Machine 4 := unpackMachine4 16267437217
noncomputable def c1014tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccdc0cb0cdf3c40cd33340f1c3c7c3000c0c30f0c4cf1
noncomputable def c1014tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3ffcfc33ff3cfc3fccfcf33fccc333303bc0ecccccf3
noncomputable def c1014t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15410) c1014tl c1014tr
noncomputable def c1014S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1014t⟩
theorem c1014tl_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tl.values = true := by
  decide +kernel
theorem c1014tr_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014tr.values = true := by
  decide +kernel
theorem c1014t_closed : every (GhostNGram.checkLocal c1014M c1014S 1) c1014t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15410) c1014tl c1014tr (by decide +kernel) c1014tl_closed c1014tr_closed
noncomputable def c1014 : VerifiedNonhalting4 := ⟨c1014M,
  GhostNGram.check_neverHalts c1014M c1014S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1014t_closed)⟩
noncomputable def c1015M : Machine 4 := unpackMachine4 23947437217
noncomputable def c1015tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x300ec334032c0cb0f100c0c3003c40cd
noncomputable def c1015tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3ffccccf3f3cf333333bcce0cccf33
noncomputable def c1015t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c1015tl c1015tr
noncomputable def c1015S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c1015t⟩
theorem c1015tl_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tl.values = true := by
  decide +kernel
theorem c1015tr_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015tr.values = true := by
  decide +kernel
theorem c1015t_closed : every (GhostNGram.checkLocal c1015M c1015S 1) c1015t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c1015tl c1015tr (by decide +kernel) c1015tl_closed c1015tr_closed
noncomputable def c1015 : VerifiedNonhalting4 := ⟨c1015M,
  GhostNGram.check_neverHalts c1015M c1015S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1015t_closed)⟩
noncomputable def c1016M : Machine 4 := unpackMachine4 1035437237
noncomputable def c1016tlll : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x14a9186a175288f0a2a45c00da850347ca9170036a140d0a9183400da85d2800040d0036a174a245d03400da85d2814a9170036a140d000000000da8501400000085d48f0c00a2a45c00000080c5cd2870000000c000000000000003000052870000000c00d28a1c0000003002a45c80000000c0245c83400da85d28
noncomputable def c1016tllr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0xa9174000036a2842a45c80000da8a1000004000036a28414a9170036a121d000108800000d56891742200000355a1f2a45c00da848747df2a485d48f617057ca9217523d85c29f2a485d48f6170014a9217523d85c7ca9186a175288f0a9188836a17554834a2a485d48f617245c88800000d568
noncomputable def c1016tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 732474969129525820) c1016tlll c1016tllr
noncomputable def c1016tlrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x14a9170000033485834a2800000da1d91734a0000036874834a2800000da1d0000007523c3140400052800000da1d40d28a0000036875f7df2a17523dd9015f7ca85d48f7640a7df2a17523dd900057ca85d48f7640834a2a17523dd9040d28a85d48f7641834a2a17523dd9034a7ca85d48f764000000000000c501
noncomputable def c1016tlrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1f7df7dd48f75f2915f7df7523dd7ca4a7df7dd48f75f290057df7523dd7ca5034a7dd48f75f2960d29f7523dd7ca4d29f7dd48f75f2900015f7523dd7ca5740d29d48f75f2991834a7523dd7ca5720d29d48f75f297ca9170000033484000015d48f75f2901034a7523dd7ca4834a7dd48f75f29
noncomputable def c1016tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 732474580337216801) c1016tlrl c1016tlrr
noncomputable def c1016tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 90853408497040) c1016tll c1016tlr
noncomputable def c1016trll : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x50000002839034a2800000070291734a0000001c0800052800000070228a9186a17553625f2a461a85d54d8920d28a0000001c08a91740000354d892a45c80000d53624000040000354d8928a9180da85d48d400004036a1752352a45d00da85d48d452a46036a1752357ca9180da85d48d452a461a85d54d89
noncomputable def c1016trlr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x245c83400000ca5629f2a40da85d5d29f7ca9036a17574a0052a40da85d5d28a7df29a85d4a43e7df7ca6a175290f857ca9036a17574a34a7ca6a175290f8000529a85d4a43e0057ca6a175290f8a91734000000a0e01034a0000002839740d28000000a0e00000585d48f283857df29a85d4a43e
noncomputable def c1016trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 1666563309324732942) c1016trll c1016trlr
noncomputable def c1016trrl : GhostNGram.LocalTree 4 := unpackTree4 4 6 5 16 0x28a9176a17523c8d834a2800036a48614a9176a17523c8df7df7e17523ca7615f7df85d48f29d8a7df7e17523ca7691834a0036a129d8015f7e17523ca7640d29f85d48f29d9834a7e17523ca7600015f85d48f29da45d03400000ca562a460d0da85d2958d28a9000000d76a20d29f85d48f29d8d29f7e17523ca76
noncomputable def c1016trrr : GhostNGram.LocalTree 4 := unpackTree4 4 6 4 15 0x1f7ca91a85d48f6315f2a46a17523d8ca7ca91a85d48f630052a46a17523d8ca2a45da85d48f437ca9176a17523d0cd28a91a85d48f630000006a17523d0e460d2800036a12b2a45cd0000da84ac040d2800036a12b0000050000da84ad720d2800036a12b5d034a0000da84ac52a45da85d48f43
noncomputable def c1016trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 2245684169048100643) c1016trrl c1016trrr
noncomputable def c1016tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 285048389552726) c1016trl c1016trr
noncomputable def c1016t : GhostNGram.LocalTree 4 := .node (unpackLocal4 4 6 761515170992706101) c1016tl c1016tr
noncomputable def c1016S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 4 6 0x36a10da85d0000da6a175285d48f000003000000), (unpackWindows 44 4 6 0x7df2a429f2a415f2a434a2a40052a47df7df29f7df15f7df34a7df0057df60d29f40d29f20d29f00015f7ca91828a91814a9187ca91728a91714a9172a45d00000102a460d2a45cd91740d00040d91720d7df7ca29f7ca15f7ca34a7ca0057ca91834a91734a5d034a01034a5c834a60d28a40d28a20d28a00014a2a45c8000005000000), c1016t⟩
theorem c1016tlll_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tlll.values = true := by
  decide +kernel
theorem c1016tllr_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tllr.values = true := by
  decide +kernel
theorem c1016tll_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 732474969129525820) c1016tlll c1016tllr (by decide +kernel) c1016tlll_closed c1016tllr_closed
theorem c1016tlrl_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tlrl.values = true := by
  decide +kernel
theorem c1016tlrr_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tlrr.values = true := by
  decide +kernel
theorem c1016tlr_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 732474580337216801) c1016tlrl c1016tlrr (by decide +kernel) c1016tlrl_closed c1016tlrr_closed
theorem c1016tl_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 90853408497040) c1016tll c1016tlr (by decide +kernel) c1016tll_closed c1016tlr_closed
theorem c1016trll_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016trll.values = true := by
  decide +kernel
theorem c1016trlr_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016trlr.values = true := by
  decide +kernel
theorem c1016trl_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 1666563309324732942) c1016trll c1016trlr (by decide +kernel) c1016trll_closed c1016trlr_closed
theorem c1016trrl_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016trrl.values = true := by
  decide +kernel
theorem c1016trrr_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016trrr.values = true := by
  decide +kernel
theorem c1016trr_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 2245684169048100643) c1016trrl c1016trrr (by decide +kernel) c1016trrl_closed c1016trrr_closed
theorem c1016tr_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 285048389552726) c1016trl c1016trr (by decide +kernel) c1016trl_closed c1016trr_closed
theorem c1016t_closed : every (GhostNGram.checkLocal c1016M c1016S 3) c1016t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 4 6 761515170992706101) c1016tl c1016tr (by decide +kernel) c1016tl_closed c1016tr_closed
noncomputable def c1016 : VerifiedNonhalting4 := ⟨c1016M,
  GhostNGram.check_neverHalts c1016M c1016S 3
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1016t_closed)⟩
noncomputable def c1017M : Machine 4 := unpackMachine4 1035437277
noncomputable def c1017t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x30e0ccccc032003c8300e0333000f1000c330300c030c0cd
noncomputable def c1017S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 3 3 2 0x3300), c1017t⟩
theorem c1017t_closed : every (GhostNGram.checkLocal c1017M c1017S 2) c1017t.values = true := by
  decide +kernel
noncomputable def c1017 : VerifiedNonhalting4 := ⟨c1017M,
  GhostNGram.check_neverHalts c1017M c1017S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1017t_closed)⟩
noncomputable def c1018M : Machine 4 := unpackMachine4 1035437337
noncomputable def c1018tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x56a261d300053036a2611000000da8521400000f6a14851f3116a260f280000214920c0000006a1483000000000000c0053070000030000001d5090c0000006a149214
noncomputable def c1018tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0xc5010000142431404531160f6a28414c4613da8a10014c60a61d903245da89829d000053da8527c14c4436a13d2053113da84f4814c92260a617053110036a284
noncomputable def c1018tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1426963601476) c1018tll c1018tlr
noncomputable def c1018trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x585248c0e00015a8523038014c000007020001400003038000575424c0e00014a61d7cc457cc8983da4500002148314040000898754150053000036874014c6a13da45
noncomputable def c1018trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1613da84cc000061d509030001400da84cc015f60f6a13314c92261d5d4857cc8982916200531a8524528014c0da8514a00530f6a14528015f60a60c76
noncomputable def c1018tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1427570500646) c1018trl c1018trr
noncomputable def c1018t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 1226884353) c1018tl c1018tr
noncomputable def c1018S : GhostNGram.Certificate 4 := ⟨(unpackWindows 19 3 6 0xf6a20da88f6a10da86261d84f6983da00369a89860a6187546a14a14926a13e260f89829d5090000c0000), (unpackWindows 6 3 6 0x14c90015f15f30014c000140000), c1018t⟩
theorem c1018tll_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tll.values = true := by
  decide +kernel
theorem c1018tlr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tlr.values = true := by
  decide +kernel
theorem c1018tl_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1426963601476) c1018tll c1018tlr (by decide +kernel) c1018tll_closed c1018tlr_closed
theorem c1018trl_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018trl.values = true := by
  decide +kernel
theorem c1018trr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018trr.values = true := by
  decide +kernel
theorem c1018tr_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1427570500646) c1018trl c1018trr (by decide +kernel) c1018trl_closed c1018trr_closed
theorem c1018t_closed : every (GhostNGram.checkLocal c1018M c1018S 2) c1018t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 1226884353) c1018tl c1018tr (by decide +kernel) c1018tl_closed c1018tr_closed
noncomputable def c1018 : VerifiedNonhalting4 := ⟨c1018M,
  GhostNGram.check_neverHalts c1018M c1018S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c1018t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part169
