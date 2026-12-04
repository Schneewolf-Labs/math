import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part134
noncomputable def c616M : Machine 4 := unpackMachine4 2228643337
noncomputable def c616tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x13178003b294c5f5936ca62f55ab26c80000000c8040004a4320100016aca4900048ed5944000000006022f5000018000015948600004b6d5944
noncomputable def c616tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x13219226c09880037930263290de4c004806489b0000321920d317800050f00012190c080988076abe026326daaf9317d65250f
noncomputable def c616t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c616tl c616tr
noncomputable def c616S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 5 0x936c01d9b6a8ed5b565594ab26c86400c9290c0018000), (unpackWindows 4 3 5 0x26298bc0048000), c616t⟩
theorem c616tl_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tl.values = true := by
  decide +kernel
theorem c616tr_closed : every (GhostNGram.checkLocal c616M c616S 2) c616tr.values = true := by
  decide +kernel
theorem c616t_closed : every (GhostNGram.checkLocal c616M c616S 2) c616t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c616tl c616tr (by decide +kernel) c616tl_closed c616tr_closed
noncomputable def c616 : VerifiedNonhalting4 := ⟨c616M,
  GhostNGram.check_neverHalts c616M c616S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c616t_closed)⟩
noncomputable def c617M : Machine 4 := unpackMachine4 2228643377
noncomputable def c617tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333f0c03330cccc00f000c30300cc30f0
noncomputable def c617tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1f3043c13f040c13333ccccf30cc1
noncomputable def c617tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c617tll c617tlr
noncomputable def c617trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0cff3e00ccc33fc0833ef0083023c08f3e
noncomputable def c617trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33c00ffccfcf3ffccc0f
noncomputable def c617tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c617trl c617trr
noncomputable def c617t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c617tl c617tr
noncomputable def c617S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c617t⟩
theorem c617tll_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tll.values = true := by
  decide +kernel
theorem c617tlr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tlr.values = true := by
  decide +kernel
theorem c617tl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c617tll c617tlr (by decide +kernel) c617tll_closed c617tlr_closed
theorem c617trl_closed : every (GhostNGram.checkLocal c617M c617S 1) c617trl.values = true := by
  decide +kernel
theorem c617trr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617trr.values = true := by
  decide +kernel
theorem c617tr_closed : every (GhostNGram.checkLocal c617M c617S 1) c617tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c617trl c617trr (by decide +kernel) c617trl_closed c617trr_closed
theorem c617t_closed : every (GhostNGram.checkLocal c617M c617S 1) c617t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c617tl c617tr (by decide +kernel) c617tl_closed c617tr_closed
noncomputable def c617 : VerifiedNonhalting4 := ⟨c617M,
  GhostNGram.check_neverHalts c617M c617S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c617t_closed)⟩
noncomputable def c618M : Machine 4 := unpackMachine4 2228643397
noncomputable def c618tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3333f0c03330c03c30f000c3030ccc03f0
noncomputable def c618tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1f3043c13f040c13333ccccf30cc1
noncomputable def c618tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12492) c618tll c618tlr
noncomputable def c618trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f33f0cc3333ccc0330cf8f3efcf8c33
noncomputable def c618trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf3c3ff0ff33fc0ff3ccff3ffcc30f
noncomputable def c618tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c618trl c618trr
noncomputable def c618t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c618tl c618tr
noncomputable def c618S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c618t⟩
theorem c618tll_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tll.values = true := by
  decide +kernel
theorem c618tlr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tlr.values = true := by
  decide +kernel
theorem c618tl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12492) c618tll c618tlr (by decide +kernel) c618tll_closed c618tlr_closed
theorem c618trl_closed : every (GhostNGram.checkLocal c618M c618S 1) c618trl.values = true := by
  decide +kernel
theorem c618trr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618trr.values = true := by
  decide +kernel
theorem c618tr_closed : every (GhostNGram.checkLocal c618M c618S 1) c618tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c618trl c618trr (by decide +kernel) c618trl_closed c618trr_closed
theorem c618t_closed : every (GhostNGram.checkLocal c618M c618S 1) c618t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c618tl c618tr (by decide +kernel) c618tl_closed c618tr_closed
noncomputable def c618 : VerifiedNonhalting4 := ⟨c618M,
  GhostNGram.check_neverHalts c618M c618S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c618t_closed)⟩
noncomputable def c619M : Machine 4 := unpackMachine4 2228643477
noncomputable def c619tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c307fcfc003043cfc000c3c030033f0fcfc
noncomputable def c619tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c33333c3cff33e00c08333e3ccf80c33
noncomputable def c619t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258241) c619tl c619tr
noncomputable def c619S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c619t⟩
theorem c619tl_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tl.values = true := by
  decide +kernel
theorem c619tr_closed : every (GhostNGram.checkLocal c619M c619S 2) c619tr.values = true := by
  decide +kernel
theorem c619t_closed : every (GhostNGram.checkLocal c619M c619S 2) c619t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258241) c619tl c619tr (by decide +kernel) c619tl_closed c619tr_closed
noncomputable def c619 : VerifiedNonhalting4 := ⟨c619M,
  GhostNGram.check_neverHalts c619M c619S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c619t_closed)⟩
noncomputable def c620M : Machine 4 := unpackMachine4 2228643577
noncomputable def c620tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc3f0cfcc0f333c03f30f00fc333000c303003c33f0
noncomputable def c620tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc08cc20f04fc1ff040c13304ffc0ff33fcfff3cc1
noncomputable def c620tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15612) c620tll c620tlr
noncomputable def c620trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cfc333ffbffe00ccf3efcfbfc20f08fc20cf83fe
noncomputable def c620trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcf0c3cf0ffc3cff3ffcccf33ccff33f3cfc0f
noncomputable def c620tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 819) c620trl c620trr
noncomputable def c620t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15554) c620tl c620tr
noncomputable def c620S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c620t⟩
theorem c620tll_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tll.values = true := by
  decide +kernel
theorem c620tlr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tlr.values = true := by
  decide +kernel
theorem c620tl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15612) c620tll c620tlr (by decide +kernel) c620tll_closed c620tlr_closed
theorem c620trl_closed : every (GhostNGram.checkLocal c620M c620S 1) c620trl.values = true := by
  decide +kernel
theorem c620trr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620trr.values = true := by
  decide +kernel
theorem c620tr_closed : every (GhostNGram.checkLocal c620M c620S 1) c620tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 819) c620trl c620trr (by decide +kernel) c620trl_closed c620trr_closed
theorem c620t_closed : every (GhostNGram.checkLocal c620M c620S 1) c620t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15554) c620tl c620tr (by decide +kernel) c620tl_closed c620tr_closed
noncomputable def c620 : VerifiedNonhalting4 := ⟨c620M,
  GhostNGram.check_neverHalts c620M c620S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c620t_closed)⟩
noncomputable def c621M : Machine 4 := unpackMachine4 2228643597
noncomputable def c621tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3f303cccf00fc03c30f000c3030ccc33f0
noncomputable def c621tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1f3043c13f040c1f3f03fccff0cc1
noncomputable def c621tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3324) c621tll c621tlr
noncomputable def c621trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3ccf33fccccf300ccc330cf8f3efcfbc33
noncomputable def c621trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff33c3cf3f3ff0f3fcfff3f03cccf
noncomputable def c621tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c621trl c621trr
noncomputable def c621t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c621tl c621tr
noncomputable def c621S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c621t⟩
theorem c621tll_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tll.values = true := by
  decide +kernel
theorem c621tlr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tlr.values = true := by
  decide +kernel
theorem c621tl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3324) c621tll c621tlr (by decide +kernel) c621tll_closed c621tlr_closed
theorem c621trl_closed : every (GhostNGram.checkLocal c621M c621S 1) c621trl.values = true := by
  decide +kernel
theorem c621trr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621trr.values = true := by
  decide +kernel
theorem c621tr_closed : every (GhostNGram.checkLocal c621M c621S 1) c621tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c621trl c621trr (by decide +kernel) c621trl_closed c621trr_closed
theorem c621t_closed : every (GhostNGram.checkLocal c621M c621S 1) c621t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c621tl c621tr (by decide +kernel) c621tl_closed c621tr_closed
noncomputable def c621 : VerifiedNonhalting4 := ⟨c621M,
  GhostNGram.check_neverHalts c621M c621S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c621t_closed)⟩
noncomputable def c622M : Machine 4 := unpackMachine4 2231859217
noncomputable def c622tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xff33403020f337c30d03334fccd00c34f0c1fc30400c1000c3c030c0304c30d
noncomputable def c622tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc3cff00ffcccc33333ccccf0f33f0cc0c330f0ccf33ef0c08333efccfbfc33
noncomputable def c622t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49922) c622tl c622tr
noncomputable def c622S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c622t⟩
theorem c622tl_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tl.values = true := by
  decide +kernel
theorem c622tr_closed : every (GhostNGram.checkLocal c622M c622S 2) c622tr.values = true := by
  decide +kernel
theorem c622t_closed : every (GhostNGram.checkLocal c622M c622S 2) c622t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49922) c622tl c622tr (by decide +kernel) c622tl_closed c622tr_closed
noncomputable def c622 : VerifiedNonhalting4 := ⟨c622M,
  GhostNGram.check_neverHalts c622M c622S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c622t_closed)⟩
noncomputable def c623M : Machine 4 := unpackMachine4 2231867217
noncomputable def c623tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4b79586100000190c09337f2ade5900123e6f134004b79bc4d00123e5618400000032010001586c8066fb0f956c0000000006026f500001809becde55b013378003e29
noncomputable def c623tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x4c36499b4cdfcac2dbc099d61b7934cde000143c09980037930012019266c09c55bcaee0000321920c099d5bcdbe0001cac3698099807cdbe027001f2bb80006c86483
noncomputable def c623t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 70664962) c623tl c623tr
noncomputable def c623S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x156f003e561b6f2a3e5795872ad86c801900018000), (unpackWindows 4 3 5 0x26699bc0048000), c623t⟩
theorem c623tl_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tl.values = true := by
  decide +kernel
theorem c623tr_closed : every (GhostNGram.checkLocal c623M c623S 2) c623tr.values = true := by
  decide +kernel
theorem c623t_closed : every (GhostNGram.checkLocal c623M c623S 2) c623t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 70664962) c623tl c623tr (by decide +kernel) c623tl_closed c623tr_closed
noncomputable def c623 : VerifiedNonhalting4 := ⟨c623M,
  GhostNGram.check_neverHalts c623M c623S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c623t_closed)⟩
noncomputable def c624M : Machine 4 := unpackMachine4 2231875217
noncomputable def c624tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0xabd4d6b5be138b006d6f8abd436b5be138b0dad6f80038d6fa70138b00036f800000000602af50000180003836fa702af5006d6f8
noncomputable def c624tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9c35adf590012df6f15409c006df59027036b7d65357b5adf290000000c8053578003f294d5e36b7ca40048fdbc55
noncomputable def c624tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1343038871288) c624tll c624tlr
noncomputable def c624trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1357800050f0012d6fa1880000c8648300013f1920c09ab5bedbe00000190c080007a7e302026a01fb6f80048dbe862
noncomputable def c624trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x9ab7d37fb027001fadbc09c0dbeb6f0270d6fadbd3578dbe54f00120192a6c004fa7ea9b0000df4389d357b5be54f
noncomputable def c624tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41473292179) c624trl c624trr
noncomputable def c624t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 58539889) c624tl c624tr
noncomputable def c624S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x1e9f9adf0dbe00fcdf4dad68dad00da01900018000), (unpackWindows 5 3 5 0x138026a9abc0048000), c624t⟩
theorem c624tll_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tll.values = true := by
  decide +kernel
theorem c624tlr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tlr.values = true := by
  decide +kernel
theorem c624tl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1343038871288) c624tll c624tlr (by decide +kernel) c624tll_closed c624tlr_closed
theorem c624trl_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trl.values = true := by
  decide +kernel
theorem c624trr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624trr.values = true := by
  decide +kernel
theorem c624tr_closed : every (GhostNGram.checkLocal c624M c624S 2) c624tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41473292179) c624trl c624trr (by decide +kernel) c624trl_closed c624trr_closed
theorem c624t_closed : every (GhostNGram.checkLocal c624M c624S 2) c624t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 58539889) c624tl c624tr (by decide +kernel) c624tl_closed c624tr_closed
noncomputable def c624 : VerifiedNonhalting4 := ⟨c624M,
  GhostNGram.check_neverHalts c624M c624S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c624t_closed)⟩
noncomputable def c625M : Machine 4 := unpackMachine4 2231899217
noncomputable def c625tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x16b5ac94000000320100016b5880400066d62018c6801b5ba231a0dad6e8000000006026f500001808c68000dba231a35ad6e8
noncomputable def c625tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1337e6d6b459be36b5ad15f18dad6b458c636b5ad14099eb36b3d4cde000f4a4099dad6b3d02679b5acf5337dad6b45
noncomputable def c625tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 112421669) c625tlll c625tllr
noncomputable def c625tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f18b759b458c63acdad15337b759b459be2dd66d166f8eb36b457c639b5ad16318e6d6b454cdfacdad15f18eb36b45
noncomputable def c625tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2318b5add517c6236b75463188dadd517c62d6b7545f18806dd5100136b5ad34004e6d6b4d00123d66d36318806dd51
noncomputable def c625tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411816393541) c625tlrl c625tlrr
noncomputable def c625tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2678154160965) c625tll c625tlr
noncomputable def c625trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x1621920df18b5bacc68c62d6eb3180000c864837c6236eb31a3188dbacc600016b10c08099807acbe9be236eb31a6f8b5bacc6
noncomputable def c625trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2318dad68db4cdf6b5a36e6f8dad68db7c636b5a36c004806499b0266000de4c099dad679302679b59e4c004dac499b
noncomputable def c625trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320568227087) c625trll c625trlr
noncomputable def c625trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x1f188f598db7c63acda36e318eb368db9be23d6636d337eb368db9be39b5a36df18e6d68db8c639b5a36e6f8eb368db
noncomputable def c625trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x2318b5baa677c6236ea99e3188dbaa677c62d6ea99df18807aa679be2dd6636df18b7598db8c62dd6636e318807aa67
noncomputable def c625trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2411774449883) c625trrl c625trrr
noncomputable def c625tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1320676059355) c625trl c625trr
noncomputable def c625t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 410370) c625tl c625tr
noncomputable def c625S : GhostNGram.Certificate 4 := ⟨(unpackWindows 15 3 5 0xd6e86dd007a6eb23d6759b66d6b5acd6b46d6806db58801900018000), (unpackWindows 7 3 5 0x4ce318be319be299bc0048000), c625t⟩
theorem c625tlll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlll.values = true := by
  decide +kernel
theorem c625tllr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tllr.values = true := by
  decide +kernel
theorem c625tll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 112421669) c625tlll c625tllr (by decide +kernel) c625tlll_closed c625tllr_closed
theorem c625tlrl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlrl.values = true := by
  decide +kernel
theorem c625tlrr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlrr.values = true := by
  decide +kernel
theorem c625tlr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411816393541) c625tlrl c625tlrr (by decide +kernel) c625tlrl_closed c625tlrr_closed
theorem c625tl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2678154160965) c625tll c625tlr (by decide +kernel) c625tll_closed c625tlr_closed
theorem c625trll_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trll.values = true := by
  decide +kernel
theorem c625trlr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trlr.values = true := by
  decide +kernel
theorem c625trl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320568227087) c625trll c625trlr (by decide +kernel) c625trll_closed c625trlr_closed
theorem c625trrl_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trrl.values = true := by
  decide +kernel
theorem c625trrr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trrr.values = true := by
  decide +kernel
theorem c625trr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2411774449883) c625trrl c625trrr (by decide +kernel) c625trrl_closed c625trrr_closed
theorem c625tr_closed : every (GhostNGram.checkLocal c625M c625S 2) c625tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1320676059355) c625trl c625trr (by decide +kernel) c625trl_closed c625trr_closed
theorem c625t_closed : every (GhostNGram.checkLocal c625M c625S 2) c625t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 410370) c625tl c625tr (by decide +kernel) c625tl_closed c625tr_closed
noncomputable def c625 : VerifiedNonhalting4 := ⟨c625M,
  GhostNGram.check_neverHalts c625M c625S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c625t_closed)⟩
noncomputable def c626M : Machine 4 := unpackMachine4 2231907217
noncomputable def c626tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x1316e2efc4900000190c093168003c2900123c5e914004bf17a458b64fc5df400000003201000000006022d500001808b643c5df400005e97201
noncomputable def c626tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x4d2e489b4c5b8bd257c098800369302637a5da4c004806489b0000321920c0005c8648300018bd2e980988078bb6026377e2ed9316800050f
noncomputable def c626t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 86917890) c626tl c626tr
noncomputable def c626S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0x177e003c3f171e2f7a5f17a62efa5c801900018000), (unpackWindows 4 3 5 0x26298b40048000), c626t⟩
theorem c626tl_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tl.values = true := by
  decide +kernel
theorem c626tr_closed : every (GhostNGram.checkLocal c626M c626S 2) c626tr.values = true := by
  decide +kernel
theorem c626t_closed : every (GhostNGram.checkLocal c626M c626S 2) c626t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 86917890) c626tl c626tr (by decide +kernel) c626tl_closed c626tr_closed
noncomputable def c626 : VerifiedNonhalting4 := ⟨c626M,
  GhostNGram.check_neverHalts c626M c626S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c626t_closed)⟩
noncomputable def c627M : Machine 4 := unpackMachine4 2231939217
noncomputable def c627tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf3f4f33dfccf40cfd3c307f0c1000c3c03000304333d
noncomputable def c627tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f030cc33333c3ccf33eff3f403020ccfbf33e
noncomputable def c627t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 64765) c627tl c627tr
noncomputable def c627S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c627t⟩
theorem c627tl_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tl.values = true := by
  decide +kernel
theorem c627tr_closed : every (GhostNGram.checkLocal c627M c627S 2) c627tr.values = true := by
  decide +kernel
theorem c627t_closed : every (GhostNGram.checkLocal c627M c627S 2) c627t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 64765) c627tl c627tr (by decide +kernel) c627tl_closed c627tr_closed
noncomputable def c627 : VerifiedNonhalting4 := ⟨c627M,
  GhostNGram.check_neverHalts c627M c627S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c627t_closed)⟩
noncomputable def c628M : Machine 4 := unpackMachine4 2231947217
noncomputable def c628tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3f3f40cfd0f3f4f0c1000c3c03000307f0c1
noncomputable def c628tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c33333c3cff33e00c08333e3ccf80c33
noncomputable def c628t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261373) c628tl c628tr
noncomputable def c628S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 4 3 2 0xfcf0c0), c628t⟩
theorem c628tl_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tl.values = true := by
  decide +kernel
theorem c628tr_closed : every (GhostNGram.checkLocal c628M c628S 2) c628tr.values = true := by
  decide +kernel
theorem c628t_closed : every (GhostNGram.checkLocal c628M c628S 2) c628t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261373) c628tl c628tr (by decide +kernel) c628tl_closed c628tr_closed
noncomputable def c628 : VerifiedNonhalting4 := ⟨c628M,
  GhostNGram.check_neverHalts c628M c628S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c628t_closed)⟩
noncomputable def c629M : Machine 4 := unpackMachine4 2231955217
noncomputable def c629tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x26fa35ad6e805e8d6b5ba26fa0dad6e805e836b5ba137a0dad6e89be801b5ba017a006d6e8000000006026f500001804de8000dba137a006d6e8
noncomputable def c629tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x9b8dadd514cded6b754409b806dd514cde36b754400b8dadd514cde000f4a40048f59bcd0000000c80400037512010000dd46e94004b759bcd
noncomputable def c629tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1338475468520) c629tll c629tlr
noncomputable def c629trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x44864834cde000143c00035ba8de0012d6ea3780000c86483026601eb2f8099b5bacbe026ed6b754400000643020001a890c080048dba8de
noncomputable def c629trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 10 0x26ed6ea99c00bb5baa47026e01ea99c09b8dbaa674cde36ea91c00b8dbaa470266dd45e4c004806499b0013a89266d337b5baa47
noncomputable def c629tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 41204856723) c629trl c629trr
noncomputable def c629t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3143294289) c629tl c629tr
noncomputable def c629S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xd6e86dd007a6ea2d6b46d6806dd44801900018000), (unpackWindows 6 3 5 0x9b8017026699bc0048000), c629t⟩
theorem c629tll_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tll.values = true := by
  decide +kernel
theorem c629tlr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tlr.values = true := by
  decide +kernel
theorem c629tl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1338475468520) c629tll c629tlr (by decide +kernel) c629tll_closed c629tlr_closed
theorem c629trl_closed : every (GhostNGram.checkLocal c629M c629S 2) c629trl.values = true := by
  decide +kernel
theorem c629trr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629trr.values = true := by
  decide +kernel
theorem c629tr_closed : every (GhostNGram.checkLocal c629M c629S 2) c629tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 41204856723) c629trl c629trr (by decide +kernel) c629trl_closed c629trr_closed
theorem c629t_closed : every (GhostNGram.checkLocal c629M c629S 2) c629t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3143294289) c629tl c629tr (by decide +kernel) c629tl_closed c629tr_closed
noncomputable def c629 : VerifiedNonhalting4 := ⟨c629M,
  GhostNGram.check_neverHalts c629M c629S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c629t_closed)⟩
noncomputable def c630M : Machine 4 := unpackMachine4 2238243257
noncomputable def c630tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xccf8f33e30c0bf0c100c0bc302c0307c30c00304030c000c3c03030c30f0c1
noncomputable def c630tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f33ffccf0333ff0f3fc03c3ccffcccc33333ccccfc33030cc3c33ff0ccf0f3
noncomputable def c630t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258878) c630tl c630tr
noncomputable def c630S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c630t⟩
theorem c630tl_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tl.values = true := by
  decide +kernel
theorem c630tr_closed : every (GhostNGram.checkLocal c630M c630S 2) c630tr.values = true := by
  decide +kernel
theorem c630t_closed : every (GhostNGram.checkLocal c630M c630S 2) c630t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258878) c630tl c630tr (by decide +kernel) c630tl_closed c630tr_closed
noncomputable def c630 : VerifiedNonhalting4 := ⟨c630M,
  GhostNGram.check_neverHalts c630M c630S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c630t_closed)⟩
noncomputable def c631M : Machine 4 := unpackMachine4 2238243457
noncomputable def c631tll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x2580033cf780096033cf3de0025c0037976c0007033de5db0001c3cf7976c0216000cf3d0008580cf3cf400000000000c0154ca000003002616000033d0008583cf3cf40
noncomputable def c631tlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0x1c5c33cf41e400213cf3de6125c5c000341e407170033d0790002433cf798400210cf3de61000000003100495530000de290098400cf798400093cf3de61
noncomputable def c631tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2578002988920) c631tll c631tlr
noncomputable def c631trl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 11 0x3de6c9032554c0000283c00090cf79b8600000f3de6e1800000c4189030097000d03578001c0cf40d5e0000000c4180800003cf79b260095400de6d38001c3cf40d5e
noncomputable def c631trr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 10 0xf40d85cc00090cf7986f00024f3de61bc00090d0361730008433d060dc00213cf418370002400c4546c00003de6dc270098400d060dc00090de6dc57
noncomputable def c631tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2564095529747) c631trl c631trr
noncomputable def c631t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 7796388253817) c631tl c631tr
noncomputable def c631S : GhostNGram.Certificate 4 := ⟨(unpackWindows 12 3 6 0x3cf7833de00378f3d00cf4000d03cf3c33cf0033c00c40000c0000), (unpackWindows 8 3 6 0x984002100970001c009549553000240000), c631t⟩
theorem c631tll_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tll.values = true := by
  decide +kernel
theorem c631tlr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tlr.values = true := by
  decide +kernel
theorem c631tl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2578002988920) c631tll c631tlr (by decide +kernel) c631tll_closed c631tlr_closed
theorem c631trl_closed : every (GhostNGram.checkLocal c631M c631S 2) c631trl.values = true := by
  decide +kernel
theorem c631trr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631trr.values = true := by
  decide +kernel
theorem c631tr_closed : every (GhostNGram.checkLocal c631M c631S 2) c631tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2564095529747) c631trl c631trr (by decide +kernel) c631trl_closed c631trr_closed
theorem c631t_closed : every (GhostNGram.checkLocal c631M c631S 2) c631t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 7796388253817) c631tl c631tr (by decide +kernel) c631tl_closed c631tr_closed
noncomputable def c631 : VerifiedNonhalting4 := ⟨c631M,
  GhostNGram.check_neverHalts c631M c631S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c631t_closed)⟩
noncomputable def c632M : Machine 4 := unpackMachine4 3457443217
noncomputable def c632tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c020c0b0c10008c020c0730100c0001c0040c1
noncomputable def c632tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3fcf3003cc0ff0ccf33fc0803330cff33
noncomputable def c632t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3842) c632tl c632tr
noncomputable def c632S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c632t⟩
theorem c632tl_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tl.values = true := by
  decide +kernel
theorem c632tr_closed : every (GhostNGram.checkLocal c632M c632S 1) c632tr.values = true := by
  decide +kernel
theorem c632t_closed : every (GhostNGram.checkLocal c632M c632S 1) c632t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3842) c632tl c632tr (by decide +kernel) c632tl_closed c632tr_closed
noncomputable def c632 : VerifiedNonhalting4 := ⟨c632M,
  GhostNGram.check_neverHalts c632M c632S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c632t_closed)⟩
noncomputable def c633M : Machine 4 := unpackMachine4 4737443217
noncomputable def c633t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03ff0ffccfc333ccfcf300cf302c30b00200c00c10c08c33
noncomputable def c633S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c633t⟩
theorem c633t_closed : every (GhostNGram.checkLocal c633M c633S 1) c633t.values = true := by
  decide +kernel
noncomputable def c633 : VerifiedNonhalting4 := ⟨c633M,
  GhostNGram.check_neverHalts c633M c633S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c633t_closed)⟩
noncomputable def c634M : Machine 4 := unpackMachine4 8580643237
noncomputable def c634tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0x3f07cc10f040c13c33f0c3304c0c0fc33f003c0030c0c3330c3c3c0c
noncomputable def c634tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccfffcff33f3cfc0ff0cc03330ccf0e0c0830efc38f33
noncomputable def c634t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c634tl c634tr
noncomputable def c634S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c634t⟩
theorem c634tl_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tl.values = true := by
  decide +kernel
theorem c634tr_closed : every (GhostNGram.checkLocal c634M c634S 1) c634tr.values = true := by
  decide +kernel
theorem c634t_closed : every (GhostNGram.checkLocal c634M c634S 1) c634t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c634tl c634tr (by decide +kernel) c634tl_closed c634tr_closed
noncomputable def c634 : VerifiedNonhalting4 := ⟨c634M,
  GhostNGram.check_neverHalts c634M c634S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c634t_closed)⟩
noncomputable def c635M : Machine 4 := unpackMachine4 8583843237
noncomputable def c635tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3023c08cc103070c1f30400c303033000c3030ccc3c0c
noncomputable def c635tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ffc3c00ffccfcf3303cc33f0cff0e0c38f0e00ccf33
noncomputable def c635t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c635tl c635tr
noncomputable def c635S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c635t⟩
theorem c635tl_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tl.values = true := by
  decide +kernel
theorem c635tr_closed : every (GhostNGram.checkLocal c635M c635S 1) c635tr.values = true := by
  decide +kernel
theorem c635t_closed : every (GhostNGram.checkLocal c635M c635S 1) c635t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c635tl c635tr (by decide +kernel) c635tl_closed c635tr_closed
noncomputable def c635 : VerifiedNonhalting4 := ⟨c635M,
  GhostNGram.check_neverHalts c635M c635S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c635t_closed)⟩
noncomputable def c636M : Machine 4 := unpackMachine4 8587043237
noncomputable def c636tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc30830ef304302030bc0c030733000c30303030cc1
noncomputable def c636tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3ff3333cfcf3f0cc333fc3803330ccf33
noncomputable def c636t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c636tl c636tr
noncomputable def c636S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c636t⟩
theorem c636tl_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tl.values = true := by
  decide +kernel
theorem c636tr_closed : every (GhostNGram.checkLocal c636M c636S 1) c636tr.values = true := by
  decide +kernel
theorem c636t_closed : every (GhostNGram.checkLocal c636M c636S 1) c636t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c636tl c636tr (by decide +kernel) c636tl_closed c636tr_closed
noncomputable def c636 : VerifiedNonhalting4 := ⟨c636M,
  GhostNGram.check_neverHalts c636M c636S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c636t_closed)⟩
noncomputable def c637M : Machine 4 := unpackMachine4 8590243237
noncomputable def c637tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf0c100c08f00c00304c0c1c30c3cc30000c30030f00c0c00c
noncomputable def c637tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff03ff00f0303f3c0f303ccf0f30cc380c330cccf300f
noncomputable def c637t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13058) c637tl c637tr
noncomputable def c637S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xccc00), (unpackWindows 4 3 2 0x3c3300), c637t⟩
theorem c637tl_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tl.values = true := by
  decide +kernel
theorem c637tr_closed : every (GhostNGram.checkLocal c637M c637S 2) c637tr.values = true := by
  decide +kernel
theorem c637t_closed : every (GhostNGram.checkLocal c637M c637S 2) c637t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13058) c637tl c637tr (by decide +kernel) c637tl_closed c637tr_closed
noncomputable def c637 : VerifiedNonhalting4 := ⟨c637M,
  GhostNGram.check_neverHalts c637M c637S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c637t_closed)⟩
noncomputable def c638M : Machine 4 := unpackMachine4 8596643237
noncomputable def c638tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cc10c0bc0c0304cc1ccc000c00c30300cc0c0c
noncomputable def c638tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ff33f3cfc0f30cfc333c3bf0e00ccf33
noncomputable def c638t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 782) c638tl c638tr
noncomputable def c638S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c638t⟩
theorem c638tl_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tl.values = true := by
  decide +kernel
theorem c638tr_closed : every (GhostNGram.checkLocal c638M c638S 1) c638tr.values = true := by
  decide +kernel
theorem c638t_closed : every (GhostNGram.checkLocal c638M c638S 1) c638t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 782) c638tl c638tr (by decide +kernel) c638tl_closed c638tr_closed
noncomputable def c638 : VerifiedNonhalting4 := ⟨c638M,
  GhostNGram.check_neverHalts c638M c638S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c638t_closed)⟩
noncomputable def c639M : Machine 4 := unpackMachine4 8603043237
noncomputable def c639tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x38c0ef3040020c0bc0c030733000c30303030cc1
noncomputable def c639tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3cf33fccfcf300ccc330c38f0efc3bc33
noncomputable def c639t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c639tl c639tr
noncomputable def c639S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c639t⟩
theorem c639tl_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tl.values = true := by
  decide +kernel
theorem c639tr_closed : every (GhostNGram.checkLocal c639M c639S 1) c639tr.values = true := by
  decide +kernel
theorem c639t_closed : every (GhostNGram.checkLocal c639M c639S 1) c639t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c639tl c639tr (by decide +kernel) c639tl_closed c639tr_closed
noncomputable def c639 : VerifiedNonhalting4 := ⟨c639M,
  GhostNGram.check_neverHalts c639M c639S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c639t_closed)⟩
noncomputable def c640M : Machine 4 := unpackMachine4 8606243237
noncomputable def c640tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0830e0304cc1f30400c303033000c3030ccc3c0c
noncomputable def c640tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3fcf3003cc0ff0ccf33fc3803330cff33
noncomputable def c640t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3854) c640tl c640tr
noncomputable def c640S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c640t⟩
theorem c640tl_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tl.values = true := by
  decide +kernel
theorem c640tr_closed : every (GhostNGram.checkLocal c640M c640S 1) c640tr.values = true := by
  decide +kernel
theorem c640t_closed : every (GhostNGram.checkLocal c640M c640S 1) c640t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3854) c640tl c640tr (by decide +kernel) c640tl_closed c640tr_closed
noncomputable def c640 : VerifiedNonhalting4 := ⟨c640M,
  GhostNGram.check_neverHalts c640M c640S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c640t_closed)⟩
noncomputable def c641M : Machine 4 := unpackMachine4 8615843237
noncomputable def c641tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8cc1f3043023033c0c00c3030ccc00c1
noncomputable def c641tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccfcf3f03fc33fcf803330ccf33
noncomputable def c641t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c641tl c641tr
noncomputable def c641S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c641t⟩
theorem c641tl_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tl.values = true := by
  decide +kernel
theorem c641tr_closed : every (GhostNGram.checkLocal c641M c641S 1) c641tr.values = true := by
  decide +kernel
theorem c641t_closed : every (GhostNGram.checkLocal c641M c641S 1) c641t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c641tl c641tr (by decide +kernel) c641tl_closed c641tr_closed
noncomputable def c641 : VerifiedNonhalting4 := ⟨c641M,
  GhostNGram.check_neverHalts c641M c641S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c641t_closed)⟩
noncomputable def c642M : Machine 4 := unpackMachine4 8619043237
noncomputable def c642tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xcc2f30bcc10304cc10c0800c303033000c3030ccc3c0c
noncomputable def c642tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff3cfc0f0c3fc333ccc0333cfbf3e30cff33
noncomputable def c642t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 830) c642tl c642tr
noncomputable def c642S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c642t⟩
theorem c642tl_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tl.values = true := by
  decide +kernel
theorem c642tr_closed : every (GhostNGram.checkLocal c642M c642S 1) c642tr.values = true := by
  decide +kernel
theorem c642t_closed : every (GhostNGram.checkLocal c642M c642S 1) c642t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 830) c642tl c642tr (by decide +kernel) c642tl_closed c642tr_closed
noncomputable def c642 : VerifiedNonhalting4 := ⟨c642M,
  GhostNGram.check_neverHalts c642M c642S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c642t_closed)⟩
noncomputable def c643M : Machine 4 := unpackMachine4 8622243237
noncomputable def c643tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf8cc1f3043023033c0c00c3030ccc00c1
noncomputable def c643tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ccf3f3cfc0ff0ccf33fcf803330cff33
noncomputable def c643t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3902) c643tl c643tr
noncomputable def c643S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c643t⟩
theorem c643tl_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tl.values = true := by
  decide +kernel
theorem c643tr_closed : every (GhostNGram.checkLocal c643M c643S 1) c643tr.values = true := by
  decide +kernel
theorem c643t_closed : every (GhostNGram.checkLocal c643M c643S 1) c643t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3902) c643tl c643tr (by decide +kernel) c643tl_closed c643tr_closed
noncomputable def c643 : VerifiedNonhalting4 := ⟨c643M,
  GhostNGram.check_neverHalts c643M c643S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c643t_closed)⟩
noncomputable def c644M : Machine 4 := unpackMachine4 8628643237
noncomputable def c644tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf3fc3c3f003fc3c0f0000c3c030003c003f0
noncomputable def c644tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0400c13c304ff0c00c30f30c03c300ccc
noncomputable def c644tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61452) c644tll c644tlr
noncomputable def c644tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 5 16 0xfff3ff0cffcf3cfff33c3ccf3f3fc03c33330fcf80c3303c080fc13ff0403020ccf83f33
noncomputable def c644t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62401) c644tl c644tr
noncomputable def c644S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcf0fc300), (unpackWindows 3 3 2 0xf0c0), c644t⟩
theorem c644tll_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tll.values = true := by
  decide +kernel
theorem c644tlr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tlr.values = true := by
  decide +kernel
theorem c644tl_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61452) c644tll c644tlr (by decide +kernel) c644tll_closed c644tlr_closed
theorem c644tr_closed : every (GhostNGram.checkLocal c644M c644S 2) c644tr.values = true := by
  decide +kernel
theorem c644t_closed : every (GhostNGram.checkLocal c644M c644S 2) c644t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62401) c644tl c644tr (by decide +kernel) c644tl_closed c644tr_closed
noncomputable def c644 : VerifiedNonhalting4 := ⟨c644M,
  GhostNGram.check_neverHalts c644M c644S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c644t_closed)⟩
noncomputable def c645M : Machine 4 := unpackMachine4 8635043237
noncomputable def c645tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x307c0c3c33f0cc3c33f000c3030ccc0c0c
noncomputable def c645tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f3e0f0833e3cf8302f304fc1ff040c2
noncomputable def c645tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3265) c645tll c645tlr
noncomputable def c645trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33300ccc33f0ccffe33fbcfe0ffbffe
noncomputable def c645trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcff03ff0ff33cff3fccccf3f3cfff3
noncomputable def c645tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3891) c645trl c645trr
noncomputable def c645t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c645tl c645tr
noncomputable def c645S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c645t⟩
theorem c645tll_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tll.values = true := by
  decide +kernel
theorem c645tlr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tlr.values = true := by
  decide +kernel
theorem c645tl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3265) c645tll c645tlr (by decide +kernel) c645tll_closed c645tlr_closed
theorem c645trl_closed : every (GhostNGram.checkLocal c645M c645S 1) c645trl.values = true := by
  decide +kernel
theorem c645trr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645trr.values = true := by
  decide +kernel
theorem c645tr_closed : every (GhostNGram.checkLocal c645M c645S 1) c645tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3891) c645trl c645trr (by decide +kernel) c645trl_closed c645trr_closed
theorem c645t_closed : every (GhostNGram.checkLocal c645M c645S 1) c645t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c645tl c645tr (by decide +kernel) c645tl_closed c645tr_closed
noncomputable def c645 : VerifiedNonhalting4 := ⟨c645M,
  GhostNGram.check_neverHalts c645M c645S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c645t_closed)⟩
noncomputable def c646M : Machine 4 := unpackMachine4 8638243237
noncomputable def c646tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30303f0cfc000cccc00f000c30300cc30f0
noncomputable def c646tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc1f3043c13f040c10c30f0cfc30cc1
noncomputable def c646tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c646tll c646tlr
noncomputable def c646trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xf3f0ccf33fccc0330cf8f3efcf8c33
noncomputable def c646trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fcf033cccff33cf0fffccc0ff03ff0f
noncomputable def c646tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15603) c646trl c646trr
noncomputable def c646t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c646tl c646tr
noncomputable def c646S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c646t⟩
theorem c646tll_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tll.values = true := by
  decide +kernel
theorem c646tlr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tlr.values = true := by
  decide +kernel
theorem c646tl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c646tll c646tlr (by decide +kernel) c646tll_closed c646tlr_closed
theorem c646trl_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trl.values = true := by
  decide +kernel
theorem c646trr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646trr.values = true := by
  decide +kernel
theorem c646tr_closed : every (GhostNGram.checkLocal c646M c646S 1) c646tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15603) c646trl c646trr (by decide +kernel) c646trl_closed c646trr_closed
theorem c646t_closed : every (GhostNGram.checkLocal c646M c646S 1) c646t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c646tl c646tr (by decide +kernel) c646tl_closed c646tr_closed
noncomputable def c646 : VerifiedNonhalting4 := ⟨c646M,
  GhostNGram.check_neverHalts c646M c646S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c646t_closed)⟩
noncomputable def c647M : Machine 4 := unpackMachine4 8577443257
noncomputable def c647tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x23008301cc040c1f03000100c000c3033001
noncomputable def c647tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3fcf3003cc0ff0ccf330c0803330cff33
noncomputable def c647t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c647tl c647tr
noncomputable def c647S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c647t⟩
theorem c647tl_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tl.values = true := by
  decide +kernel
theorem c647tr_closed : every (GhostNGram.checkLocal c647M c647S 1) c647tr.values = true := by
  decide +kernel
theorem c647t_closed : every (GhostNGram.checkLocal c647M c647S 1) c647t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c647tl c647tr (by decide +kernel) c647tl_closed c647tr_closed
noncomputable def c647 : VerifiedNonhalting4 := ⟨c647M,
  GhostNGram.check_neverHalts c647M c647S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c647t_closed)⟩
noncomputable def c648M : Machine 4 := unpackMachine4 8577443337
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03ff0ffccfc333ccfcf300cc0c10c08c0c00c000cf030c33
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 8577459357
noncomputable def c649tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0d000800dcc040c13034001c004c0c00c000cf030301
noncomputable def c649tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0ff3cc00f303fc333ccc033f00830230cff33
noncomputable def c649t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c649tl c649tr
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c649t⟩
theorem c649tl_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tl.values = true := by
  decide +kernel
theorem c649tr_closed : every (GhostNGram.checkLocal c649M c649S 1) c649tr.values = true := by
  decide +kernel
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c649tl c649tr (by decide +kernel) c649tl_closed c649tr_closed
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 8577467357
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30023037c0d00080c100c0c0cf03000d
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccfcf3f03fc33cc0803330ccf33
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 8577475357
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x302cc034f00dfc03400c1000c0f00cfc030300d
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c33333c3cff033f00cf30333c0cc0c33
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 2) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 2) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 8577491357
noncomputable def c652tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c0d030400d3037c0c00c000c3030001
noncomputable def c652tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccfcf3f03fc330c0803330ccf33
noncomputable def c652t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 2) c652tl c652tr
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c652t⟩
theorem c652tl_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tl.values = true := by
  decide +kernel
theorem c652tr_closed : every (GhostNGram.checkLocal c652M c652S 1) c652tr.values = true := by
  decide +kernel
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 2) c652tl c652tr (by decide +kernel) c652tl_closed c652tr_closed
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 8577499357
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x20034c0df03400100c0c0cf0300c1
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fcf3f03cf3300ccc33f0cff33
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 8577515357
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x800d3037c0df03000100c000c30300c1
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c00f303fc0f3ccff3300ccc33f0cfcf3
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 8577531357
noncomputable def c655tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf4c3d3c33f0c0307f303033c3000c0c303cc3c0c
noncomputable def c655tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0f3ccff33f3cc03330cfcfd03f4cfd0c0bc33
noncomputable def c655t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15421) c655tl c655tr
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c655t⟩
theorem c655tl_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tl.values = true := by
  decide +kernel
theorem c655tr_closed : every (GhostNGram.checkLocal c655M c655S 1) c655tr.values = true := by
  decide +kernel
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15421) c655tl c655tr (by decide +kernel) c655tl_closed c655tr_closed
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 8577547357
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300bc0230f7c3d00080010304c0c00c000cf03003d
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0ff3cc00f303fc333ccc0333c0bf0230cff33
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 8577555357
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fcf3f03cf3330cfc33fccc30230f7c3d03040303033c0c00f4033
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 8577571357
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3c3d00f4c3d0307ccc0c043c10330f0cfc30c0c00c00f0f030ccc
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccfffcff33f3cfc0ff0cc03330cc0023cf7f3d0c08f33
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 829) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 829) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 8577579357
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd03f4c3df0f4cfd0f07f0c0307c0c00c0c0c3c3003d
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0ff3cfff3fc3fc333ccc033fff430230cff33
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 8577595357
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf0f400200f40010304c3d3c33c0c0c3000c00c03303033f0c
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x333fccffc3fc0f3c3c0cff3cff3303cfc3300ccc333cccc0f
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 8580643377
noncomputable def c661tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0cc3c03f0cfc333000c30300cc00f0
noncomputable def c661tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff043c13f04cc13c33f0c0307cc1
noncomputable def c661tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15372) c661tll c661tlr
noncomputable def c661trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cff0e00cc30e0038c0ef038f0e
noncomputable def c661trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff33ccff33f3cfc0f
noncomputable def c661tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c661trl c661trr
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c661t⟩
theorem c661tll_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tll.values = true := by
  decide +kernel
theorem c661tlr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tlr.values = true := by
  decide +kernel
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15372) c661tll c661tlr (by decide +kernel) c661tll_closed c661tlr_closed
theorem c661trl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661trl.values = true := by
  decide +kernel
theorem c661trr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661trr.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c661trl c661trr (by decide +kernel) c661trl_closed c661trr_closed
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 8583843377
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c020c08002cc040c13008001c004c0c00c000cf030301
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0ff3cc00f303fc333ccc033303bc0e30cff33
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 1) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 1) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 8587043377
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xec008302cc080c100c0c0cf030002
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccfcf3f03fc33f03803330ccf33
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 8590243377
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00e0c03b300e3c03800c1000c0f00cfc0300302
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c33333c3cff033f00cf30333c0cc0c33
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49203) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 2) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 2) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49203) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 8596643377
noncomputable def c665tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0e0008302003bc0c00c000c30300c1
noncomputable def c665tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fcf3f03cf3300ccc33f0cff33
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c665t⟩
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tl.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 1) c665tr.values = true := by
  decide +kernel
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 1) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 8603043377
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x303830200380c100c0c0cf030002
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fcf3f03cf3300ccc33f0cff33
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15374) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15374) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 8606243377
noncomputable def c667tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0383020038c0ef0300c100c000c3030002
noncomputable def c667tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f003cc0ff03ff3330cfc333ccfcf3
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c667t⟩
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tl.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 1) c667tr.values = true := by
  decide +kernel
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 1) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 8615843377
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfbf0103043023007c0100c0c0cf030f01
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccfcf3f03fc33f0f803330ccf33
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 8619043377
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfc0803ef0083023c080c10008c0c00c000cf030c02
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3fcf3003cc0ff0ccf33f0f803330cff33
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 8622243377
noncomputable def c670t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3fcf3f03cf3330cfc33fccfc3e00f8c3e03040303033c0c0c08033
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c670t⟩
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  decide +kernel
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 8628643377
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf8c3e0f07ccc03043020330f0cfc30c0c00c00f0f030ccc
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03fcf3ffcff0f3cccc33f0cff3e0cf8f3e00cff33
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 8635043377
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff8cfef3fbc3e00f8c3e03f80c203043023c300303033c0cfc303c2
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccfffcfcf33fcfc0ffccc3333cccc33fff8033f0cccf3
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4094) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4094) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 8638243377
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30fbc3e0c080c1000803e3c33c0c0c3000c00c03303033f0c
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xccff33ff0ff03cf0f033c0f3f3ccf3330cfc33fcccc0f
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 8577443397
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc3cc0ff03fcf33ccff33003cc330c08033f0300300030c0c0307c33
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 8577459437
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0x3c33400c1f0037f03c000c3f0303c0f30001
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc03c33333c3cff033f000803023c0cc0c33
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258253) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258253) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 8577475437
noncomputable def c676tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ccd0c080c10334ccdfcc0c3c00c0c30f0c3c3c
noncomputable def c676tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x330ffc3f00ff03c30ffccfcf330cfc333ccc00f
noncomputable def c676t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c676tl c676tr
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c676t⟩
theorem c676tl_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tl.values = true := by
  decide +kernel
theorem c676tr_closed : every (GhostNGram.checkLocal c676M c676S 1) c676tr.values = true := by
  decide +kernel
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 1) c676t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c676tl c676tr (by decide +kernel) c676tl_closed c676tr_closed
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 8577491437
noncomputable def c677tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xccdfcf00c10cf0c3cf0f0f3c3fc0cf0f3c033000c3c30fcc3ff0
noncomputable def c677tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccfffcff33f3cfc0ff0cc03330cffcd0f34fcd0c08f33
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c677t⟩
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  decide +kernel
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 8577499437
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc34f0d0034c0df037c3c0007f3000c3c3030f00c1
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0f3ccff33f3cc03330cc0023337ccd0c0bc33
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16141) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16141) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 8577515437
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3337ccdf0f00c10337f3000f3c3000c0c303cc0c3c
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c3ff0ff3cfc0f0c3cf33fccfc3300ccc330ccccf3
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 8577571437
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc13ff3ffcf3f3f3c33f03fcf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcffc3fccfffcff33f3cfc0ff0cc03330cfffdf3f4ffd0c08f33
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 1) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 1) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 8577579437
noncomputable def c681tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3f43fd0f07f3c0304cfdf0f3ff030f3f3000c3c30f3c0f3c
noncomputable def c681tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0ff3cfff3fc3fc333ccc033fff430230cff33
noncomputable def c681t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c681tl c681tr
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c681t⟩
theorem c681tl_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tl.values = true := by
  decide +kernel
theorem c681tr_closed : every (GhostNGram.checkLocal c681M c681S 1) c681tr.values = true := by
  decide +kernel
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 1) c681t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c681tl c681tr (by decide +kernel) c681tl_closed c681tr_closed
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 8577595437
noncomputable def c682tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc3cf03fc3f3000c3c300cc0cf0
noncomputable def c682tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff4cfdf3f7f3cf0f033c3cf00c1
noncomputable def c682tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3132) c682tll c682tlr
noncomputable def c682trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf3ccf33fcccc33fff430200cfc33
noncomputable def c682trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3c3cf3f3cccfffcfc0ffc3fccf
noncomputable def c682tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1011) c682trl c682trr
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4093) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c682t⟩
theorem c682tll_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tll.values = true := by
  decide +kernel
theorem c682tlr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tlr.values = true := by
  decide +kernel
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3132) c682tll c682tlr (by decide +kernel) c682tll_closed c682tlr_closed
theorem c682trl_closed : every (GhostNGram.checkLocal c682M c682S 1) c682trl.values = true := by
  decide +kernel
theorem c682trr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682trr.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 1) c682tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1011) c682trl c682trr (by decide +kernel) c682trl_closed c682trr_closed
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 1) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4093) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 8580643457
noncomputable def c683tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3c3c0fc33f030f00f000c3030ccc30f0
noncomputable def c683tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3f07cc10f040c1fcf3c01fc04cc1
noncomputable def c683tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3900) c683tll c683tlr
noncomputable def c683trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30cff0e00cc30e0c08c0ef038f0e
noncomputable def c683trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff33ccff33f3cfc0f
noncomputable def c683tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c683trl c683trr
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c683t⟩
theorem c683tll_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tll.values = true := by
  decide +kernel
theorem c683tlr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tlr.values = true := by
  decide +kernel
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3900) c683tll c683tlr (by decide +kernel) c683tll_closed c683tlr_closed
theorem c683trl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683trl.values = true := by
  decide +kernel
theorem c683trr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683trr.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c683trl c683trr (by decide +kernel) c683trl_closed c683trr_closed
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 8583843457
noncomputable def c684tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc0203040023c04301cc07f013004001c004c3c00c003cf0f3c01
noncomputable def c684tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf03ff0f003ff33f3ccc0ff0cc03330ccc0e0c0800ef038f33
noncomputable def c684t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15362) c684tl c684tr
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c684t⟩
theorem c684tl_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tl.values = true := by
  decide +kernel
theorem c684tr_closed : every (GhostNGram.checkLocal c684M c684S 1) c684tr.values = true := by
  decide +kernel
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15362) c684tl c684tr (by decide +kernel) c684tl_closed c684tr_closed
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 8596643457
noncomputable def c685tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc08f01fc040c1f0f0c0100c003c30f3c01
noncomputable def c685tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3ff33f3cfc0f30cfc33303bc0e00ccf33
noncomputable def c685t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 14) c685tl c685tr
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c685t⟩
theorem c685tl_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tl.values = true := by
  decide +kernel
theorem c685tr_closed : every (GhostNGram.checkLocal c685M c685S 1) c685tr.values = true := by
  decide +kernel
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 14) c685tl c685tr (by decide +kernel) c685tl_closed c685tr_closed
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 8603043457
noncomputable def c686tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xe03040020c0bc0100c0c3cf0f3f01
noncomputable def c686tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccfcf3f03fc33f03803330ccf33
noncomputable def c686t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c686tl c686tr
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c686t⟩
theorem c686tl_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tl.values = true := by
  decide +kernel
theorem c686tr_closed : every (GhostNGram.checkLocal c686M c686S 1) c686tr.values = true := by
  decide +kernel
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c686tl c686tr (by decide +kernel) c686tl_closed c686tr_closed
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 8606243457
noncomputable def c687tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3020038f01fc040c1f0f0c0100c003c30f3c01
noncomputable def c687tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3fcf3003cc0ff0ccf33f03803330cff33
noncomputable def c687t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3086) c687tl c687tr
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c687t⟩
theorem c687tl_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tl.values = true := by
  decide +kernel
theorem c687tr_closed : every (GhostNGram.checkLocal c687M c687S 1) c687tr.values = true := by
  decide +kernel
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3086) c687tl c687tr (by decide +kernel) c687tl_closed c687tr_closed
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 8619043457
noncomputable def c688tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3023c08c02fc040c1f008c01f004c3c00c003cf0f0f01
noncomputable def c688tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3c0ffc3c00ffccfcf3303cc33f0cfc3e00f8c3e00ccf33
noncomputable def c688t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16130) c688tl c688tr
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c688t⟩
theorem c688tl_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tl.values = true := by
  decide +kernel
theorem c688tr_closed : every (GhostNGram.checkLocal c688M c688S 1) c688tr.values = true := by
  decide +kernel
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16130) c688tl c688tr (by decide +kernel) c688tl_closed c688tr_closed
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 8635043457
noncomputable def c689tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cc1f007f010304f3c00c0c3cf0f3f3c
noncomputable def c689tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33fbf3e03fbc3e0c083c230f8f3e
noncomputable def c689tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16321) c689tll c689tlr
noncomputable def c689trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3ccfc330ccc0330ff8ffefff8c33
noncomputable def c689trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xff3ff0ff33fff333cfcf33fcfc0f
noncomputable def c689tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16179) c689trl c689trr
noncomputable def c689t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c689tl c689tr
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c689t⟩
theorem c689tll_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tll.values = true := by
  decide +kernel
theorem c689tlr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tlr.values = true := by
  decide +kernel
theorem c689tl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16321) c689tll c689tlr (by decide +kernel) c689tll_closed c689tlr_closed
theorem c689trl_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trl.values = true := by
  decide +kernel
theorem c689trr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689trr.values = true := by
  decide +kernel
theorem c689tr_closed : every (GhostNGram.checkLocal c689M c689S 1) c689tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16179) c689trl c689trr (by decide +kernel) c689trl_closed c689trr_closed
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c689tl c689tr (by decide +kernel) c689tl_closed c689tr_closed
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 8638243457
noncomputable def c690tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc010cf0f3cfcf0c3c00c033000f3c3c
noncomputable def c690tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x30f830200f8cc13c07f010307cc1
noncomputable def c690tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15361) c690tll c690tlr
noncomputable def c690trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfccfc333ccc0330cf8f3efcf8c33
noncomputable def c690trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf33c0cf333cf0ff3ccc0ff03ff0f
noncomputable def c690tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 243) c690trl c690trr
noncomputable def c690t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c690tl c690tr
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c690t⟩
theorem c690tll_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tll.values = true := by
  decide +kernel
theorem c690tlr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tlr.values = true := by
  decide +kernel
theorem c690tl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15361) c690tll c690tlr (by decide +kernel) c690tll_closed c690tlr_closed
theorem c690trl_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trl.values = true := by
  decide +kernel
theorem c690trr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690trr.values = true := by
  decide +kernel
theorem c690tr_closed : every (GhostNGram.checkLocal c690M c690S 1) c690tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 243) c690trl c690trr (by decide +kernel) c690trl_closed c690trr_closed
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c690tl c690tr (by decide +kernel) c690tl_closed c690tr_closed
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 8577443477
noncomputable def c691tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0bc020c08f02f0f00c100c003c30f0c02
noncomputable def c691tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f003cc0ff03ff3330cfc333ccfcf3
noncomputable def c691t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c691tl c691tr
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c691t⟩
theorem c691tl_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tl.values = true := by
  decide +kernel
theorem c691tr_closed : every (GhostNGram.checkLocal c691M c691S 1) c691tr.values = true := by
  decide +kernel
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c691tl c691tr (by decide +kernel) c691tl_closed c691tr_closed
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 8577443537
noncomputable def c692tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ffc03043fc33f3cfc3ff0f3cfcf0c3c00c03f0f0f00fc
noncomputable def c692tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3cf33fcccc330c08033f0cfcf3
noncomputable def c692t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c692tl c692tr
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c692t⟩
theorem c692tl_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tl.values = true := by
  decide +kernel
theorem c692tr_closed : every (GhostNGram.checkLocal c692M c692S 1) c692tr.values = true := by
  decide +kernel
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c692tl c692tr (by decide +kernel) c692tl_closed c692tr_closed
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 8577459557
noncomputable def c693tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc337c00d0c334f0cdc000400c1000c0f03cfc0f0c00d
noncomputable def c693tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3f00f030cc33333c3ccf033f000803020c0cff033
noncomputable def c693t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49154) c693tl c693tr
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 6 3 2 0xfcf0fc300), c693t⟩
theorem c693tl_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tl.values = true := by
  decide +kernel
theorem c693tr_closed : every (GhostNGram.checkLocal c693M c693S 2) c693tr.values = true := by
  decide +kernel
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 2) c693t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49154) c693tl c693tr (by decide +kernel) c693tl_closed c693tr_closed
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 8577475557
noncomputable def c694tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30200cc0cd3337ccd30f3c3c00c0c30f0c00c1
noncomputable def c694tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3f30ff3cc00ff0ccf33fccf00f
noncomputable def c694t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c694tl c694tr
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c694t⟩
theorem c694tl_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tl.values = true := by
  decide +kernel
theorem c694tr_closed : every (GhostNGram.checkLocal c694M c694S 1) c694tr.values = true := by
  decide +kernel
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 1) c694t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c694tl c694tr (by decide +kernel) c694tl_closed c694tr_closed
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 8577491557
noncomputable def c695tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3337f3c03040cdf0f033c00c033030f0f3c
noncomputable def c695tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ffccfcf3f03fc330c0803330ccf33
noncomputable def c695t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15565) c695tl c695tr
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c695t⟩
theorem c695tl_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tl.values = true := by
  decide +kernel
theorem c695tr_closed : every (GhostNGram.checkLocal c695M c695S 1) c695tr.values = true := by
  decide +kernel
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15565) c695tl c695tr (by decide +kernel) c695tl_closed c695tr_closed
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 8577499557
noncomputable def c696tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3c37f0d3037c0d0c343010307c3c00c0c3c000400d
noncomputable def c696tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf03ff0f3ccff33f3cc03330cc0023337ccd0c0bc33
noncomputable def c696t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c696tl c696tr
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c696t⟩
theorem c696tl_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tl.values = true := by
  decide +kernel
theorem c696tr_closed : every (GhostNGram.checkLocal c696M c696S 1) c696tr.values = true := by
  decide +kernel
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c696tl c696tr (by decide +kernel) c696tl_closed c696tr_closed
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 8577515557
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xccccdf334302f0f00c100c003c30f00cd
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ffccccf3f0cc3333ccfcf3
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 8577531557
noncomputable def c698tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cfd03040fd33f4f3c00c0c3cf0f3f3c
noncomputable def c698tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fcf3f03cf3300ccc33f0cff33
noncomputable def c698t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 770) c698tl c698tr
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c698t⟩
theorem c698tl_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tl.values = true := by
  decide +kernel
theorem c698tr_closed : every (GhostNGram.checkLocal c698M c698S 1) c698tr.values = true := by
  decide +kernel
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 770) c698tl c698tr (by decide +kernel) c698tl_closed c698tr_closed
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 8577555557
noncomputable def c699tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30203f4cfdf3f7c3c00c003c30f00c1
noncomputable def c699tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f303fc0f3c3ff3330cfc333ccfcf3
noncomputable def c699t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c699tl c699tr
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c699t⟩
theorem c699tl_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tl.values = true := by
  decide +kernel
theorem c699tr_closed : every (GhostNGram.checkLocal c699M c699S 1) c699tr.values = true := by
  decide +kernel
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c699tl c699tr (by decide +kernel) c699tl_closed c699tr_closed
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 8577571557
noncomputable def c700tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfd0f07ffc03040fd0ff0f3cfcf0c3c00c03f0f0f0ffc
noncomputable def c700tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf33ffcff03fcf3ffcff0f3cccc33f0cc3023ff7ffd00cff33
noncomputable def c700t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c700tl c700tr
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c700t⟩
theorem c700tl_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tl.values = true := by
  decide +kernel
theorem c700tr_closed : every (GhostNGram.checkLocal c700M c700S 1) c700tr.values = true := by
  decide +kernel
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c700tl c700tr (by decide +kernel) c700tl_closed c700tr_closed
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 8577579557
noncomputable def c701tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xff4ffd03f4cfdf3f7f3c0307c3c00c0c3c3cf03c1
noncomputable def c701tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xf33ffcfffcfc0ffc3cf33fcccc330c08033f0cfcf3
noncomputable def c701t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16381) c701tl c701tr
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c701t⟩
theorem c701tl_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tl.values = true := by
  decide +kernel
theorem c701tr_closed : every (GhostNGram.checkLocal c701M c701S 1) c701tr.values = true := by
  decide +kernel
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 1) c701t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16381) c701tl c701tr (by decide +kernel) c701tl_closed c701tr_closed
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 8577595557
noncomputable def c702tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30200cccfd03040fdf3f433c3cf0c3c00c0330f0f3f3c
noncomputable def c702tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xfcfff3fccffc3cccf0f3c3f3ffcff33f0ccf33f3cfc0f
noncomputable def c702t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c702tl c702tr
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c702t⟩
theorem c702tl_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tl.values = true := by
  decide +kernel
theorem c702tr_closed : every (GhostNGram.checkLocal c702M c702S 1) c702tr.values = true := by
  decide +kernel
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c702tl c702tr (by decide +kernel) c702tl_closed c702tr_closed
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 8580643577
noncomputable def c703tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3cc203380c20304302330bc3c0cf303c00c003c30f333c
noncomputable def c703tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf0ffc3fc0f33cfcf30c3c3333cccc33f338033f0cff33
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c703t⟩
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tl.values = true := by
  decide +kernel
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 1) c703tr.values = true := by
  decide +kernel
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 1) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 8587043577
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcc338c00ef003830ce003070002000c0f03cfc0f00302
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xfc03c0c330ccccf0f3cc0ccf033fc338c033f00cff033
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 61646) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 7 3 2 0x3f3f30fc300), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 2) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 2) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 61646) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 8596643577
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc2033bf3c0304302f0f033c00c033030f0f3c
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3ff3333cfcf3f0cc333f33803330ccf33
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3278) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3278) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 8603043577
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30e3c3800e303bc0e030400200c0c3cf0f0302
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3c0ffc3cf33fccfcf300ccc330338ccef33bc33
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16142) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16142) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 8606243577
noncomputable def c707tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cce00cc0c20338ccef0f00c100c003c30f0302
noncomputable def c707tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3fc0f0c3cf0ffccccf3f0cc3333ccfcf3
noncomputable def c707t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c707tl c707tr
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c707t⟩
theorem c707tl_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tl.values = true := by
  decide +kernel
theorem c707tr_closed : every (GhostNGram.checkLocal c707M c707S 1) c707tr.values = true := by
  decide +kernel
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c707tl c707tr (by decide +kernel) c707tl_closed c707tr_closed
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 8612643577
noncomputable def c708tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfe030430203f8f3c00c0c3cf0f3f3c
noncomputable def c708tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3fcf3f03cf3300ccc33f0cff33
noncomputable def c708t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15614) c708tl c708tr
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c708t⟩
theorem c708tl_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tl.values = true := by
  decide +kernel
theorem c708tr_closed : every (GhostNGram.checkLocal c708M c708S 1) c708tr.values = true := by
  decide +kernel
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15614) c708tl c708tr (by decide +kernel) c708tl_closed c708tr_closed
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 8619043577
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3cfbf3e30f80c2f30bc3e0c080c1f008c3c00c003cf0f3f02
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3c3ff0f303ccf3f3cfc0f3ccfc330ccc03333fbcfe30cff33
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 254) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 254) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 8622243577
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cfe00cc0c203f8cfef0f00c100c003c30f0302
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3cc0ff03cf0ffccccf3f0cc3333ccfcf3
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 3 2 2 0xf30), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 8628643577
noncomputable def c711tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf3f80fe33f830203043c10f08ffcfcf03fcf0f00300fc0c3c3cf3ffc
noncomputable def c711tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xff3ff0ff33fff3f3ccff3f03ff330cccf3330ccffefff8033f0cccf3
noncomputable def c711t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1022) c711tl c711tr
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c711t⟩
theorem c711tl_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tl.values = true := by
  decide +kernel
theorem c711tr_closed : every (GhostNGram.checkLocal c711M c711S 1) c711tr.values = true := by
  decide +kernel
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1022) c711tl c711tr (by decide +kernel) c711tl_closed c711tr_closed
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 8635043577
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3ffbffef3f80fe33f83fe0c0bf3c0307c3c00c0c3c3cf03c2
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3ccfff3fc0f3fcfff3fc3ff3333cc33330cfc333ccfcf3
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 8638243577
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xc33f3f803303f83020308cfefcf033c3cf0c3c00c0330f0f00c1
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fcf0f3cfcf333fc0ffc3fccf3fcfcf30fcff330cccf3333cfff3
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part134
