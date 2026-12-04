import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part142
noncomputable def c578M : Machine 4 := unpackMachine4 23747107257
noncomputable def c578tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xcf0730103070c13330fcc00c0c0c3c33001
noncomputable def c578tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3fc3f203cc3f330c8332cc370cdcf34f32
noncomputable def c578t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12301) c578tl c578tr
noncomputable def c578S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c578t⟩
theorem c578tl_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tl.values = true := by
  decide +kernel
theorem c578tr_closed : every (GhostNGram.checkLocal c578M c578S 1) c578tr.values = true := by
  decide +kernel
theorem c578t_closed : every (GhostNGram.checkLocal c578M c578S 1) c578t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12301) c578tl c578tr (by decide +kernel) c578tl_closed c578tr_closed
noncomputable def c578 : VerifiedNonhalting4 := ⟨c578M,
  GhostNGram.check_neverHalts c578M c578S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c578t_closed)⟩
noncomputable def c579M : Machine 4 := unpackMachine4 23747115257
noncomputable def c579tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x300dc3073c1cc04fccc0040c13c33ff03033f3000c3c30f3c0ccc
noncomputable def c579tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0xff0fcc33f3ccc3f230cc0f33cc8c320ccb3cdc334ccd3f340f2
noncomputable def c579t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13069) c579tl c579tr
noncomputable def c579S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c579t⟩
theorem c579tl_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tl.values = true := by
  decide +kernel
theorem c579tr_closed : every (GhostNGram.checkLocal c579M c579S 1) c579tr.values = true := by
  decide +kernel
theorem c579t_closed : every (GhostNGram.checkLocal c579M c579S 1) c579t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13069) c579tl c579tr (by decide +kernel) c579tl_closed c579tr_closed
noncomputable def c579 : VerifiedNonhalting4 := ⟨c579M,
  GhostNGram.check_neverHalts c579M c579S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c579t_closed)⟩
noncomputable def c580M : Machine 4 := unpackMachine4 23747131257
noncomputable def c580tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xcf33330ccc3333ccccf3c3300c000c33030cc3c0330c
noncomputable def c580tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x333f4c03d30cf4c0fd00304c0c10ff333fcc30004ccc1
noncomputable def c580tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 209868) c580tll c580tlr
noncomputable def c580trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3fc803f20cfcb33f200cc8333233ff43032cc0cb3332
noncomputable def c580trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xcfff033fcccff03ffc00ffcffc80cf303fccc0ff
noncomputable def c580tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16370) c580trl c580trr
noncomputable def c580t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 50173) c580tl c580tr
noncomputable def c580S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 2 0xfcfcc3300), (unpackWindows 4 3 2 0xcc3300), c580t⟩
theorem c580tll_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tll.values = true := by
  decide +kernel
theorem c580tlr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tlr.values = true := by
  decide +kernel
theorem c580tl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 209868) c580tll c580tlr (by decide +kernel) c580tll_closed c580tlr_closed
theorem c580trl_closed : every (GhostNGram.checkLocal c580M c580S 2) c580trl.values = true := by
  decide +kernel
theorem c580trr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580trr.values = true := by
  decide +kernel
theorem c580tr_closed : every (GhostNGram.checkLocal c580M c580S 2) c580tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16370) c580trl c580trr (by decide +kernel) c580trl_closed c580trr_closed
theorem c580t_closed : every (GhostNGram.checkLocal c580M c580S 2) c580t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 50173) c580tl c580tr (by decide +kernel) c580tl_closed c580tr_closed
noncomputable def c580 : VerifiedNonhalting4 := ⟨c580M,
  GhostNGram.check_neverHalts c580M c580S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c580t_closed)⟩
noncomputable def c581M : Machine 4 := unpackMachine4 23747171257
noncomputable def c581tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30c10f073013f330010304c0c3c303f000c0cf03fc0ccc
noncomputable def c581tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff3cc83f203cf3fd30cb0fdc0f733d0ff4332
noncomputable def c581t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13249) c581tl c581tr
noncomputable def c581S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c581t⟩
theorem c581tl_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tl.values = true := by
  decide +kernel
theorem c581tr_closed : every (GhostNGram.checkLocal c581M c581S 1) c581tr.values = true := by
  decide +kernel
theorem c581t_closed : every (GhostNGram.checkLocal c581M c581S 1) c581t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13249) c581tl c581tr (by decide +kernel) c581tl_closed c581tr_closed
noncomputable def c581 : VerifiedNonhalting4 := ⟨c581M,
  GhostNGram.check_neverHalts c581M c581S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c581t_closed)⟩
noncomputable def c582M : Machine 4 := unpackMachine4 23747187257
noncomputable def c582tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xc0f733d03070c1cf04fccc004f0c00c0c0c3333301
noncomputable def c582tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffcff203cc3f33cc8cf2cff4c320cc83f2
noncomputable def c582t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12541) c582tl c582tr
noncomputable def c582S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c582t⟩
theorem c582tl_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tl.values = true := by
  decide +kernel
theorem c582tr_closed : every (GhostNGram.checkLocal c582M c582S 1) c582tr.values = true := by
  decide +kernel
theorem c582t_closed : every (GhostNGram.checkLocal c582M c582S 1) c582t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12541) c582tl c582tr (by decide +kernel) c582tl_closed c582tr_closed
noncomputable def c582 : VerifiedNonhalting4 := ⟨c582M,
  GhostNGram.check_neverHalts c582M c582S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c582t_closed)⟩
noncomputable def c583M : Machine 4 := unpackMachine4 25027051257
noncomputable def c583tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0xf3303cc0330f0cfc30cccf03000c30300f000c03300fc030c
noncomputable def c583tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30dcc3400d0f073c1c0373010307001ff300010c070c1
noncomputable def c583tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 4044) c583tll c583tlr
noncomputable def c583trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xf3c3ccf320ccb332fccb03230cb3cdc3343cd00cbc32
noncomputable def c583trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xffffffc3ff33ffcffcfffff303ff3f3f3cc3f33fcf0ff
noncomputable def c583tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c583trl c583trr
noncomputable def c583t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c583tl c583tr
noncomputable def c583S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 4 2 2 0xf3c0), c583t⟩
theorem c583tll_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tll.values = true := by
  decide +kernel
theorem c583tlr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tlr.values = true := by
  decide +kernel
theorem c583tl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 4044) c583tll c583tlr (by decide +kernel) c583tll_closed c583tlr_closed
theorem c583trl_closed : every (GhostNGram.checkLocal c583M c583S 1) c583trl.values = true := by
  decide +kernel
theorem c583trr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583trr.values = true := by
  decide +kernel
theorem c583tr_closed : every (GhostNGram.checkLocal c583M c583S 1) c583tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c583trl c583trr (by decide +kernel) c583trl_closed c583trr_closed
theorem c583t_closed : every (GhostNGram.checkLocal c583M c583S 1) c583t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c583tl c583tr (by decide +kernel) c583tl_closed c583tr_closed
noncomputable def c583 : VerifiedNonhalting4 := ⟨c583M,
  GhostNGram.check_neverHalts c583M c583S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c583t_closed)⟩
noncomputable def c584M : Machine 4 := unpackMachine4 25027067257
noncomputable def c584tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3f333f0cc0f3333ccc0c33330cc000c3300c0cc30f0cc
noncomputable def c584tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xc0c8c30df0c37003233304c00d3000400c130307c00d
noncomputable def c584tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 261324) c584tll c584tlr
noncomputable def c584trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x30fcfc0f3033cc03f3c03cb0cf200cc83332cccc8c0f3
noncomputable def c584trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xf33ffc0ff033fcccfffcfcc00ff0cfcf33f33cfccc0ff
noncomputable def c584tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 246771) c584trl c584trr
noncomputable def c584t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 208946) c584tl c584tr
noncomputable def c584S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 7 3 2 0x3f3f30fc300), c584t⟩
theorem c584tll_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tll.values = true := by
  decide +kernel
theorem c584tlr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tlr.values = true := by
  decide +kernel
theorem c584tl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 261324) c584tll c584tlr (by decide +kernel) c584tll_closed c584tlr_closed
theorem c584trl_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trl.values = true := by
  decide +kernel
theorem c584trr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584trr.values = true := by
  decide +kernel
theorem c584tr_closed : every (GhostNGram.checkLocal c584M c584S 2) c584tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 246771) c584trl c584trr (by decide +kernel) c584trl_closed c584trr_closed
theorem c584t_closed : every (GhostNGram.checkLocal c584M c584S 2) c584t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 208946) c584tl c584tr (by decide +kernel) c584tl_closed c584tr_closed
noncomputable def c584 : VerifiedNonhalting4 := ⟨c584M,
  GhostNGram.check_neverHalts c584M c584S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c584t_closed)⟩
noncomputable def c585M : Machine 4 := unpackMachine4 25027091257
noncomputable def c585tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc13333001cc04c0c00c0c300cc0f0c
noncomputable def c585tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3cc80f30fccc32c03730d0334332
noncomputable def c585t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12481) c585tl c585tr
noncomputable def c585S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 2 2 2 0x30), c585t⟩
theorem c585tl_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tl.values = true := by
  decide +kernel
theorem c585tr_closed : every (GhostNGram.checkLocal c585M c585S 1) c585tr.values = true := by
  decide +kernel
theorem c585t_closed : every (GhostNGram.checkLocal c585M c585S 1) c585t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12481) c585tl c585tr (by decide +kernel) c585tl_closed c585tr_closed
noncomputable def c585 : VerifiedNonhalting4 := ⟨c585M,
  GhostNGram.check_neverHalts c585M c585S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c585t_closed)⟩
noncomputable def c586M : Machine 4 := unpackMachine4 25027171257
noncomputable def c586tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x3070c13f33001cc04c0c3c303f000c0cf03fc0ccc
noncomputable def c586tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xfcc0ff0cc8f3203cc3fdcff733dcf0703dc3f4c32
noncomputable def c586t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 961) c586tl c586tr
noncomputable def c586S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 2 2 2 0x30), c586t⟩
theorem c586tl_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tl.values = true := by
  decide +kernel
theorem c586tr_closed : every (GhostNGram.checkLocal c586M c586S 1) c586tr.values = true := by
  decide +kernel
theorem c586t_closed : every (GhostNGram.checkLocal c586M c586S 1) c586t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 961) c586tl c586tr (by decide +kernel) c586tl_closed c586tr_closed
noncomputable def c586 : VerifiedNonhalting4 := ⟨c586M,
  GhostNGram.check_neverHalts c586M c586S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c586t_closed)⟩
noncomputable def c587M : Machine 4 := unpackMachine4 5830243277
noncomputable def c587tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xc0304c0c1fc333f30c3c33000c1ccc33f00c0cc30300c000c300303c030f30c
noncomputable def c587tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xf003800f3303c8f332fcccbc0f20ccc8c332f0cc80332300cbc032c0ccb3332
noncomputable def c587tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 245953) c587tll c587tlr
noncomputable def c587trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xcfcf33f33f3cc3cf3cf3cffcf3333cc0cf3c33ccf0f30c3cf30f3fc3cfccf3
noncomputable def c587trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xfccfff33c3ccf3333fcccfcf33fc30f0333f030ffcfcc030f30c3f0ccf
noncomputable def c587tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 62451) c587trl c587trr
noncomputable def c587t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196851) c587tl c587tr
noncomputable def c587S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c587t⟩
theorem c587tll_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tll.values = true := by
  decide +kernel
theorem c587tlr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tlr.values = true := by
  decide +kernel
theorem c587tl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 245953) c587tll c587tlr (by decide +kernel) c587tll_closed c587tlr_closed
theorem c587trl_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trl.values = true := by
  decide +kernel
theorem c587trr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587trr.values = true := by
  decide +kernel
theorem c587tr_closed : every (GhostNGram.checkLocal c587M c587S 2) c587tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 62451) c587trl c587trr (by decide +kernel) c587trl_closed c587trr_closed
theorem c587t_closed : every (GhostNGram.checkLocal c587M c587S 2) c587t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196851) c587tl c587tr (by decide +kernel) c587tl_closed c587tr_closed
noncomputable def c587 : VerifiedNonhalting4 := ⟨c587M,
  GhostNGram.check_neverHalts c587M c587S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c587t_closed)⟩
noncomputable def c588M : Machine 4 := unpackMachine4 8390243277
noncomputable def c588tlll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x93cd7035130000060d71a240093c0003513000090031141c0000000000c00f50a0000030000001835c0c0000097031141c
noncomputable def c588tllr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3d429160d7dc0f51660d7d1603d428360d7dc0f5167d1451603d45800d14580f5160d1451603d45914514580f51635f45160
noncomputable def c588tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269474838139232) c588tlll c588tllr
noncomputable def c588tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xf51835f60a403d40000d82924f50000360a400000000c4010003c360d5210000f458354840003df60d5210000035c0c401
noncomputable def c588tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x24f51f451616493d44514585900f51f451616493d40d14585900f5000d1616493d40034585900f503451616403d445145859
noncomputable def c588tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 162540367108137) c588tlrl c588tlrr
noncomputable def c588tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 269425404239728) c588tll c588tlr
noncomputable def c588trll : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0xf5000d858d802540000d31200950d7034c4893d400000a0e24f50d7d1616400000031070200001c0c41c0893d460d70a0e
noncomputable def c588trlr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3d14583548000f0d160d520093c34583548000f00360d5200f51145858d803d47d16163600f50d7d858d8024f00360d52
noncomputable def c588trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4209287501366) c588trll c588trlr
noncomputable def c588trrl : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x3107240c001a4583617200069f60d85c8024f35f60d520003df4583548024f7d160d520003cd7d83548001a0d836172
noncomputable def c588trrr : GhostNGram.LocalTree 4 := unpackTree4 3 6 4 8 0x183613dac00090034cf5300025c0d33d4c00007d835c3f00024360d70fc000045835c3f00025160d70fc00097d835c3f
noncomputable def c588trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 226712639) c588trrl c588trrr
noncomputable def c588tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 2539484745042) c588trl c588trr
noncomputable def c588t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 6 4209973155929) c588tl c588tr
noncomputable def c588S : GhostNGram.Certificate 4 := ⟨(unpackWindows 20 3 6 0x60d7d835c35f61f45845160345800360d7d17d14514510d14400d17d835160d0d835c0c400310d7030000c0000), (unpackWindows 6 3 6 0x24f5003d40093c000f000240000), c588t⟩
theorem c588tlll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlll.values = true := by
  decide +kernel
theorem c588tllr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tllr.values = true := by
  decide +kernel
theorem c588tll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269474838139232) c588tlll c588tllr (by decide +kernel) c588tlll_closed c588tllr_closed
theorem c588tlrl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlrl.values = true := by
  decide +kernel
theorem c588tlrr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlrr.values = true := by
  decide +kernel
theorem c588tlr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 162540367108137) c588tlrl c588tlrr (by decide +kernel) c588tlrl_closed c588tlrr_closed
theorem c588tl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 269425404239728) c588tll c588tlr (by decide +kernel) c588tll_closed c588tlr_closed
theorem c588trll_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trll.values = true := by
  decide +kernel
theorem c588trlr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trlr.values = true := by
  decide +kernel
theorem c588trl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4209287501366) c588trll c588trlr (by decide +kernel) c588trll_closed c588trlr_closed
theorem c588trrl_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trrl.values = true := by
  decide +kernel
theorem c588trrr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trrr.values = true := by
  decide +kernel
theorem c588trr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 226712639) c588trrl c588trrr (by decide +kernel) c588trrl_closed c588trrr_closed
theorem c588tr_closed : every (GhostNGram.checkLocal c588M c588S 2) c588tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 2539484745042) c588trl c588trr (by decide +kernel) c588trl_closed c588trr_closed
theorem c588t_closed : every (GhostNGram.checkLocal c588M c588S 2) c588t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 6 4209973155929) c588tl c588tr (by decide +kernel) c588tl_closed c588tr_closed
noncomputable def c588 : VerifiedNonhalting4 := ⟨c588M,
  GhostNGram.check_neverHalts c588M c588S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c588t_closed)⟩
noncomputable def c589M : Machine 4 := unpackMachine4 18630243277
noncomputable def c589tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf332fcccbc0c1f00c803320cc30f0cc000c30030fc03000c1
noncomputable def c589tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0xff3fff33f0f3fcfcff033cc33f3f0038f0f3fc3ccf33f
noncomputable def c589t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 49394) c589tl c589tr
noncomputable def c589S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 5 3 2 0x3f3c3f00), c589t⟩
theorem c589tl_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tl.values = true := by
  decide +kernel
theorem c589tr_closed : every (GhostNGram.checkLocal c589M c589S 2) c589tr.values = true := by
  decide +kernel
theorem c589t_closed : every (GhostNGram.checkLocal c589M c589S 2) c589t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 49394) c589tl c589tr (by decide +kernel) c589tl_closed c589tr_closed
noncomputable def c589 : VerifiedNonhalting4 := ⟨c589M,
  GhostNGram.check_neverHalts c589M c589S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c589t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part142
