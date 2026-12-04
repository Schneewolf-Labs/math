import SchneewolfMath.BusyBeaver.BB4Partition

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace SchneewolfMath.BusyBeaver.BB4.Part185
noncomputable def c648M : Machine 4 := unpackMachine4 16678599297
noncomputable def c648t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xc0ff3fe00fcfc20f0b3c20ff8ccdc3c4cf1c330030c0c00cc03c4c02
noncomputable def c648S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c648t⟩
theorem c648t_closed : every (GhostNGram.checkLocal c648M c648S 1) c648t.values = true := by
  decide +kernel
noncomputable def c648 : VerifiedNonhalting4 := ⟨c648M,
  GhostNGram.check_neverHalts c648M c648S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c648t_closed)⟩
noncomputable def c649M : Machine 4 := unpackMachine4 16678631297
noncomputable def c649t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3fe00fcc020f0833e03c4cf100c30300330ccd
noncomputable def c649S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c649t⟩
theorem c649t_closed : every (GhostNGram.checkLocal c649M c649S 1) c649t.values = true := by
  decide +kernel
noncomputable def c649 : VerifiedNonhalting4 := ⟨c649M,
  GhostNGram.check_neverHalts c649M c649S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c649t_closed)⟩
noncomputable def c650M : Machine 4 := unpackMachine4 16678663297
noncomputable def c650tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xcfd33c7cf1f0f7c3100c303003300f1
noncomputable def c650tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfcffefffbcfe30083c233f83fe
noncomputable def c650t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c650tl c650tr
noncomputable def c650S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c650t⟩
theorem c650tl_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tl.values = true := by
  decide +kernel
theorem c650tr_closed : every (GhostNGram.checkLocal c650M c650S 1) c650tr.values = true := by
  decide +kernel
theorem c650t_closed : every (GhostNGram.checkLocal c650M c650S 1) c650t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c650tl c650tr (by decide +kernel) c650tl_closed c650tr_closed
noncomputable def c650 : VerifiedNonhalting4 := ⟨c650M,
  GhostNGram.check_neverHalts c650M c650S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c650t_closed)⟩
noncomputable def c651M : Machine 4 := unpackMachine4 16678671297
noncomputable def c651tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3f7cf1f0f4cfdf0c40f100c30300330cf1
noncomputable def c651tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0ff8ffefff8cfef0083c2f0fbcfe
noncomputable def c651t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c651tl c651tr
noncomputable def c651S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c651t⟩
theorem c651tl_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tl.values = true := by
  decide +kernel
theorem c651tr_closed : every (GhostNGram.checkLocal c651M c651S 1) c651tr.values = true := by
  decide +kernel
theorem c651t_closed : every (GhostNGram.checkLocal c651M c651S 1) c651t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c651tl c651tr (by decide +kernel) c651tl_closed c651tr_closed
noncomputable def c651 : VerifiedNonhalting4 := ⟨c651M,
  GhostNGram.check_neverHalts c651M c651S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c651t_closed)⟩
noncomputable def c652M : Machine 4 := unpackMachine4 16678679297
noncomputable def c652t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf0ffffe00fc3fef0083c23ffbcfdf3c4cfd03c4030c0c00cc33c4c02
noncomputable def c652S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c652t⟩
theorem c652t_closed : every (GhostNGram.checkLocal c652M c652S 1) c652t.values = true := by
  decide +kernel
noncomputable def c652 : VerifiedNonhalting4 := ⟨c652M,
  GhostNGram.check_neverHalts c652M c652S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c652t_closed)⟩
noncomputable def c653M : Machine 4 := unpackMachine4 16678695297
noncomputable def c653tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33c7c3df0c40f1c3c4ccc0f300cc00c3030c3333cc
noncomputable def c653tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x303f03fc3fecff803f3f08c3e30083c2cf08cfe
noncomputable def c653t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3325) c653tl c653tr
noncomputable def c653S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c653t⟩
theorem c653tl_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tl.values = true := by
  decide +kernel
theorem c653tr_closed : every (GhostNGram.checkLocal c653M c653S 1) c653tr.values = true := by
  decide +kernel
theorem c653t_closed : every (GhostNGram.checkLocal c653M c653S 1) c653t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3325) c653tl c653tr (by decide +kernel) c653tl_closed c653tr_closed
noncomputable def c653 : VerifiedNonhalting4 := ⟨c653M,
  GhostNGram.check_neverHalts c653M c653S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c653t_closed)⟩
noncomputable def c654M : Machine 4 := unpackMachine4 16678703297
noncomputable def c654tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcfdf3f4cf10fc7c3d0f33c3100c303003300f1
noncomputable def c654tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3fe3ff803f0f08c3e3ff7ffd3008cfe
noncomputable def c654t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c654tl c654tr
noncomputable def c654S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c654t⟩
theorem c654tl_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tl.values = true := by
  decide +kernel
theorem c654tr_closed : every (GhostNGram.checkLocal c654M c654S 1) c654tr.values = true := by
  decide +kernel
theorem c654t_closed : every (GhostNGram.checkLocal c654M c654S 1) c654t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c654tl c654tr (by decide +kernel) c654tl_closed c654tr_closed
noncomputable def c654 : VerifiedNonhalting4 := ⟨c654M,
  GhostNGram.check_neverHalts c654M c654S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c654t_closed)⟩
noncomputable def c655M : Machine 4 := unpackMachine4 16678711297
noncomputable def c655t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcc020f083fe03c4cf100c30300330cfd
noncomputable def c655S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 2 2 2 0x30), c655t⟩
theorem c655t_closed : every (GhostNGram.checkLocal c655M c655S 1) c655t.values = true := by
  decide +kernel
noncomputable def c655 : VerifiedNonhalting4 := ⟨c655M,
  GhostNGram.check_neverHalts c655M c655S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c655t_closed)⟩
noncomputable def c656M : Machine 4 := unpackMachine4 16678719297
noncomputable def c656tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30083c2f0f4cfdf3f40f133c40cc00c3030f0c7cf1
noncomputable def c656tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3ffbffe33fbcfe0ff803f
noncomputable def c656t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c656tl c656tr
noncomputable def c656S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c656t⟩
theorem c656tl_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tl.values = true := by
  decide +kernel
theorem c656tr_closed : every (GhostNGram.checkLocal c656M c656S 1) c656tr.values = true := by
  decide +kernel
theorem c656t_closed : every (GhostNGram.checkLocal c656M c656S 1) c656t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c656tl c656tr (by decide +kernel) c656tl_closed c656tr_closed
noncomputable def c656 : VerifiedNonhalting4 := ⟨c656M,
  GhostNGram.check_neverHalts c656M c656S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c656t_closed)⟩
noncomputable def c657M : Machine 4 := unpackMachine4 16681767297
noncomputable def c657t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfcffefffbcfef0f8cfe0ffbc02f3c4c0203c4030c0c00cc33c43c2
noncomputable def c657S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c657t⟩
theorem c657t_closed : every (GhostNGram.checkLocal c657M c657S 1) c657t.values = true := by
  decide +kernel
noncomputable def c657 : VerifiedNonhalting4 := ⟨c657M,
  GhostNGram.check_neverHalts c657M c657S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c657t_closed)⟩
noncomputable def c658M : Machine 4 := unpackMachine4 16812967297
noncomputable def c658tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x30c230080c233c40f1c3c7cf100c40ccc33000c00c3030c033031
noncomputable def c658tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3cff00fccff000cffefffbc030ffbfc2f0fb3c2f3083c23f0b3fe
noncomputable def c658t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3266) c658tl c658tr
noncomputable def c658S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c658t⟩
theorem c658tl_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tl.values = true := by
  decide +kernel
theorem c658tr_closed : every (GhostNGram.checkLocal c658M c658S 1) c658tr.values = true := by
  decide +kernel
theorem c658t_closed : every (GhostNGram.checkLocal c658M c658S 1) c658t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3266) c658tl c658tr (by decide +kernel) c658tl_closed c658tr_closed
noncomputable def c658 : VerifiedNonhalting4 := ⟨c658M,
  GhostNGram.check_neverHalts c658M c658S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c658t_closed)⟩
noncomputable def c659M : Machine 4 := unpackMachine4 17452967297
noncomputable def c659tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bcf1300bc02f0c40f100c30300330cf1
noncomputable def c659tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf3fc03ff0fccff3ffbffe33fbcfe0ffbc33
noncomputable def c659t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c659tl c659tr
noncomputable def c659S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c659t⟩
theorem c659tl_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tl.values = true := by
  decide +kernel
theorem c659tr_closed : every (GhostNGram.checkLocal c659M c659S 1) c659tr.values = true := by
  decide +kernel
theorem c659t_closed : every (GhostNGram.checkLocal c659M c659S 1) c659t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c659tl c659tr (by decide +kernel) c659tl_closed c659tr_closed
noncomputable def c659 : VerifiedNonhalting4 := ⟨c659M,
  GhostNGram.check_neverHalts c659M c659S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c659t_closed)⟩
noncomputable def c660M : Machine 4 := unpackMachine4 17708967297
noncomputable def c660tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30083c2c3c4cf1f3c4cccf3300cc00c3030c3300f1
noncomputable def c660tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x33ffcfff0cc03fc0ff3fe3ffbc3e3f0bfc20ffbffe
noncomputable def c660t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c660tl c660tr
noncomputable def c660S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c660t⟩
theorem c660tl_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tl.values = true := by
  decide +kernel
theorem c660tr_closed : every (GhostNGram.checkLocal c660M c660S 1) c660tr.values = true := by
  decide +kernel
theorem c660t_closed : every (GhostNGram.checkLocal c660M c660S 1) c660t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c660tl c660tr (by decide +kernel) c660tl_closed c660tr_closed
noncomputable def c660 : VerifiedNonhalting4 := ⟨c660M,
  GhostNGram.check_neverHalts c660M c660S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c660t_closed)⟩
noncomputable def c661M : Machine 4 := unpackMachine4 16691367297
noncomputable def c661tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc40f133c40cc00c30300fc03cc
noncomputable def c661tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3fe0f08c3e33f8ffe
noncomputable def c661t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c661tl c661tr
noncomputable def c661S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c661t⟩
theorem c661tl_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tl.values = true := by
  decide +kernel
theorem c661tr_closed : every (GhostNGram.checkLocal c661M c661S 1) c661tr.values = true := by
  decide +kernel
theorem c661t_closed : every (GhostNGram.checkLocal c661M c661S 1) c661t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c661tl c661tr (by decide +kernel) c661tl_closed c661tr_closed
noncomputable def c661 : VerifiedNonhalting4 := ⟨c661M,
  GhostNGram.check_neverHalts c661M c661S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c661t_closed)⟩
noncomputable def c662M : Machine 4 := unpackMachine4 16694575297
noncomputable def c662tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x28cd0e7d5d9000c39f56c60cd0e7d5d93312000e6668cd0003b3c0000000ca075648003999002839f58b20c80e7d62ca32039f58b2c930000180000000006018930000180000c000d8520cd0003b3c
noncomputable def c662tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1460073cf766ac000123d9060073cf705193eae1aa8cc80037ce64193eae1a8066000048f66ac01cfa980004faba1a019801cfa9b5648000302051801bf594cc4800030200000194c0a0cc80037ce
noncomputable def c662t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1719597989221) c662tl c662tr
noncomputable def c662S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 5 0x1cfa01cc0018000), (unpackWindows 13 3 5 0x519a8334cd5800a519083200a3190600ccd59266240030000), c662t⟩
theorem c662tl_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tl.values = true := by
  decide +kernel
theorem c662tr_closed : every (GhostNGram.checkLocal c662M c662S 2) c662tr.values = true := by
  decide +kernel
theorem c662t_closed : every (GhostNGram.checkLocal c662M c662S 2) c662t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1719597989221) c662tl c662tr (by decide +kernel) c662tl_closed c662tr_closed
noncomputable def c662 : VerifiedNonhalting4 := ⟨c662M,
  GhostNGram.check_neverHalts c662M c662S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c662t_closed)⟩
noncomputable def c663M : Machine 4 := unpackMachine4 16694591297
noncomputable def c663tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30083f103343cd0f300f100c30300330cf1
noncomputable def c663tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff803f03fccfe00f8c3e03f83fe
noncomputable def c663t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c663tl c663tr
noncomputable def c663S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c663t⟩
theorem c663tl_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tl.values = true := by
  decide +kernel
theorem c663tr_closed : every (GhostNGram.checkLocal c663M c663S 1) c663tr.values = true := by
  decide +kernel
theorem c663t_closed : every (GhostNGram.checkLocal c663M c663S 1) c663t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c663tl c663tr (by decide +kernel) c663tl_closed c663tr_closed
noncomputable def c663 : VerifiedNonhalting4 := ⟨c663M,
  GhostNGram.check_neverHalts c663M c663S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c663t_closed)⟩
noncomputable def c664M : Machine 4 := unpackMachine4 16694599297
noncomputable def c664tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3cd33c43f103343cc00c303003300f1
noncomputable def c664tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3fe0f08c3e33f8ffe
noncomputable def c664t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c664tl c664tr
noncomputable def c664S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c664t⟩
theorem c664tl_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tl.values = true := by
  decide +kernel
theorem c664tr_closed : every (GhostNGram.checkLocal c664M c664S 1) c664tr.values = true := by
  decide +kernel
theorem c664t_closed : every (GhostNGram.checkLocal c664M c664S 1) c664t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c664tl c664tr (by decide +kernel) c664tl_closed c664tr_closed
noncomputable def c664 : VerifiedNonhalting4 := ⟨c664M,
  GhostNGram.check_neverHalts c664M c664S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c664t_closed)⟩
noncomputable def c665M : Machine 4 := unpackMachine4 16694615297
noncomputable def c665tll : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xc26cb8f16e000b2e3c5b8726cb8f16e1c9b0e3c5b8c26cbafdcd000b0e3c5b8c26c38f16e000b2ebf734726c3afdcd309b0ebf734000c000dc500000000180724c00006030930000180002c3afdcd1c9b2ebf734
noncomputable def c665tlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x1c992ebf6e172643afdb870990ebf6e133931e2eb640032ebf6b900011e2eb66584c78bad99612000ea6400000032813392000ea67099478bc44c264000f111c99478bc44000d1e2dd500030ebf6b9
noncomputable def c665tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1965215988804) c665tll c665tlr
noncomputable def c665trl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x2584d7edb4a4cb1c5d7e98ce4d7edb4a4cb001d7e9800057edb1a019c01d7e980677175fa600000194c08ce4800030296120000c081677171e6d059c01c79b53670071e6d4d9dc5c79b40007175302
noncomputable def c665trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 15 0x13677175dff4d9c01d77fc1677175dff4cb0b8f12bd32c0e3c4af019cb8f12bc1670075dff4cb0000123e584f171972019c000123e5848071972b3b71e2e358ce480719723393c5c65c80670e3c4af
noncomputable def c665tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3087410411734) c665trl c665trr
noncomputable def c665t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3339654526689) c665tl c665tr
noncomputable def c665S : GhostNGram.Certificate 4 := ⟨(unpackWindows 11 3 5 0xbafc75fae3c1c79c5d403af17100e31e2c0018000), (unpackWindows 13 3 5 0x2658c26ce4d800b613272649b3816700ce961267240030000), c665t⟩
theorem c665tll_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tll.values = true := by
  decide +kernel
theorem c665tlr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tlr.values = true := by
  decide +kernel
theorem c665tl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1965215988804) c665tll c665tlr (by decide +kernel) c665tll_closed c665tlr_closed
theorem c665trl_closed : every (GhostNGram.checkLocal c665M c665S 2) c665trl.values = true := by
  decide +kernel
theorem c665trr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665trr.values = true := by
  decide +kernel
theorem c665tr_closed : every (GhostNGram.checkLocal c665M c665S 2) c665tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3087410411734) c665trl c665trr (by decide +kernel) c665trl_closed c665trr_closed
theorem c665t_closed : every (GhostNGram.checkLocal c665M c665S 2) c665t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3339654526689) c665tl c665tr (by decide +kernel) c665tl_closed c665tr_closed
noncomputable def c665 : VerifiedNonhalting4 := ⟨c665M,
  GhostNGram.check_neverHalts c665M c665S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c665t_closed)⟩
noncomputable def c666M : Machine 4 := unpackMachine4 16694631297
noncomputable def c666tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x3340f133c43f10fc00cc00c303003c03cc
noncomputable def c666tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffcffe00fc0ff30f8cfe30083020f083fe
noncomputable def c666t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 973) c666tl c666tr
noncomputable def c666S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c666t⟩
theorem c666tl_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tl.values = true := by
  decide +kernel
theorem c666tr_closed : every (GhostNGram.checkLocal c666M c666S 1) c666tr.values = true := by
  decide +kernel
theorem c666t_closed : every (GhostNGram.checkLocal c666M c666S 1) c666t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 973) c666tl c666tr (by decide +kernel) c666tl_closed c666tr_closed
noncomputable def c666 : VerifiedNonhalting4 := ⟨c666M,
  GhostNGram.check_neverHalts c666M c666S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c666t_closed)⟩
noncomputable def c667M : Machine 4 := unpackMachine4 16694655297
noncomputable def c667tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa336000ecf000a757162c002839f58b00030003614000000006018930000180b24c000060000a457162c
noncomputable def c667tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x3312000e66776d8e7db3c0000000ca0776df571b3ca33715c6cf376dc571b3ca337d5c6cf28cd8e7db3c
noncomputable def c667tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3808964918076) c667tlll c667tllr
noncomputable def c667tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa33639f57668cdf5715d9ddb7d5c57668cdc5715d9002915c56c400a75715b1000c39f56c776dc5715d9
noncomputable def c667tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x66ed3ebf796dbb2e2fde505193ebf7941462e2fde5051801bf7959bb006fde5b6ec01bf7959bb2e2fde5
noncomputable def c667tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3808980096473) c667tlrl c667tlrr
noncomputable def c667tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3806548998553) c667tll c667tlr
noncomputable def c667trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xa33315c5eb99bb0073ea6b6ec01cfa980004faba1a33120000c0b764800030200000194c080660073ea6
noncomputable def c667trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0x518b8ae3bb76c80037ce0000b8ae94b76c8e7d7aea333d5c5ebb76cf5717aea33239f5eba8cc80037ce
noncomputable def c667trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3808769284014) c667trll c667trlr
noncomputable def c667trr : GhostNGram.LocalTree 4 := unpackTree4 3 5 5 16 0xb6ec01cf3dc1460073cf766ec01cf3dd9bb4fabcc7b6ecb8af31c1464fabcc7b6ed3eaf31c1462e2bcc766ec000123edbb000048fb6ed3eae3badbb2e2b8ee05193eae3b99bb4fab8ee0198000123d9bb2e2bcc7
noncomputable def c667tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1768232761582) c667trl c667trr
noncomputable def c667t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3142657441253) c667tl c667tr
noncomputable def c667S : GhostNGram.Certificate 4 := ⟨(unpackWindows 8 3 5 0x1cfa01cfab8c5719f56b8ac0018000), (unpackWindows 11 3 5 0x1bb6e8cddb7666ec005014600ccdd9266240030000), c667t⟩
theorem c667tlll_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tlll.values = true := by
  decide +kernel
theorem c667tllr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tllr.values = true := by
  decide +kernel
theorem c667tll_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3808964918076) c667tlll c667tllr (by decide +kernel) c667tlll_closed c667tllr_closed
theorem c667tlrl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tlrl.values = true := by
  decide +kernel
theorem c667tlrr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tlrr.values = true := by
  decide +kernel
theorem c667tlr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3808980096473) c667tlrl c667tlrr (by decide +kernel) c667tlrl_closed c667tlrr_closed
theorem c667tl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3806548998553) c667tll c667tlr (by decide +kernel) c667tll_closed c667tlr_closed
theorem c667trll_closed : every (GhostNGram.checkLocal c667M c667S 2) c667trll.values = true := by
  decide +kernel
theorem c667trlr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667trlr.values = true := by
  decide +kernel
theorem c667trl_closed : every (GhostNGram.checkLocal c667M c667S 2) c667trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3808769284014) c667trll c667trlr (by decide +kernel) c667trll_closed c667trlr_closed
theorem c667trr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667trr.values = true := by
  decide +kernel
theorem c667tr_closed : every (GhostNGram.checkLocal c667M c667S 2) c667tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1768232761582) c667trl c667trr (by decide +kernel) c667trl_closed c667trr_closed
theorem c667t_closed : every (GhostNGram.checkLocal c667M c667S 2) c667t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3142657441253) c667tl c667tr (by decide +kernel) c667tl_closed c667tr_closed
noncomputable def c667 : VerifiedNonhalting4 := ⟨c667M,
  GhostNGram.check_neverHalts c667M c667S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c667t_closed)⟩
noncomputable def c668M : Machine 4 := unpackMachine4 16694663297
noncomputable def c668tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x33f7cfdf0f43f130f40fd33c7c3103c40cc00c30300f33cf1
noncomputable def c668tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0fffffe0ff8ffe00fcc3e33f8c023ff7ffd0f0bcfe
noncomputable def c668t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c668tl c668tr
noncomputable def c668S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c668t⟩
theorem c668tl_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tl.values = true := by
  decide +kernel
theorem c668tr_closed : every (GhostNGram.checkLocal c668M c668S 1) c668tr.values = true := by
  decide +kernel
theorem c668t_closed : every (GhostNGram.checkLocal c668M c668S 1) c668t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c668tl c668tr (by decide +kernel) c668tl_closed c668tr_closed
noncomputable def c668 : VerifiedNonhalting4 := ⟨c668M,
  GhostNGram.check_neverHalts c668M c668S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c668t_closed)⟩
noncomputable def c669M : Machine 4 := unpackMachine4 16694671297
noncomputable def c669tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd33c43f103f43cc00c303003300f1
noncomputable def c669tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3fe0f08c3e33f8ffe
noncomputable def c669t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c669tl c669tr
noncomputable def c669S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c669t⟩
theorem c669tl_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tl.values = true := by
  decide +kernel
theorem c669tr_closed : every (GhostNGram.checkLocal c669M c669S 1) c669tr.values = true := by
  decide +kernel
theorem c669t_closed : every (GhostNGram.checkLocal c669M c669S 1) c669t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c669tl c669tr (by decide +kernel) c669tl_closed c669tr_closed
noncomputable def c669 : VerifiedNonhalting4 := ⟨c669M,
  GhostNGram.check_neverHalts c669M c669S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c669t_closed)⟩
noncomputable def c670M : Machine 4 := unpackMachine4 16694679297
noncomputable def c670tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xf00bffd30083fd33f7cfd3ff43f133c7cf10f30030c0c00cc03c40fd
noncomputable def c670tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccfff0fc0fff3fc03f3ffbffef3f8c3ef0f8cfe0ff8c3f
noncomputable def c670t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c670tl c670tr
noncomputable def c670S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c670t⟩
theorem c670tl_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tl.values = true := by
  decide +kernel
theorem c670tr_closed : every (GhostNGram.checkLocal c670M c670S 1) c670tr.values = true := by
  decide +kernel
theorem c670t_closed : every (GhostNGram.checkLocal c670M c670S 1) c670t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c670tl c670tr (by decide +kernel) c670tl_closed c670tr_closed
noncomputable def c670 : VerifiedNonhalting4 := ⟨c670M,
  GhostNGram.check_neverHalts c670M c670S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c670t_closed)⟩
noncomputable def c671M : Machine 4 := unpackMachine4 16694695297
noncomputable def c671tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfd03c4cf10fc40cc00c30300fc03cc
noncomputable def c671tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3ff803f03fccfe30083c230f83fe
noncomputable def c671t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1021) c671tl c671tr
noncomputable def c671S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c671t⟩
theorem c671tl_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tl.values = true := by
  decide +kernel
theorem c671tr_closed : every (GhostNGram.checkLocal c671M c671S 1) c671tr.values = true := by
  decide +kernel
theorem c671t_closed : every (GhostNGram.checkLocal c671M c671S 1) c671t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1021) c671tl c671tr (by decide +kernel) c671tl_closed c671tr_closed
noncomputable def c671 : VerifiedNonhalting4 := ⟨c671M,
  GhostNGram.check_neverHalts c671M c671S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c671t_closed)⟩
noncomputable def c672M : Machine 4 := unpackMachine4 16694703297
noncomputable def c672tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd33c43f103f43cc00c303003300f1
noncomputable def c672tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3fe0f08c3e33f8ffe
noncomputable def c672t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c672tl c672tr
noncomputable def c672S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c672t⟩
theorem c672tl_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tl.values = true := by
  decide +kernel
theorem c672tr_closed : every (GhostNGram.checkLocal c672M c672S 1) c672tr.values = true := by
  decide +kernel
theorem c672t_closed : every (GhostNGram.checkLocal c672M c672S 1) c672t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c672tl c672tr (by decide +kernel) c672tl_closed c672tr_closed
noncomputable def c672 : VerifiedNonhalting4 := ⟨c672M,
  GhostNGram.check_neverHalts c672M c672S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c672t_closed)⟩
noncomputable def c673M : Machine 4 := unpackMachine4 16694711297
noncomputable def c673tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fd33c43f103f43cc00c303003300f1
noncomputable def c673tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3fe0f08c3e33f8ffe
noncomputable def c673t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3074) c673tl c673tr
noncomputable def c673S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c673t⟩
theorem c673tl_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tl.values = true := by
  decide +kernel
theorem c673tr_closed : every (GhostNGram.checkLocal c673M c673S 1) c673tr.values = true := by
  decide +kernel
theorem c673t_closed : every (GhostNGram.checkLocal c673M c673S 1) c673t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3074) c673tl c673tr (by decide +kernel) c673tl_closed c673tr_closed
noncomputable def c673 : VerifiedNonhalting4 := ⟨c673M,
  GhostNGram.check_neverHalts c673M c673S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c673t_closed)⟩
noncomputable def c674M : Machine 4 := unpackMachine4 16697767297
noncomputable def c674t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3fe03f8cfe3ff83c233c4c020f30030c0c00cc03c4c3e
noncomputable def c674S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c674t⟩
theorem c674t_closed : every (GhostNGram.checkLocal c674M c674S 1) c674t.values = true := by
  decide +kernel
noncomputable def c674 : VerifiedNonhalting4 := ⟨c674M,
  GhostNGram.check_neverHalts c674M c674S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c674t_closed)⟩
noncomputable def c675M : Machine 4 := unpackMachine4 17084967297
noncomputable def c675tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0xce5800030200000194c0800000032810001d64ca04ce58003a99000dd64dc5000057ac99800000000601cb30000180000c000dc51cbd0075b74
noncomputable def c675tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 11 0x17ab00038d75eac0067ffc0030ebd63b5eac0027f1c06757ac5cf33963af74cb56f8000ce6d5a2000123b56f8000ca6019c01d7ab8067000058f
noncomputable def c675t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 52843266) c675tl c675tr
noncomputable def c675S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x75e8075eb275eb00018000), (unpackWindows 6 3 5 0x1cbd2f56019c672c0030000), c675t⟩
theorem c675tl_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tl.values = true := by
  decide +kernel
theorem c675tr_closed : every (GhostNGram.checkLocal c675M c675S 2) c675tr.values = true := by
  decide +kernel
theorem c675t_closed : every (GhostNGram.checkLocal c675M c675S 2) c675t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 52843266) c675tl c675tr (by decide +kernel) c675tl_closed c675tr_closed
noncomputable def c675 : VerifiedNonhalting4 := ⟨c675M,
  GhostNGram.check_neverHalts c675M c675S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c675t_closed)⟩
noncomputable def c676M : Machine 4 := unpackMachine4 17148967297
noncomputable def c676t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3f0c003f00ff80cc200f0803c30c3c40f31003c40f0c000c0c030003303002
noncomputable def c676S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0x3f3c3f00), (unpackWindows 2 3 2 0xc0), c676t⟩
theorem c676t_closed : every (GhostNGram.checkLocal c676M c676S 2) c676t.values = true := by
  decide +kernel
noncomputable def c676 : VerifiedNonhalting4 := ⟨c676M,
  GhostNGram.check_neverHalts c676M c676S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c676t_closed)⟩
noncomputable def c677M : Machine 4 := unpackMachine4 17404967297
noncomputable def c677tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xfccf3303cccf330cc00c30300330ccc
noncomputable def c677tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3fc20f0b3c23f0bcf103c70f133c4c02
noncomputable def c677tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16332) c677tll c677tlr
noncomputable def c677trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xff3fff83f3cfcf3fe33fbcfe0ff8ffe
noncomputable def c677trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffff3ff3fff0ff00ff03f03fc3ff
noncomputable def c677tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 16371) c677trl c677trr
noncomputable def c677t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3134) c677tl c677tr
noncomputable def c677S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 4 2 2 0xf3c0), c677t⟩
theorem c677tll_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tll.values = true := by
  decide +kernel
theorem c677tlr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tlr.values = true := by
  decide +kernel
theorem c677tl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16332) c677tll c677tlr (by decide +kernel) c677tll_closed c677tlr_closed
theorem c677trl_closed : every (GhostNGram.checkLocal c677M c677S 1) c677trl.values = true := by
  decide +kernel
theorem c677trr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677trr.values = true := by
  decide +kernel
theorem c677tr_closed : every (GhostNGram.checkLocal c677M c677S 1) c677tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 16371) c677trl c677trr (by decide +kernel) c677trl_closed c677trr_closed
theorem c677t_closed : every (GhostNGram.checkLocal c677M c677S 1) c677t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3134) c677tl c677tr (by decide +kernel) c677tl_closed c677tr_closed
noncomputable def c677 : VerifiedNonhalting4 := ⟨c677M,
  GhostNGram.check_neverHalts c677M c677S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c677t_closed)⟩
noncomputable def c678M : Machine 4 := unpackMachine4 17724967297
noncomputable def c678tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc0203c4cf10fc40cc00c30300fc03cc
noncomputable def c678tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fcffe30f8cfe0ff83f3
noncomputable def c678t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c678tl c678tr
noncomputable def c678S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c678t⟩
theorem c678tl_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tl.values = true := by
  decide +kernel
theorem c678tr_closed : every (GhostNGram.checkLocal c678M c678S 1) c678tr.values = true := by
  decide +kernel
theorem c678t_closed : every (GhostNGram.checkLocal c678M c678S 1) c678t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c678tl c678tr (by decide +kernel) c678tl_closed c678tr_closed
noncomputable def c678 : VerifiedNonhalting4 := ⟨c678M,
  GhostNGram.check_neverHalts c678M c678S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c678t_closed)⟩
noncomputable def c679M : Machine 4 := unpackMachine4 17788967297
noncomputable def c679tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3008cf10fc43cc00c303003300f1
noncomputable def c679tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fcffe30f8cfe0ff83f3
noncomputable def c679t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c679tl c679tr
noncomputable def c679S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c679t⟩
theorem c679tl_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tl.values = true := by
  decide +kernel
theorem c679tr_closed : every (GhostNGram.checkLocal c679M c679S 1) c679tr.values = true := by
  decide +kernel
theorem c679t_closed : every (GhostNGram.checkLocal c679M c679S 1) c679t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c679tl c679tr (by decide +kernel) c679tl_closed c679tr_closed
noncomputable def c679 : VerifiedNonhalting4 := ⟨c679M,
  GhostNGram.check_neverHalts c679M c679S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c679t_closed)⟩
noncomputable def c680M : Machine 4 := unpackMachine4 18003367297
noncomputable def c680tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xcf1c03c430f1333300cccc333000f1c0330cf30003300f30000c0c030c3cc0c0cc
noncomputable def c680tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3cff0f3f000fc30030cf0f003f00f38c3c20cf0803c2333c43cf1c0f0b03ce
noncomputable def c680t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 199921) c680tl c680tr
noncomputable def c680S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c680t⟩
theorem c680tl_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tl.values = true := by
  decide +kernel
theorem c680tr_closed : every (GhostNGram.checkLocal c680M c680S 2) c680tr.values = true := by
  decide +kernel
theorem c680t_closed : every (GhostNGram.checkLocal c680M c680S 2) c680t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 199921) c680tl c680tr (by decide +kernel) c680tl_closed c680tr_closed
noncomputable def c680 : VerifiedNonhalting4 := ⟨c680M,
  GhostNGram.check_neverHalts c680M c680S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c680t_closed)⟩
noncomputable def c681M : Machine 4 := unpackMachine4 18006567297
noncomputable def c681t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3c3000fc03ce0330803c20c00c0f31003c40f0c000c0c0300033030f1
noncomputable def c681S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0x3c3f00), (unpackWindows 2 3 2 0xc0), c681t⟩
theorem c681t_closed : every (GhostNGram.checkLocal c681M c681S 2) c681t.values = true := by
  decide +kernel
noncomputable def c681 : VerifiedNonhalting4 := ⟨c681M,
  GhostNGram.check_neverHalts c681M c681S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c681t_closed)⟩
noncomputable def c682M : Machine 4 := unpackMachine4 18035367297
noncomputable def c682tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x194c080006db33023396000ee84000000328100017db6666b158003ba1ae2a3bef1100030efb6b872ea3bef1122b4000018000000000601cb40000180000c000dc500035f6d74c
noncomputable def c682tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x175c0077aefc57001debbeb8a80038df019c3bed6ddcba80038df339601debbc067000058f5d62000163cce580004035d6201df6bb1588077daeac56000100f158800058f
noncomputable def c682t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 27649342894) c682tl c682tr
noncomputable def c682S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0xefb00ef7db40018000), (unpackWindows 11 3 5 0x18ae175c571572eb8ac575880ceac56672c0030000), c682t⟩
theorem c682tl_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tl.values = true := by
  decide +kernel
theorem c682tr_closed : every (GhostNGram.checkLocal c682M c682S 2) c682tr.values = true := by
  decide +kernel
theorem c682t_closed : every (GhostNGram.checkLocal c682M c682S 2) c682t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 27649342894) c682tl c682tr (by decide +kernel) c682tl_closed c682tr_closed
noncomputable def c682 : VerifiedNonhalting4 := ⟨c682M,
  GhostNGram.check_neverHalts c682M c682S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c682t_closed)⟩
noncomputable def c683M : Machine 4 := unpackMachine4 18048167297
noncomputable def c683tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f100c703103c40cc00c000cc0330cc
noncomputable def c683tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc003300f3c2c308cc20f08fc2
noncomputable def c683t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c683tl c683tr
noncomputable def c683S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c683t⟩
theorem c683tl_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tl.values = true := by
  decide +kernel
theorem c683tr_closed : every (GhostNGram.checkLocal c683M c683S 1) c683tr.values = true := by
  decide +kernel
theorem c683t_closed : every (GhostNGram.checkLocal c683M c683S 1) c683t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c683tl c683tr (by decide +kernel) c683tl_closed c683tr_closed
noncomputable def c683 : VerifiedNonhalting4 := ⟨c683M,
  GhostNGram.check_neverHalts c683M c683S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c683t_closed)⟩
noncomputable def c684M : Machine 4 := unpackMachine4 18112167297
noncomputable def c684t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc3c2cf08fc203c70f100c00ccc333002
noncomputable def c684S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c684t⟩
theorem c684t_closed : every (GhostNGram.checkLocal c684M c684S 1) c684t.values = true := by
  decide +kernel
noncomputable def c684 : VerifiedNonhalting4 := ⟨c684M,
  GhostNGram.check_neverHalts c684M c684S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c684t_closed)⟩
noncomputable def c685M : Machine 4 := unpackMachine4 18304167297
noncomputable def c685t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc003300c0f100c000c03303c2
noncomputable def c685S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c685t⟩
theorem c685t_closed : every (GhostNGram.checkLocal c685M c685S 1) c685t.values = true := by
  decide +kernel
noncomputable def c685 : VerifiedNonhalting4 := ⟨c685M,
  GhostNGram.check_neverHalts c685M c685S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c685t_closed)⟩
noncomputable def c686M : Machine 4 := unpackMachine4 18368175297
noncomputable def c686t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0f08c0303c4030033000d
noncomputable def c686S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c686t⟩
theorem c686t_closed : every (GhostNGram.checkLocal c686M c686S 1) c686t.values = true := by
  decide +kernel
noncomputable def c686 : VerifiedNonhalting4 := ⟨c686M,
  GhostNGram.check_neverHalts c686M c686S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c686t_closed)⟩
noncomputable def c687M : Machine 4 := unpackMachine4 18368183297
noncomputable def c687t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc0c20f0800300c40f100c000c033000d
noncomputable def c687S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c687t⟩
theorem c687t_closed : every (GhostNGram.checkLocal c687M c687S 1) c687t.values = true := by
  decide +kernel
noncomputable def c687 : VerifiedNonhalting4 := ⟨c687M,
  GhostNGram.check_neverHalts c687M c687S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c687t_closed)⟩
noncomputable def c688M : Machine 4 := unpackMachine4 18368191297
noncomputable def c688t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c2300c00d00c00cc03c4002
noncomputable def c688S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c688t⟩
theorem c688t_closed : every (GhostNGram.checkLocal c688M c688S 1) c688t.values = true := by
  decide +kernel
noncomputable def c688 : VerifiedNonhalting4 := ⟨c688M,
  GhostNGram.check_neverHalts c688M c688S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c688t_closed)⟩
noncomputable def c689M : Machine 4 := unpackMachine4 18368199297
noncomputable def c689t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc0c20f0800300c40f100c000c033000d
noncomputable def c689S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c689t⟩
theorem c689t_closed : every (GhostNGram.checkLocal c689M c689S 1) c689t.values = true := by
  decide +kernel
noncomputable def c689 : VerifiedNonhalting4 := ⟨c689M,
  GhostNGram.check_neverHalts c689M c689S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c689t_closed)⟩
noncomputable def c690M : Machine 4 := unpackMachine4 18368215297
noncomputable def c690t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0f08c0303c4030033000d
noncomputable def c690S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c690t⟩
theorem c690t_closed : every (GhostNGram.checkLocal c690M c690S 1) c690t.values = true := by
  decide +kernel
noncomputable def c690 : VerifiedNonhalting4 := ⟨c690M,
  GhostNGram.check_neverHalts c690M c690S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c690t_closed)⟩
noncomputable def c691M : Machine 4 := unpackMachine4 18368223297
noncomputable def c691t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc0c20f0800300c40f100c000c033000d
noncomputable def c691S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c691t⟩
theorem c691t_closed : every (GhostNGram.checkLocal c691M c691S 1) c691t.values = true := by
  decide +kernel
noncomputable def c691 : VerifiedNonhalting4 := ⟨c691M,
  GhostNGram.check_neverHalts c691M c691S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c691t_closed)⟩
noncomputable def c692M : Machine 4 := unpackMachine4 18368231297
noncomputable def c692t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c2300c00d00c00cc03c4002
noncomputable def c692S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c692t⟩
theorem c692t_closed : every (GhostNGram.checkLocal c692M c692S 1) c692t.values = true := by
  decide +kernel
noncomputable def c692 : VerifiedNonhalting4 := ⟨c692M,
  GhostNGram.check_neverHalts c692M c692S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c692t_closed)⟩
noncomputable def c693M : Machine 4 := unpackMachine4 18368239297
noncomputable def c693t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc0c20f0800300c40f100c000c033000d
noncomputable def c693S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c693t⟩
theorem c693t_closed : every (GhostNGram.checkLocal c693M c693S 1) c693t.values = true := by
  decide +kernel
noncomputable def c693 : VerifiedNonhalting4 := ⟨c693M,
  GhostNGram.check_neverHalts c693M c693S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c693t_closed)⟩
noncomputable def c694M : Machine 4 := unpackMachine4 18368295297
noncomputable def c694t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff000fc303f0c00c03c203f08f003000f400f100fc400cc000c000f000f30303d
noncomputable def c694S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c694t⟩
theorem c694t_closed : every (GhostNGram.checkLocal c694M c694S 2) c694t.values = true := by
  decide +kernel
noncomputable def c694 : VerifiedNonhalting4 := ⟨c694M,
  GhostNGram.check_neverHalts c694M c694S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c694t_closed)⟩
noncomputable def c695M : Machine 4 := unpackMachine4 18368303297
noncomputable def c695t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0f08c0303c4030033003d
noncomputable def c695S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c695t⟩
theorem c695t_closed : every (GhostNGram.checkLocal c695M c695S 1) c695t.values = true := by
  decide +kernel
noncomputable def c695 : VerifiedNonhalting4 := ⟨c695M,
  GhostNGram.check_neverHalts c695M c695S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c695t_closed)⟩
noncomputable def c696M : Machine 4 := unpackMachine4 18368311297
noncomputable def c696t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc0300fc0c20f0800300c40f100c000c033003d
noncomputable def c696S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c696t⟩
theorem c696t_closed : every (GhostNGram.checkLocal c696M c696S 1) c696t.values = true := by
  decide +kernel
noncomputable def c696 : VerifiedNonhalting4 := ⟨c696M,
  GhostNGram.check_neverHalts c696M c696S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c696t_closed)⟩
noncomputable def c697M : Machine 4 := unpackMachine4 18368319297
noncomputable def c697tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33d0cc40f100f40cc00c000c0c30031
noncomputable def c697tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x33f030ccc300fc3030f08003300cf03
noncomputable def c697t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c697tl c697tr
noncomputable def c697S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0x3c0), (unpackWindows 1 2 2 0x0), c697t⟩
theorem c697tl_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tl.values = true := by
  decide +kernel
theorem c697tr_closed : every (GhostNGram.checkLocal c697M c697S 1) c697tr.values = true := by
  decide +kernel
theorem c697t_closed : every (GhostNGram.checkLocal c697M c697S 1) c697t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c697tl c697tr (by decide +kernel) c697tl_closed c697tr_closed
noncomputable def c697 : VerifiedNonhalting4 := ⟨c697M,
  GhostNGram.check_neverHalts c697M c697S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c697t_closed)⟩
noncomputable def c698M : Machine 4 := unpackMachine4 18438567297
noncomputable def c698t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f0f0800e000c0f100080cc00c000c00c40c2
noncomputable def c698S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c698t⟩
theorem c698t_closed : every (GhostNGram.checkLocal c698M c698S 1) c698t.values = true := by
  decide +kernel
noncomputable def c698 : VerifiedNonhalting4 := ⟨c698M,
  GhostNGram.check_neverHalts c698M c698S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c698t_closed)⟩
noncomputable def c699M : Machine 4 := unpackMachine4 18451367297
noncomputable def c699t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0038c0303c403003303c2
noncomputable def c699S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c699t⟩
theorem c699t_closed : every (GhostNGram.checkLocal c699M c699S 1) c699t.values = true := by
  decide +kernel
noncomputable def c699 : VerifiedNonhalting4 := ⟨c699M,
  GhostNGram.check_neverHalts c699M c699S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c699t_closed)⟩
noncomputable def c700M : Machine 4 := unpackMachine4 18454567297
noncomputable def c700t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x300c03f0f0800e000c0f100080cc00c000c00c40c2
noncomputable def c700S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c700t⟩
theorem c700t_closed : every (GhostNGram.checkLocal c700M c700S 1) c700t.values = true := by
  decide +kernel
noncomputable def c700 : VerifiedNonhalting4 := ⟨c700M,
  GhostNGram.check_neverHalts c700M c700S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c700t_closed)⟩
noncomputable def c701M : Machine 4 := unpackMachine4 18483367297
noncomputable def c701t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xff000fc303f0c00c003e0c0f8f00300f0800f100fc400cc000c000f000f300fc2
noncomputable def c701S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 2 3 2 0xc0), c701t⟩
theorem c701t_closed : every (GhostNGram.checkLocal c701M c701S 2) c701t.values = true := by
  decide +kernel
noncomputable def c701 : VerifiedNonhalting4 := ⟨c701M,
  GhostNGram.check_neverHalts c701M c701S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c701t_closed)⟩
noncomputable def c702M : Machine 4 := unpackMachine4 18486567297
noncomputable def c702t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f00f8c0303c403003303c2
noncomputable def c702S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c702t⟩
theorem c702t_closed : every (GhostNGram.checkLocal c702M c702S 1) c702t.values = true := by
  decide +kernel
noncomputable def c702 : VerifiedNonhalting4 := ⟨c702M,
  GhostNGram.check_neverHalts c702M c702S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c702t_closed)⟩
noncomputable def c703M : Machine 4 := unpackMachine4 18624215297
noncomputable def c703tlll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24da80787a896aa00014300030003914aaaa01e1ea2aaa800050c00000000602aa48000180935200006024da800050c
noncomputable def c703tllr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x24da807853c01a587e34d016961f8d34aaaa01e14f00690078d34aaab87e1ea24dae1f87a896ab87e1ea01690078d34
noncomputable def c703tll : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2588389377960) c703tlll c703tllr
noncomputable def c703tlrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x15550003c2501a587e1fa016961f87e80000000ca0400b0f0f944aaab87e14f24dae1f853c96ab87e14f000b3f0f944
noncomputable def c703tlrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xd5543c3f1555550f0fc556d543c3f1540033f0f8c9d554000f094d268003c25b49a000f09400b3f0f8c9
noncomputable def c703tlr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1878242901029) c703tlrl c703tlrr
noncomputable def c703tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 2588389377340) c703tll c703tlr
noncomputable def c703trll : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0xd2d3f0fc55d554fc3f154d26bf0fc55b49afc3f1555553f0fc55b49a3c3f154d2d0f0fc55b4b43c3f155b553f0fc55
noncomputable def c703trlr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x16900786bfd554000120cd26800048301a40001a3d555000048300000194c0800061f1b1a000187c6d69b550000483
noncomputable def c703trl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3104522173525) c703trll c703trlr
noncomputable def c703trrl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 9 0x35550f0fae3b4b4000eb8d5550f0fae36d543c3eb8ed268003ae35554000eb8db550003ae3d554000eb8cd2d0003ae3
noncomputable def c703trrr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 8 0xb4b4fc3eb8ed26bf0fae334b4fc3eb8db553f0fae334b43c3eb8ed2d0f0fae35554fc3eb8f5553f0fae3
noncomputable def c703trr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 3102727011043) c703trrl c703trrr
noncomputable def c703tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 97007929023) c703trl c703trr
noncomputable def c703t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 903703755861) c703tl c703tr
noncomputable def c703S : GhostNGram.Certificate 4 := ⟨(unpackWindows 6 3 5 0x30fc00787e1e3c3c0018000), (unpackWindows 15 3 5 0x16968d2d001696ab26d6aaa82d201a56934d26eaaa6d54aaa80030000), c703t⟩
theorem c703tlll_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tlll.values = true := by
  decide +kernel
theorem c703tllr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tllr.values = true := by
  decide +kernel
theorem c703tll_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tll.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2588389377960) c703tlll c703tllr (by decide +kernel) c703tlll_closed c703tllr_closed
theorem c703tlrl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tlrl.values = true := by
  decide +kernel
theorem c703tlrr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tlrr.values = true := by
  decide +kernel
theorem c703tlr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tlr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1878242901029) c703tlrl c703tlrr (by decide +kernel) c703tlrl_closed c703tlrr_closed
theorem c703tl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 2588389377340) c703tll c703tlr (by decide +kernel) c703tll_closed c703tlr_closed
theorem c703trll_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trll.values = true := by
  decide +kernel
theorem c703trlr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trlr.values = true := by
  decide +kernel
theorem c703trl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3104522173525) c703trll c703trlr (by decide +kernel) c703trll_closed c703trlr_closed
theorem c703trrl_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trrl.values = true := by
  decide +kernel
theorem c703trrr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trrr.values = true := by
  decide +kernel
theorem c703trr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703trr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 3102727011043) c703trrl c703trrr (by decide +kernel) c703trrl_closed c703trrr_closed
theorem c703tr_closed : every (GhostNGram.checkLocal c703M c703S 2) c703tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 97007929023) c703trl c703trr (by decide +kernel) c703trl_closed c703trr_closed
theorem c703t_closed : every (GhostNGram.checkLocal c703M c703S 2) c703t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 903703755861) c703tl c703tr (by decide +kernel) c703tl_closed c703tr_closed
noncomputable def c703 : VerifiedNonhalting4 := ⟨c703M,
  GhostNGram.check_neverHalts c703M c703S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c703t_closed)⟩
noncomputable def c704M : Machine 4 := unpackMachine4 18624295297
noncomputable def c704tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f133f4fccff300f1c3303cc00c3c3003333cc
noncomputable def c704tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03f30fc0ffff08c330f0b3c23f0bc33
noncomputable def c704t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15613) c704tl c704tr
noncomputable def c704S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c704t⟩
theorem c704tl_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tl.values = true := by
  decide +kernel
theorem c704tr_closed : every (GhostNGram.checkLocal c704M c704S 1) c704tr.values = true := by
  decide +kernel
theorem c704t_closed : every (GhostNGram.checkLocal c704M c704S 1) c704t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15613) c704tl c704tr (by decide +kernel) c704tl_closed c704tr_closed
noncomputable def c704 : VerifiedNonhalting4 := ⟨c704M,
  GhostNGram.check_neverHalts c704M c704S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c704t_closed)⟩
noncomputable def c705M : Machine 4 := unpackMachine4 18624303297
noncomputable def c705tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd0f300f100c3c3003303f1
noncomputable def c705tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f30cfc3300fc0ff
noncomputable def c705t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c705tl c705tr
noncomputable def c705S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c705t⟩
theorem c705tl_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tl.values = true := by
  decide +kernel
theorem c705tr_closed : every (GhostNGram.checkLocal c705M c705S 1) c705tr.values = true := by
  decide +kernel
theorem c705t_closed : every (GhostNGram.checkLocal c705M c705S 1) c705t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c705tl c705tr (by decide +kernel) c705tl_closed c705tr_closed
noncomputable def c705 : VerifiedNonhalting4 := ⟨c705M,
  GhostNGram.check_neverHalts c705M c705S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c705t_closed)⟩
noncomputable def c706M : Machine 4 := unpackMachine4 18691367297
noncomputable def c706tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x30f130c7c3103c40cc00c000cc0330cc
noncomputable def c706tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc03330cf0cecf08fc20338cce
noncomputable def c706t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c706tl c706tr
noncomputable def c706S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c706t⟩
theorem c706tl_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tl.values = true := by
  decide +kernel
theorem c706tr_closed : every (GhostNGram.checkLocal c706M c706S 1) c706tr.values = true := by
  decide +kernel
theorem c706t_closed : every (GhostNGram.checkLocal c706M c706S 1) c706t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c706tl c706tr (by decide +kernel) c706tl_closed c706tr_closed
noncomputable def c706 : VerifiedNonhalting4 := ⟨c706M,
  GhostNGram.check_neverHalts c706M c706S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c706t_closed)⟩
noncomputable def c707M : Machine 4 := unpackMachine4 18697767297
noncomputable def c707t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30cc03fc03b3c23f08cce00080f1c3c70cc00c00ccf0c43c2
noncomputable def c707S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c707t⟩
theorem c707t_closed : every (GhostNGram.checkLocal c707M c707S 1) c707t.values = true := by
  decide +kernel
noncomputable def c707 : VerifiedNonhalting4 := ⟨c707M,
  GhostNGram.check_neverHalts c707M c707S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c707t_closed)⟩
noncomputable def c708M : Machine 4 := unpackMachine4 18700967297
noncomputable def c708t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcccecf08fc230cc0f1c3c70cc00c00ccf0c43c2
noncomputable def c708S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c708t⟩
theorem c708t_closed : every (GhostNGram.checkLocal c708M c708S 1) c708t.values = true := by
  decide +kernel
noncomputable def c708 : VerifiedNonhalting4 := ⟨c708M,
  GhostNGram.check_neverHalts c708M c708S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c708t_closed)⟩
noncomputable def c709M : Machine 4 := unpackMachine4 18723367297
noncomputable def c709tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xf0bc3103c70f103330cc00c0c0cf030c31
noncomputable def c709tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ff3fb03330cf0fe3f0bfc203f8cfe
noncomputable def c709t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c709tl c709tr
noncomputable def c709S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c709t⟩
theorem c709tl_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tl.values = true := by
  decide +kernel
theorem c709tr_closed : every (GhostNGram.checkLocal c709M c709S 1) c709tr.values = true := by
  decide +kernel
theorem c709t_closed : every (GhostNGram.checkLocal c709M c709S 1) c709t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c709tl c709tr (by decide +kernel) c709tl_closed c709tr_closed
noncomputable def c709 : VerifiedNonhalting4 := ⟨c709M,
  GhostNGram.check_neverHalts c709M c709S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c709t_closed)⟩
noncomputable def c710M : Machine 4 := unpackMachine4 18729767297
noncomputable def c710tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xf008cf1f3c7c3100c303003300f1
noncomputable def c710tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffffe30cc3fef0f8cfef3f8ffe
noncomputable def c710t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c710tl c710tr
noncomputable def c710S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c710t⟩
theorem c710tl_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tl.values = true := by
  decide +kernel
theorem c710tr_closed : every (GhostNGram.checkLocal c710M c710S 1) c710tr.values = true := by
  decide +kernel
theorem c710t_closed : every (GhostNGram.checkLocal c710M c710S 1) c710t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c710tl c710tr (by decide +kernel) c710tl_closed c710tr_closed
noncomputable def c710 : VerifiedNonhalting4 := ⟨c710M,
  GhostNGram.check_neverHalts c710M c710S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c710t_closed)⟩
noncomputable def c711M : Machine 4 := unpackMachine4 18732967297
noncomputable def c711t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3ff0ffcfe30cfc3303c43c200c00ccf0c4cfe
noncomputable def c711S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c711t⟩
theorem c711t_closed : every (GhostNGram.checkLocal c711M c711S 1) c711t.values = true := by
  decide +kernel
noncomputable def c711 : VerifiedNonhalting4 := ⟨c711M,
  GhostNGram.check_neverHalts c711M c711S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c711t_closed)⟩
noncomputable def c712M : Machine 4 := unpackMachine4 18739367297
noncomputable def c712tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x30f10f0bfccf0c40f10f333cc00c00ccc330fcc
noncomputable def c712tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc3fc03f30fc0fff3f8c333f0bfc233fbc33
noncomputable def c712t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 13250) c712tl c712tr
noncomputable def c712S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c712t⟩
theorem c712tl_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tl.values = true := by
  decide +kernel
theorem c712tr_closed : every (GhostNGram.checkLocal c712M c712S 1) c712tr.values = true := by
  decide +kernel
theorem c712t_closed : every (GhostNGram.checkLocal c712M c712S 1) c712t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 13250) c712tl c712tr (by decide +kernel) c712tl_closed c712tr_closed
noncomputable def c712 : VerifiedNonhalting4 := ⟨c712M,
  GhostNGram.check_neverHalts c712M c712S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c712t_closed)⟩
noncomputable def c713M : Machine 4 := unpackMachine4 18745767297
noncomputable def c713tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffefff8cfef3f83fef0c40f100c00cc0f303c2
noncomputable def c713tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0fff0cc03f30fccff
noncomputable def c713t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3123) c713tl c713tr
noncomputable def c713S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c713t⟩
theorem c713tl_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tl.values = true := by
  decide +kernel
theorem c713tr_closed : every (GhostNGram.checkLocal c713M c713S 1) c713tr.values = true := by
  decide +kernel
theorem c713t_closed : every (GhostNGram.checkLocal c713M c713S 1) c713t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3123) c713tl c713tr (by decide +kernel) c713tl_closed c713tr_closed
noncomputable def c713 : VerifiedNonhalting4 := ⟨c713M,
  GhostNGram.check_neverHalts c713M c713S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c713t_closed)⟩
noncomputable def c714M : Machine 4 := unpackMachine4 18748967297
noncomputable def c714t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfffc3ff3ffccff00ffc3ff3fcc3333fbcfe03c40300333c310f0bc33
noncomputable def c714S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c714t⟩
theorem c714t_closed : every (GhostNGram.checkLocal c714M c714S 1) c714t.values = true := by
  decide +kernel
noncomputable def c714 : VerifiedNonhalting4 := ⟨c714M,
  GhostNGram.check_neverHalts c714M c714S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c714t_closed)⟩
noncomputable def c715M : Machine 4 := unpackMachine4 18771367297
noncomputable def c715tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x330c00c33030cc3030c00c03030cc0c000330f3033cc3c030000c0c03003cc3000c
noncomputable def c715tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x3cf1c33c4ccf13c3c700f10c3c40cf1333300cccc333300ccc3c3000cc3033000f1
noncomputable def c715tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3852) c715tll c715tlr
noncomputable def c715trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x303ce3f33803ce3c33b3f0e0c3383ccecc03833c20c03b03c23c00803c230f083f0e
noncomputable def c715trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x30f3fc00fc0f3f0cfccccf300fcc003f303cf0f33003cc3033000cf003303ccc0cf3
noncomputable def c715tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13262) c715trl c715trr
noncomputable def c715t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c715tl c715tr
noncomputable def c715S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 5 3 2 0xf0ccc00), c715t⟩
theorem c715tll_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tll.values = true := by
  decide +kernel
theorem c715tlr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tlr.values = true := by
  decide +kernel
theorem c715tl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3852) c715tll c715tlr (by decide +kernel) c715tll_closed c715tlr_closed
theorem c715trl_closed : every (GhostNGram.checkLocal c715M c715S 2) c715trl.values = true := by
  decide +kernel
theorem c715trr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715trr.values = true := by
  decide +kernel
theorem c715tr_closed : every (GhostNGram.checkLocal c715M c715S 2) c715tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13262) c715trl c715trr (by decide +kernel) c715trl_closed c715trr_closed
theorem c715t_closed : every (GhostNGram.checkLocal c715M c715S 2) c715t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c715tl c715tr (by decide +kernel) c715tl_closed c715tr_closed
noncomputable def c715 : VerifiedNonhalting4 := ⟨c715M,
  GhostNGram.check_neverHalts c715M c715S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c715t_closed)⟩
noncomputable def c716M : Machine 4 := unpackMachine4 18787367297
noncomputable def c716tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3cf1f0080f1c3c4cf1c330ccc00c30300333ccc
noncomputable def c716tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ffffe30cc03f0ffb3fecf08fc2ff08ffe
noncomputable def c716t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c716tl c716tr
noncomputable def c716S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c716t⟩
theorem c716tl_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tl.values = true := by
  decide +kernel
theorem c716tr_closed : every (GhostNGram.checkLocal c716M c716S 1) c716tr.values = true := by
  decide +kernel
theorem c716t_closed : every (GhostNGram.checkLocal c716M c716S 1) c716t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c716tl c716tr (by decide +kernel) c716tl_closed c716tr_closed
noncomputable def c716 : VerifiedNonhalting4 := ⟨c716M,
  GhostNGram.check_neverHalts c716M c716S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c716t_closed)⟩
noncomputable def c717M : Machine 4 := unpackMachine4 18803367297
noncomputable def c717tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3fccc3f30cfccf3f3300cc000c3c030003300fcc
noncomputable def c717tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xfc00bf0f13c00b00f13ff33ffcc003c4f0f1
noncomputable def c717tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 212940) c717tll c717tlr
noncomputable def c717trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xc0ccf3fefcff833fec0f08c3c2f0f0b33fe
noncomputable def c717trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 8 0xf0fff03ff30fff30ff000fcf03f0c3fc03ff
noncomputable def c717tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 258099) c717trl c717trr
noncomputable def c717t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 962) c717tl c717tr
noncomputable def c717S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0xf0c0), (unpackWindows 8 3 2 0xfcfcc3f0cc00), c717t⟩
theorem c717tll_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tll.values = true := by
  decide +kernel
theorem c717tlr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tlr.values = true := by
  decide +kernel
theorem c717tl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 212940) c717tll c717tlr (by decide +kernel) c717tll_closed c717tlr_closed
theorem c717trl_closed : every (GhostNGram.checkLocal c717M c717S 2) c717trl.values = true := by
  decide +kernel
theorem c717trr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717trr.values = true := by
  decide +kernel
theorem c717tr_closed : every (GhostNGram.checkLocal c717M c717S 2) c717tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 258099) c717trl c717trr (by decide +kernel) c717trl_closed c717trr_closed
theorem c717t_closed : every (GhostNGram.checkLocal c717M c717S 2) c717t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 962) c717tl c717tr (by decide +kernel) c717tl_closed c717tr_closed
noncomputable def c717 : VerifiedNonhalting4 := ⟨c717M,
  GhostNGram.check_neverHalts c717M c717S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c717t_closed)⟩
noncomputable def c718M : Machine 4 := unpackMachine4 19008175297
noncomputable def c718t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0f0803330cc0f100c000c03300cd
noncomputable def c718S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c718t⟩
theorem c718t_closed : every (GhostNGram.checkLocal c718M c718S 1) c718t.values = true := by
  decide +kernel
noncomputable def c718 : VerifiedNonhalting4 := ⟨c718M,
  GhostNGram.check_neverHalts c718M c718S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c718t_closed)⟩
noncomputable def c719M : Machine 4 := unpackMachine4 19008183297
noncomputable def c719t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30cc03f03083c200cc0f100340cc00c000c00c40cd
noncomputable def c719S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c719t⟩
theorem c719t_closed : every (GhostNGram.checkLocal c719M c719S 1) c719t.values = true := by
  decide +kernel
noncomputable def c719 : VerifiedNonhalting4 := ⟨c719M,
  GhostNGram.check_neverHalts c719M c719S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c719t_closed)⟩
noncomputable def c720M : Machine 4 := unpackMachine4 19008215297
noncomputable def c720tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0x3cd003c40cf10033400cc000c0033003cc00ccc
noncomputable def c720tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0ffcc003f00cfc3cf300f0830330c3cc33f3
noncomputable def c720t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 4045) c720tl c720tr
noncomputable def c720S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c720t⟩
theorem c720tl_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tl.values = true := by
  decide +kernel
theorem c720tr_closed : every (GhostNGram.checkLocal c720M c720S 2) c720tr.values = true := by
  decide +kernel
theorem c720t_closed : every (GhostNGram.checkLocal c720M c720S 2) c720t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 4045) c720tl c720tr (by decide +kernel) c720tl_closed c720tr_closed
noncomputable def c720 : VerifiedNonhalting4 := ⟨c720M,
  GhostNGram.check_neverHalts c720M c720S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c720t_closed)⟩
noncomputable def c721M : Machine 4 := unpackMachine4 19008223297
noncomputable def c721tll : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xd303433103c43f103303cc00c000c0c30031
noncomputable def c721tlr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc20f083cd3f37fcd0334ccd0c34f0dfc37ccd
noncomputable def c721tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15373) c721tll c721tlr
noncomputable def c721trl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff3ffcccf3f3cc3f33ccff3330cfc330ccc0f3
noncomputable def c721trr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff3cfff3f30ffc3f0cfc0ff
noncomputable def c721tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 63) c721trl c721trr
noncomputable def c721t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 51) c721tl c721tr
noncomputable def c721S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c721t⟩
theorem c721tll_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tll.values = true := by
  decide +kernel
theorem c721tlr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tlr.values = true := by
  decide +kernel
theorem c721tl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15373) c721tll c721tlr (by decide +kernel) c721tll_closed c721tlr_closed
theorem c721trl_closed : every (GhostNGram.checkLocal c721M c721S 1) c721trl.values = true := by
  decide +kernel
theorem c721trr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721trr.values = true := by
  decide +kernel
theorem c721tr_closed : every (GhostNGram.checkLocal c721M c721S 1) c721tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 63) c721trl c721trr (by decide +kernel) c721trl_closed c721trr_closed
theorem c721t_closed : every (GhostNGram.checkLocal c721M c721S 1) c721t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 51) c721tl c721tr (by decide +kernel) c721tl_closed c721tr_closed
noncomputable def c721 : VerifiedNonhalting4 := ⟨c721M,
  GhostNGram.check_neverHalts c721M c721S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c721t_closed)⟩
noncomputable def c722M : Machine 4 := unpackMachine4 19008239297
noncomputable def c722tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfccc3333cccc33ff343c2f0cc3cd3337ccd03c403003303cc0334fcd
noncomputable def c722tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3fff0ffcfff33fff3f03ffcff0cfcc3ff0ffff3f3ccff300fcf3f
noncomputable def c722t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 3315) c722tl c722tr
noncomputable def c722S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 2 2 0xf3c0), (unpackWindows 3 2 2 0xf30), c722t⟩
theorem c722tl_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tl.values = true := by
  decide +kernel
theorem c722tr_closed : every (GhostNGram.checkLocal c722M c722S 1) c722tr.values = true := by
  decide +kernel
theorem c722t_closed : every (GhostNGram.checkLocal c722M c722S 1) c722t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 3315) c722tl c722tr (by decide +kernel) c722tl_closed c722tr_closed
noncomputable def c722 : VerifiedNonhalting4 := ⟨c722M,
  GhostNGram.check_neverHalts c722M c722S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c722t_closed)⟩
noncomputable def c723M : Machine 4 := unpackMachine4 19008295297
noncomputable def c723tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x5da20027356d688009cd5019c00272b4000000328100009cb6665cb88009cd5b5ac04e6d11cbb0139b445dac04e6d1000301396b8000000006000030003714339604e6d10003272d74c
noncomputable def c723tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x176b00098e7b5ac002639cce580098e7b5a20002a9c06701395b772ec002639c067000058f72e20002a9d71a8000483000196ccc08ce58000483b46a000120d7688000aa7
noncomputable def c723t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 414466) c723tl c723tr
noncomputable def c723S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1394e5a00240018000), (unpackWindows 10 3 5 0x2d6b2ed672ed6b45768b971019c672c0030000), c723t⟩
theorem c723tl_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tl.values = true := by
  decide +kernel
theorem c723tr_closed : every (GhostNGram.checkLocal c723M c723S 2) c723tr.values = true := by
  decide +kernel
theorem c723t_closed : every (GhostNGram.checkLocal c723M c723S 2) c723t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 414466) c723tl c723tr (by decide +kernel) c723tl_closed c723tr_closed
noncomputable def c723 : VerifiedNonhalting4 := ⟨c723M,
  GhostNGram.check_neverHalts c723M c723S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c723t_closed)⟩
noncomputable def c724M : Machine 4 := unpackMachine4 19008303297
noncomputable def c724tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffdfff4cfdf3f43fd03c43f100c00cc0f300fd
noncomputable def c724tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xffffffccfff3fc3ff30ffc3f30cfc3300fc0ff
noncomputable def c724t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c724tl c724tr
noncomputable def c724S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c724t⟩
theorem c724tl_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tl.values = true := by
  decide +kernel
theorem c724tr_closed : every (GhostNGram.checkLocal c724M c724S 1) c724tr.values = true := by
  decide +kernel
theorem c724t_closed : every (GhostNGram.checkLocal c724M c724S 1) c724t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c724tl c724tr (by decide +kernel) c724tl_closed c724tr_closed
noncomputable def c724 : VerifiedNonhalting4 := ⟨c724M,
  GhostNGram.check_neverHalts c724M c724S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c724t_closed)⟩
noncomputable def c725M : Machine 4 := unpackMachine4 19008311297
noncomputable def c725t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0f08c3303c403003300fd
noncomputable def c725S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c725t⟩
theorem c725t_closed : every (GhostNGram.checkLocal c725M c725S 1) c725t.values = true := by
  decide +kernel
noncomputable def c725 : VerifiedNonhalting4 := ⟨c725M,
  GhostNGram.check_neverHalts c725M c725S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c725t_closed)⟩
noncomputable def c726M : Machine 4 := unpackMachine4 19008319297
noncomputable def c726tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30cccfdf3f43c203c43f100c00cc0f300fd
noncomputable def c726tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xffffcff0ffcffff0fc0ff0fcc03f30fccff
noncomputable def c726t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15411) c726tl c726tr
noncomputable def c726S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 3 2 2 0xf30), c726t⟩
theorem c726tl_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tl.values = true := by
  decide +kernel
theorem c726tr_closed : every (GhostNGram.checkLocal c726M c726S 1) c726tr.values = true := by
  decide +kernel
theorem c726t_closed : every (GhostNGram.checkLocal c726M c726S 1) c726t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15411) c726tl c726tr (by decide +kernel) c726tl_closed c726tr_closed
noncomputable def c726 : VerifiedNonhalting4 := ⟨c726M,
  GhostNGram.check_neverHalts c726M c726S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c726t_closed)⟩
noncomputable def c727M : Machine 4 := unpackMachine4 19091367297
noncomputable def c727tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xce003c40cf100f0800cc000c0033003cc00ccc
noncomputable def c727tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 9 0xf3f0ffcc003f00cfc3cf303f3830330c3cc33f3
noncomputable def c727t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 974) c727tl c727tr
noncomputable def c727S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c727t⟩
theorem c727tl_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tl.values = true := by
  decide +kernel
theorem c727tr_closed : every (GhostNGram.checkLocal c727M c727S 2) c727tr.values = true := by
  decide +kernel
theorem c727t_closed : every (GhostNGram.checkLocal c727M c727S 2) c727t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 974) c727tl c727tr (by decide +kernel) c727tl_closed c727tr_closed
noncomputable def c727 : VerifiedNonhalting4 := ⟨c727M,
  GhostNGram.check_neverHalts c727M c727S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c727t_closed)⟩
noncomputable def c728M : Machine 4 := unpackMachine4 19094567297
noncomputable def c728t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3000fc03c200338303300cc400f1000c0030c003300cc2
noncomputable def c728S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c728t⟩
theorem c728t_closed : every (GhostNGram.checkLocal c728M c728S 2) c728t.values = true := by
  decide +kernel
noncomputable def c728 : VerifiedNonhalting4 := ⟨c728M,
  GhostNGram.check_neverHalts c728M c728S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c728t_closed)⟩
noncomputable def c729M : Machine 4 := unpackMachine4 19123367297
noncomputable def c729tl : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 14 0x19c00272b9cb98009cd600000194c08000000328100009cb626400065b13025dac04e6d30ce58139b4c72ec04e6d3000301396b8000000006000030003714000c9cb5d12d6b0139b4c
noncomputable def c729tr : GhostNGram.LocalTree 4 := unpackTree4 3 5 4 13 0x176b00099e7b5ac002679cce580099e7b5a60002a9c06701395b772ec002679c067000058f72e60002a9d73a8000483b5a60027358ce58000483b4ea000120d7698000aa7
noncomputable def c729t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 5 1608867945686) c729tl c729tr
noncomputable def c729S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 5 0x1394e5a00240018000), (unpackWindows 10 3 5 0x2d6b2ed672ed6b4d769b973019c672c0030000), c729t⟩
theorem c729tl_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tl.values = true := by
  decide +kernel
theorem c729tr_closed : every (GhostNGram.checkLocal c729M c729S 2) c729tr.values = true := by
  decide +kernel
theorem c729t_closed : every (GhostNGram.checkLocal c729M c729S 2) c729t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 5 1608867945686) c729tl c729tr (by decide +kernel) c729tl_closed c729tr_closed
noncomputable def c729 : VerifiedNonhalting4 := ⟨c729M,
  GhostNGram.check_neverHalts c729M c729S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c729t_closed)⟩
noncomputable def c730M : Machine 4 := unpackMachine4 20480167297
noncomputable def c730t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xff0ffc3f10f0803f03303cc00c00f00fc00f1
noncomputable def c730S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c730t⟩
theorem c730t_closed : every (GhostNGram.checkLocal c730M c730S 1) c730t.values = true := by
  decide +kernel
noncomputable def c730 : VerifiedNonhalting4 := ⟨c730M,
  GhostNGram.check_neverHalts c730M c730S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c730t_closed)⟩
noncomputable def c731M : Machine 4 := unpackMachine4 21760167297
noncomputable def c731t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 5 0x3c200fc03003300f1
noncomputable def c731S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c731t⟩
theorem c731t_closed : every (GhostNGram.checkLocal c731M c731S 1) c731t.values = true := by
  decide +kernel
noncomputable def c731 : VerifiedNonhalting4 := ⟨c731M,
  GhostNGram.check_neverHalts c731M c731S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c731t_closed)⟩
noncomputable def c732M : Machine 4 := unpackMachine4 23168167297
noncomputable def c732t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03083c2000c03100c000c03300f1
noncomputable def c732S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c732t⟩
theorem c732t_closed : every (GhostNGram.checkLocal c732M c732S 1) c732t.values = true := by
  decide +kernel
noncomputable def c732 : VerifiedNonhalting4 := ⟨c732M,
  GhostNGram.check_neverHalts c732M c732S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c732t_closed)⟩
noncomputable def c733M : Machine 4 := unpackMachine4 23232167297
noncomputable def c733t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03083c2000c0f100c000c0330002
noncomputable def c733S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c733t⟩
theorem c733t_closed : every (GhostNGram.checkLocal c733M c733S 1) c733t.values = true := by
  decide +kernel
noncomputable def c733 : VerifiedNonhalting4 := ⟨c733M,
  GhostNGram.check_neverHalts c733M c733S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c733t_closed)⟩
noncomputable def c734M : Machine 4 := unpackMachine4 23744215297
noncomputable def c734tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0xf1003300ccc0cc33300c00c33330c000303330cccc33030000c0303000cc0300c
noncomputable def c734tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 15 0x33f333cc003f303ccc033003cc0cf300f0800c2033080ccd00334c0cd333340033
noncomputable def c734t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c734tl c734tr
noncomputable def c734S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c734t⟩
theorem c734tl_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tl.values = true := by
  decide +kernel
theorem c734tr_closed : every (GhostNGram.checkLocal c734M c734S 2) c734tr.values = true := by
  decide +kernel
theorem c734t_closed : every (GhostNGram.checkLocal c734M c734S 2) c734t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c734tl c734tr (by decide +kernel) c734tl_closed c734tr_closed
noncomputable def c734 : VerifiedNonhalting4 := ⟨c734M,
  GhostNGram.check_neverHalts c734M c734S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c734t_closed)⟩
noncomputable def c735M : Machine 4 := unpackMachine4 23744231297
noncomputable def c735tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40cc0f303f000c0c3003c000c
noncomputable def c735tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3c203343020308033
noncomputable def c735t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c735tl c735tr
noncomputable def c735S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c735t⟩
theorem c735tl_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tl.values = true := by
  decide +kernel
theorem c735tr_closed : every (GhostNGram.checkLocal c735M c735S 1) c735tr.values = true := by
  decide +kernel
theorem c735t_closed : every (GhostNGram.checkLocal c735M c735S 1) c735t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c735tl c735tr (by decide +kernel) c735tl_closed c735tr_closed
noncomputable def c735 : VerifiedNonhalting4 := ⟨c735M,
  GhostNGram.check_neverHalts c735M c735S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c735t_closed)⟩
noncomputable def c736M : Machine 4 := unpackMachine4 23744239297
noncomputable def c736tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c40cc0f30ff000c0c3033c000c
noncomputable def c736tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc0330f340c20f08333
noncomputable def c736t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 205) c736tl c736tr
noncomputable def c736S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c736t⟩
theorem c736tl_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tl.values = true := by
  decide +kernel
theorem c736tr_closed : every (GhostNGram.checkLocal c736M c736S 1) c736tr.values = true := by
  decide +kernel
theorem c736t_closed : every (GhostNGram.checkLocal c736M c736S 1) c736t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 205) c736tl c736tr (by decide +kernel) c736tl_closed c736tr_closed
noncomputable def c736 : VerifiedNonhalting4 := ⟨c736M,
  GhostNGram.check_neverHalts c736M c736S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c736t_closed)⟩
noncomputable def c737M : Machine 4 := unpackMachine4 23744295297
noncomputable def c737t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff0f080fd030803303c40cc0f303f000c0c3000303f1
noncomputable def c737S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c737t⟩
theorem c737t_closed : every (GhostNGram.checkLocal c737M c737S 1) c737t.values = true := by
  decide +kernel
noncomputable def c737 : VerifiedNonhalting4 := ⟨c737M,
  GhostNGram.check_neverHalts c737M c737S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c737t_closed)⟩
noncomputable def c738M : Machine 4 := unpackMachine4 23744303297
noncomputable def c738t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00cc0c20f0803f0fc43cc03c400c00c0c3003300fd
noncomputable def c738S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c738t⟩
theorem c738t_closed : every (GhostNGram.checkLocal c738M c738S 1) c738t.values = true := by
  decide +kernel
noncomputable def c738 : VerifiedNonhalting4 := ⟨c738M,
  GhostNGram.check_neverHalts c738M c738S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c738t_closed)⟩
noncomputable def c739M : Machine 4 := unpackMachine4 23744311297
noncomputable def c739t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0c20f0803303300f100c0c3000300fd
noncomputable def c739S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c739t⟩
theorem c739t_closed : every (GhostNGram.checkLocal c739M c739S 1) c739t.values = true := by
  decide +kernel
noncomputable def c739 : VerifiedNonhalting4 := ⟨c739M,
  GhostNGram.check_neverHalts c739M c739S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c739t_closed)⟩
noncomputable def c740M : Machine 4 := unpackMachine4 23744319297
noncomputable def c740tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30fd030b0f1f3300f103f40ccc33000c00c0c30c030ccc
noncomputable def c740tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x3fc0fcff30fcf3f3ffccfc2ff083c2330bcc2cf08033
noncomputable def c740t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c740tl c740tr
noncomputable def c740S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 4 2 2 0xf3c0), c740t⟩
theorem c740tl_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tl.values = true := by
  decide +kernel
theorem c740tr_closed : every (GhostNGram.checkLocal c740M c740S 1) c740tr.values = true := by
  decide +kernel
theorem c740t_closed : every (GhostNGram.checkLocal c740M c740S 1) c740t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c740tl c740tr (by decide +kernel) c740tl_closed c740tr_closed
noncomputable def c740 : VerifiedNonhalting4 := ⟨c740M,
  GhostNGram.check_neverHalts c740M c740S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c740t_closed)⟩
noncomputable def c741M : Machine 4 := unpackMachine4 23811367297
noncomputable def c741t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c2033803330c40f100c000c03300c2
noncomputable def c741S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c741t⟩
theorem c741t_closed : every (GhostNGram.checkLocal c741M c741S 1) c741t.values = true := by
  decide +kernel
noncomputable def c741 : VerifiedNonhalting4 := ⟨c741M,
  GhostNGram.check_neverHalts c741M c741S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c741t_closed)⟩
noncomputable def c742M : Machine 4 := unpackMachine4 23817767297
noncomputable def c742t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0xcc03f0f0800e03380f100080cc00c000c30c40c2
noncomputable def c742S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c742t⟩
theorem c742t_closed : every (GhostNGram.checkLocal c742M c742S 1) c742t.values = true := by
  decide +kernel
noncomputable def c742 : VerifiedNonhalting4 := ⟨c742M,
  GhostNGram.check_neverHalts c742M c742S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c742t_closed)⟩
noncomputable def c743M : Machine 4 := unpackMachine4 23820967297
noncomputable def c743t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c2033803330c40f100c000c03300c2
noncomputable def c743S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c743t⟩
theorem c743t_closed : every (GhostNGram.checkLocal c743M c743S 1) c743t.values = true := by
  decide +kernel
noncomputable def c743 : VerifiedNonhalting4 := ⟨c743M,
  GhostNGram.check_neverHalts c743M c743S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c743t_closed)⟩
noncomputable def c744M : Machine 4 := unpackMachine4 23833767297
noncomputable def c744tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c43cc30c400c00c00f00fc00cc
noncomputable def c744tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc0ce0c080c20f08033
noncomputable def c744t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c744tl c744tr
noncomputable def c744S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c744t⟩
theorem c744tl_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tl.values = true := by
  decide +kernel
theorem c744tr_closed : every (GhostNGram.checkLocal c744M c744S 1) c744tr.values = true := by
  decide +kernel
theorem c744t_closed : every (GhostNGram.checkLocal c744M c744S 1) c744t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c744tl c744tr (by decide +kernel) c744tl_closed c744tr_closed
noncomputable def c744 : VerifiedNonhalting4 := ⟨c744M,
  GhostNGram.check_neverHalts c744M c744S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c744t_closed)⟩
noncomputable def c745M : Machine 4 := unpackMachine4 23836967297
noncomputable def c745tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3fc40f133c43cc00c000c0330c31
noncomputable def c745tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc0330f080ce0f38333
noncomputable def c745t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c745tl c745tr
noncomputable def c745S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c745t⟩
theorem c745tl_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tl.values = true := by
  decide +kernel
theorem c745tr_closed : every (GhostNGram.checkLocal c745M c745S 1) c745tr.values = true := by
  decide +kernel
theorem c745t_closed : every (GhostNGram.checkLocal c745M c745S 1) c745t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c745tl c745tr (by decide +kernel) c745tl_closed c745tr_closed
noncomputable def c745 : VerifiedNonhalting4 := ⟨c745M,
  GhostNGram.check_neverHalts c745M c745S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c745t_closed)⟩
noncomputable def c746M : Machine 4 := unpackMachine4 23843367297
noncomputable def c746tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0xc230c40f1c3c40cc00c000c30330cc
noncomputable def c746tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc033c0cc0fe0f0b3c23f0b0fe
noncomputable def c746t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 12482) c746tl c746tr
noncomputable def c746S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c746t⟩
theorem c746tl_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tl.values = true := by
  decide +kernel
theorem c746tr_closed : every (GhostNGram.checkLocal c746M c746S 1) c746tr.values = true := by
  decide +kernel
theorem c746t_closed : every (GhostNGram.checkLocal c746M c746S 1) c746t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 12482) c746tl c746tr (by decide +kernel) c746tl_closed c746tr_closed
noncomputable def c746 : VerifiedNonhalting4 := ⟨c746M,
  GhostNGram.check_neverHalts c746M c746S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c746t_closed)⟩
noncomputable def c747M : Machine 4 := unpackMachine4 23849767297
noncomputable def c747tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x308cf1f3c7c020330c3100c303000300f1
noncomputable def c747tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfcffefff803333fbcfe30fbc3e03f83fe
noncomputable def c747t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 962) c747tl c747tr
noncomputable def c747S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c747t⟩
theorem c747tl_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tl.values = true := by
  decide +kernel
theorem c747tr_closed : every (GhostNGram.checkLocal c747M c747S 1) c747tr.values = true := by
  decide +kernel
theorem c747t_closed : every (GhostNGram.checkLocal c747M c747S 1) c747t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 962) c747tl c747tr (by decide +kernel) c747tl_closed c747tr_closed
noncomputable def c747 : VerifiedNonhalting4 := ⟨c747M,
  GhostNGram.check_neverHalts c747M c747S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c747t_closed)⟩
noncomputable def c748M : Machine 4 := unpackMachine4 23852967297
noncomputable def c748t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0x3f30fc3c203f803330c40f100c000c03300c2
noncomputable def c748S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c748t⟩
theorem c748t_closed : every (GhostNGram.checkLocal c748M c748S 1) c748t.values = true := by
  decide +kernel
noncomputable def c748 : VerifiedNonhalting4 := ⟨c748M,
  GhostNGram.check_neverHalts c748M c748S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c748t_closed)⟩
noncomputable def c749M : Machine 4 := unpackMachine4 23859367297
noncomputable def c749t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 15 0x3ff00fc0ff03f80c20f0803303c43cc30c400c00c03f003303f1
noncomputable def c749S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c749t⟩
theorem c749t_closed : every (GhostNGram.checkLocal c749M c749S 1) c749t.values = true := by
  decide +kernel
noncomputable def c749 : VerifiedNonhalting4 := ⟨c749M,
  GhostNGram.check_neverHalts c749M c749S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c749t_closed)⟩
noncomputable def c750M : Machine 4 := unpackMachine4 23862567297
noncomputable def c750t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x3fc3ff00cc3c203f803f0fc4c3103c40cc00c000c0f300c2
noncomputable def c750S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c750t⟩
theorem c750t_closed : every (GhostNGram.checkLocal c750M c750S 1) c750t.values = true := by
  decide +kernel
noncomputable def c750 : VerifiedNonhalting4 := ⟨c750M,
  GhostNGram.check_neverHalts c750M c750S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c750t_closed)⟩
noncomputable def c751M : Machine 4 := unpackMachine4 23865767297
noncomputable def c751t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc3c203f803330c40f100c000c03300c2
noncomputable def c751S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c751t⟩
theorem c751t_closed : every (GhostNGram.checkLocal c751M c751S 1) c751t.values = true := by
  decide +kernel
noncomputable def c751 : VerifiedNonhalting4 := ⟨c751M,
  GhostNGram.check_neverHalts c751M c751S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c751t_closed)⟩
noncomputable def c752M : Machine 4 := unpackMachine4 23891367297
noncomputable def c752tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xf0cc3c30030c030330c0cc0c30cf30000300f30000c0c030c3cc3000c
noncomputable def c752tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333c43cf10c3c40cf1c33c4cccc003c40cccc0330c0ccc333300f1
noncomputable def c752tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 204) c752tll c752tlr
noncomputable def c752trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xc0383f0ec0f08c3c20cf0b0cc233308c0c20030b00c20330803c2
noncomputable def c752trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3cff0f3f00fcc003fc00fc0f33003cf03ce0f33803ce000cc0cf3
noncomputable def c752tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12494) c752trl c752trr
noncomputable def c752t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c752tl c752tr
noncomputable def c752S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c752t⟩
theorem c752tll_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tll.values = true := by
  decide +kernel
theorem c752tlr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tlr.values = true := by
  decide +kernel
theorem c752tl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 204) c752tll c752tlr (by decide +kernel) c752tll_closed c752tlr_closed
theorem c752trl_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trl.values = true := by
  decide +kernel
theorem c752trr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752trr.values = true := by
  decide +kernel
theorem c752tr_closed : every (GhostNGram.checkLocal c752M c752S 2) c752tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12494) c752trl c752trr (by decide +kernel) c752trl_closed c752trr_closed
theorem c752t_closed : every (GhostNGram.checkLocal c752M c752S 2) c752t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c752tl c752tr (by decide +kernel) c752tl_closed c752tr_closed
noncomputable def c752 : VerifiedNonhalting4 := ⟨c752M,
  GhostNGram.check_neverHalts c752M c752S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c752t_closed)⟩
noncomputable def c753M : Machine 4 := unpackMachine4 23907367297
noncomputable def c753tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xcf13008ccc03c70f1c0300cc00c303000330cc
noncomputable def c753tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xc0ff3fe00cc03fcf08fc2c308cc20f083fe
noncomputable def c753t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 194) c753tl c753tr
noncomputable def c753S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c753t⟩
theorem c753tl_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tl.values = true := by
  decide +kernel
theorem c753tr_closed : every (GhostNGram.checkLocal c753M c753S 1) c753tr.values = true := by
  decide +kernel
theorem c753t_closed : every (GhostNGram.checkLocal c753M c753S 1) c753t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 194) c753tl c753tr (by decide +kernel) c753tl_closed c753tr_closed
noncomputable def c753 : VerifiedNonhalting4 := ⟨c753M,
  GhostNGram.check_neverHalts c753M c753S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c753t_closed)⟩
noncomputable def c754M : Machine 4 := unpackMachine4 23923367297
noncomputable def c754tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x33c43cc03c400c00c30300fc00cc
noncomputable def c754tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xffc03f03fc3fe30080c20f08033
noncomputable def c754t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 1009) c754tl c754tr
noncomputable def c754S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c754t⟩
theorem c754tl_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tl.values = true := by
  decide +kernel
theorem c754tr_closed : every (GhostNGram.checkLocal c754M c754S 1) c754tr.values = true := by
  decide +kernel
theorem c754t_closed : every (GhostNGram.checkLocal c754M c754S 1) c754t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 1009) c754tl c754tr (by decide +kernel) c754tl_closed c754tr_closed
noncomputable def c754 : VerifiedNonhalting4 := ⟨c754M,
  GhostNGram.check_neverHalts c754M c754S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c754t_closed)⟩
noncomputable def c755M : Machine 4 := unpackMachine4 23926567297
noncomputable def c755t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc3fe03083c200cc3f103c4cf10330030c0c000c0f30c02
noncomputable def c755S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 2 2 2 0x30), c755t⟩
theorem c755t_closed : every (GhostNGram.checkLocal c755M c755S 1) c755t.values = true := by
  decide +kernel
noncomputable def c755 : VerifiedNonhalting4 := ⟨c755M,
  GhostNGram.check_neverHalts c755M c755S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c755t_closed)⟩
noncomputable def c756M : Machine 4 := unpackMachine4 23936167297
noncomputable def c756t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc03330cfc3303c40c200c000c03303c2
noncomputable def c756S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c756t⟩
theorem c756t_closed : every (GhostNGram.checkLocal c756M c756S 1) c756t.values = true := by
  decide +kernel
noncomputable def c756 : VerifiedNonhalting4 := ⟨c756M,
  GhostNGram.check_neverHalts c756M c756S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c756t_closed)⟩
noncomputable def c757M : Machine 4 := unpackMachine4 24448191297
noncomputable def c757t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0xfc3c2030c00d00c00cc03c4002
noncomputable def c757S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c757t⟩
theorem c757t_closed : every (GhostNGram.checkLocal c757M c757S 1) c757t.values = true := by
  decide +kernel
noncomputable def c757 : VerifiedNonhalting4 := ⟨c757M,
  GhostNGram.check_neverHalts c757M c757S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c757t_closed)⟩
noncomputable def c758M : Machine 4 := unpackMachine4 24518567297
noncomputable def c758t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 12 0x30c03f0f0800e000c0f100080cc00c000c00c40c2
noncomputable def c758S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c758t⟩
theorem c758t_closed : every (GhostNGram.checkLocal c758M c758S 1) c758t.values = true := by
  decide +kernel
noncomputable def c758 : VerifiedNonhalting4 := ⟨c758M,
  GhostNGram.check_neverHalts c758M c758S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c758t_closed)⟩
noncomputable def c759M : Machine 4 := unpackMachine4 25024215297
noncomputable def c759tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x333000f10cc33330c0033333300c0300330000c330300ccc3300c
noncomputable def c759tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3f00cfcc0f3033ccccf300f08c033303340ccd3333400f3
noncomputable def c759t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3313) c759tl c759tr
noncomputable def c759S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xcc3300), (unpackWindows 4 3 2 0xcc3300), c759t⟩
theorem c759tl_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tl.values = true := by
  decide +kernel
theorem c759tr_closed : every (GhostNGram.checkLocal c759M c759S 2) c759tr.values = true := by
  decide +kernel
theorem c759t_closed : every (GhostNGram.checkLocal c759M c759S 2) c759t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3313) c759tl c759tr (by decide +kernel) c759tl_closed c759tr_closed
noncomputable def c759 : VerifiedNonhalting4 := ⟨c759M,
  GhostNGram.check_neverHalts c759M c759S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c759t_closed)⟩
noncomputable def c760M : Machine 4 := unpackMachine4 25024295297
noncomputable def c760tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0xfc33003cc0c333f00c00330f0cc0c033f3f003fc033f0000c330303cfc0f00c
noncomputable def c760tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0x3ffd3fff7c0fd03fc4c0fd03ff4ffccfff300fcc3cf33f3cc0ff3000f1
noncomputable def c760tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 13260) c760tll c760tlr
noncomputable def c760trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 14 0x3fcc3ff33cfcc03f30cfcff3f33c3cc00f30c3ccc03300f080fc2f00cff0f3
noncomputable def c760trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xcffff3fffc3ff00ffcc3ff03ffc00ff303fcc03ffffcc003ff00ffc0ff
noncomputable def c760tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 65523) c760trl c760trr
noncomputable def c760t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 262141) c760tl c760tr
noncomputable def c760S : GhostNGram.Certificate 4 := ⟨(unpackWindows 4 3 2 0xfcf0c0), (unpackWindows 6 3 2 0xfcf0fc300), c760t⟩
theorem c760tll_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tll.values = true := by
  decide +kernel
theorem c760tlr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tlr.values = true := by
  decide +kernel
theorem c760tl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 13260) c760tll c760tlr (by decide +kernel) c760tll_closed c760tlr_closed
theorem c760trl_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trl.values = true := by
  decide +kernel
theorem c760trr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760trr.values = true := by
  decide +kernel
theorem c760tr_closed : every (GhostNGram.checkLocal c760M c760S 2) c760tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 65523) c760trl c760trr (by decide +kernel) c760trl_closed c760trr_closed
theorem c760t_closed : every (GhostNGram.checkLocal c760M c760S 2) c760t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 262141) c760tl c760tr (by decide +kernel) c760tl_closed c760tr_closed
noncomputable def c760 : VerifiedNonhalting4 := ⟨c760M,
  GhostNGram.check_neverHalts c760M c760S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c760t_closed)⟩
noncomputable def c761M : Machine 4 := unpackMachine4 25024311297
noncomputable def c761t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xfc0f3c3ccfc20f0b3c2c0cc0fd03c70f1033003030c0c0cc3330fd
noncomputable def c761S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c761t⟩
theorem c761t_closed : every (GhostNGram.checkLocal c761M c761S 1) c761t.values = true := by
  decide +kernel
noncomputable def c761 : VerifiedNonhalting4 := ⟨c761M,
  GhostNGram.check_neverHalts c761M c761S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c761t_closed)⟩
noncomputable def c762M : Machine 4 := unpackMachine4 25088191297
noncomputable def c762t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0x30f300fcfc20f0b3c203cf0f130370cc00c00cc03c7002
noncomputable def c762S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0x3c0), c762t⟩
theorem c762t_closed : every (GhostNGram.checkLocal c762M c762S 1) c762t.values = true := by
  decide +kernel
noncomputable def c762 : VerifiedNonhalting4 := ⟨c762M,
  GhostNGram.check_neverHalts c762M c762S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c762t_closed)⟩
noncomputable def c763M : Machine 4 := unpackMachine4 25088239297
noncomputable def c763t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0f080f303c40300330c0d
noncomputable def c763S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c763t⟩
theorem c763t_closed : every (GhostNGram.checkLocal c763M c763S 1) c763t.values = true := by
  decide +kernel
noncomputable def c763 : VerifiedNonhalting4 := ⟨c763M,
  GhostNGram.check_neverHalts c763M c763S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c763t_closed)⟩
noncomputable def c764M : Machine 4 := unpackMachine4 25088295297
noncomputable def c764t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f0f080f303c40300330c3d
noncomputable def c764S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c764t⟩
theorem c764t_closed : every (GhostNGram.checkLocal c764M c764S 1) c764t.values = true := by
  decide +kernel
noncomputable def c764 : VerifiedNonhalting4 := ⟨c764M,
  GhostNGram.check_neverHalts c764M c764S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c764t_closed)⟩
noncomputable def c765M : Machine 4 := unpackMachine4 25088303297
noncomputable def c765t : GhostNGram.LocalTree 4 := unpackTree4 2 2 5 16 0xffc03f03fc0f33ff43c20fcccfd30f40fd03c403003303cc0fc43fd
noncomputable def c765S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c765t⟩
theorem c765t_closed : every (GhostNGram.checkLocal c765M c765S 1) c765t.values = true := by
  decide +kernel
noncomputable def c765 : VerifiedNonhalting4 := ⟨c765M,
  GhostNGram.check_neverHalts c765M c765S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c765t_closed)⟩
noncomputable def c766M : Machine 4 := unpackMachine4 25088319297
noncomputable def c766t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 13 0xff0ffc3f30f080f300fcc3d33f43cc00c00cc03c4ffd
noncomputable def c766S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 2 2 0xf30), (unpackWindows 1 2 2 0x0), c766t⟩
theorem c766t_closed : every (GhostNGram.checkLocal c766M c766S 1) c766t.values = true := by
  decide +kernel
noncomputable def c766 : VerifiedNonhalting4 := ⟨c766M,
  GhostNGram.check_neverHalts c766M c766S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c766t_closed)⟩
noncomputable def c767M : Machine 4 := unpackMachine4 25171367297
noncomputable def c767tll : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0x3303000cc300300c0cc3030cf30000300f30000c0c030c3cc3000c
noncomputable def c767tlr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xccf10f3c430f1033c70cf13333000f1303300cccc333300f1
noncomputable def c767tl : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 196812) c767tll c767tlr
noncomputable def c767trl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 12 0xcf0033cfc3803cec0f38300ecc038c3c200f0b03c20cf083f0e
noncomputable def c767trr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0xf3fc3cfcccf3000ff003f303cc0cf3c3ccc00f3c03cf0cf3
noncomputable def c767tr : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 3891) c767trl c767trr
noncomputable def c767t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 12290) c767tl c767tr
noncomputable def c767S : GhostNGram.Certificate 4 := ⟨(unpackWindows 5 3 2 0xfcc3f00), (unpackWindows 4 3 2 0xccc00), c767t⟩
theorem c767tll_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tll.values = true := by
  decide +kernel
theorem c767tlr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tlr.values = true := by
  decide +kernel
theorem c767tl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tl.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 196812) c767tll c767tlr (by decide +kernel) c767tll_closed c767tlr_closed
theorem c767trl_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trl.values = true := by
  decide +kernel
theorem c767trr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767trr.values = true := by
  decide +kernel
theorem c767tr_closed : every (GhostNGram.checkLocal c767M c767S 2) c767tr.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 3891) c767trl c767trr (by decide +kernel) c767trl_closed c767trr_closed
theorem c767t_closed : every (GhostNGram.checkLocal c767M c767S 2) c767t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 12290) c767tl c767tr (by decide +kernel) c767tl_closed c767tr_closed
noncomputable def c767 : VerifiedNonhalting4 := ⟨c767M,
  GhostNGram.check_neverHalts c767M c767S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c767t_closed)⟩
noncomputable def c768M : Machine 4 := unpackMachine4 25203367297
noncomputable def c768t : GhostNGram.LocalTree 4 := unpackTree4 2 2 3 7 0x3f30f80f303c403003303c2
noncomputable def c768S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c768t⟩
theorem c768t_closed : every (GhostNGram.checkLocal c768M c768S 1) c768t.values = true := by
  decide +kernel
noncomputable def c768 : VerifiedNonhalting4 := ⟨c768M,
  GhostNGram.check_neverHalts c768M c768S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c768t_closed)⟩
noncomputable def c769M : Machine 4 := unpackMachine4 2816167397
noncomputable def c769t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc3003c3c2000c30300c40f100c000c03300c2
noncomputable def c769S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c769t⟩
theorem c769t_closed : every (GhostNGram.checkLocal c769M c769S 1) c769t.values = true := by
  decide +kernel
noncomputable def c769 : VerifiedNonhalting4 := ⟨c769M,
  GhostNGram.check_neverHalts c769M c769S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c769t_closed)⟩
noncomputable def c770M : Machine 4 := unpackMachine4 4096167397
noncomputable def c770t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 8 0x3c303030c00200c00cc03c43c2
noncomputable def c770S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c770t⟩
theorem c770t_closed : every (GhostNGram.checkLocal c770M c770S 1) c770t.values = true := by
  decide +kernel
noncomputable def c770 : VerifiedNonhalting4 := ⟨c770M,
  GhostNGram.check_neverHalts c770M c770S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c770t_closed)⟩
noncomputable def c771M : Machine 4 := unpackMachine4 15619367397
noncomputable def c771t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc0ce000c30330c40f100c000c03303c2
noncomputable def c771S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c771t⟩
theorem c771t_closed : every (GhostNGram.checkLocal c771M c771S 1) c771t.values = true := by
  decide +kernel
noncomputable def c771 : VerifiedNonhalting4 := ⟨c771M,
  GhostNGram.check_neverHalts c771M c771S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c771t_closed)⟩
noncomputable def c772M : Machine 4 := unpackMachine4 15625767397
noncomputable def c772t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 11 0xc300fc00e033830303c400200c00cc30c43c2
noncomputable def c772S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c772t⟩
theorem c772t_closed : every (GhostNGram.checkLocal c772M c772S 1) c772t.values = true := by
  decide +kernel
noncomputable def c772 : VerifiedNonhalting4 := ⟨c772M,
  GhostNGram.check_neverHalts c772M c772S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c772t_closed)⟩
noncomputable def c773M : Machine 4 := unpackMachine4 15628967397
noncomputable def c773t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030c0f100c00cc30c43c2
noncomputable def c773S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c773t⟩
theorem c773t_closed : every (GhostNGram.checkLocal c773M c773S 1) c773t.values = true := by
  decide +kernel
noncomputable def c773 : VerifiedNonhalting4 := ⟨c773M,
  GhostNGram.check_neverHalts c773M c773S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c773t_closed)⟩
noncomputable def c774M : Machine 4 := unpackMachine4 15635367397
noncomputable def c774tl : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 11 0x3cf10cfc400f10c3c40cf1003300ccc000c0033003cc03031
noncomputable def c774tr : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 10 0x3cfc0cc3000fc033f03f38030300f0800ce00f3800c3
noncomputable def c774t : GhostNGram.LocalTree 4 := .node (unpackLocal4 3 2 16369) c774tl c774tr
noncomputable def c774S : GhostNGram.Certificate 4 := ⟨(unpackWindows 7 3 2 0x3f3f30fc300), (unpackWindows 1 3 2 0x0), c774t⟩
theorem c774tl_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tl.values = true := by
  decide +kernel
theorem c774tr_closed : every (GhostNGram.checkLocal c774M c774S 2) c774tr.values = true := by
  decide +kernel
theorem c774t_closed : every (GhostNGram.checkLocal c774M c774S 2) c774t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 3 2 16369) c774tl c774tr (by decide +kernel) c774tl_closed c774tr_closed
noncomputable def c774 : VerifiedNonhalting4 := ⟨c774M,
  GhostNGram.check_neverHalts c774M c774S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c774t_closed)⟩
noncomputable def c775M : Machine 4 := unpackMachine4 15638567397
noncomputable def c775t : GhostNGram.LocalTree 4 := unpackTree4 3 2 4 13 0xc3000fc0c0300f0800ce00c0c0331003c400cc000c0030c0c0c40cc2
noncomputable def c775S : GhostNGram.Certificate 4 := ⟨(unpackWindows 3 3 2 0x3300), (unpackWindows 1 3 2 0x0), c775t⟩
theorem c775t_closed : every (GhostNGram.checkLocal c775M c775S 2) c775t.values = true := by
  decide +kernel
noncomputable def c775 : VerifiedNonhalting4 := ⟨c775M,
  GhostNGram.check_neverHalts c775M c775S 2
    (ghost_check_of_parts _ _ _ (by decide +kernel) c775t_closed)⟩
noncomputable def c776M : Machine 4 := unpackMachine4 15644967397
noncomputable def c776t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f0338303030c0f100c00cc30c43c2
noncomputable def c776S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c776t⟩
theorem c776t_closed : every (GhostNGram.checkLocal c776M c776S 1) c776t.values = true := by
  decide +kernel
noncomputable def c776 : VerifiedNonhalting4 := ⟨c776M,
  GhostNGram.check_neverHalts c776M c776S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c776t_closed)⟩
noncomputable def c777M : Machine 4 := unpackMachine4 15651367397
noncomputable def c777t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0xfc0fe0c0c0c330c40f100c0c0c03303c2
noncomputable def c777S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c777t⟩
theorem c777t_closed : every (GhostNGram.checkLocal c777M c777S 1) c777t.values = true := by
  decide +kernel
noncomputable def c777 : VerifiedNonhalting4 := ⟨c777M,
  GhostNGram.check_neverHalts c777M c777S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c777t_closed)⟩
noncomputable def c778M : Machine 4 := unpackMachine4 15657767397
noncomputable def c778tl : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 10 0x30fbcf1f0083c230c40f100c30300330cf1
noncomputable def c778tr : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3ffff8303030c3fe03f8cfef3f8ffe
noncomputable def c778t : GhostNGram.LocalTree 4 := .node (unpackLocal4 2 2 15422) c778tl c778tr
noncomputable def c778S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c778t⟩
theorem c778tl_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tl.values = true := by
  decide +kernel
theorem c778tr_closed : every (GhostNGram.checkLocal c778M c778S 1) c778tr.values = true := by
  decide +kernel
theorem c778t_closed : every (GhostNGram.checkLocal c778M c778S 1) c778t.values = true := by
  exact ghost_closed_node _ (unpackLocal4 2 2 15422) c778tl c778tr (by decide +kernel) c778tl_closed c778tr_closed
noncomputable def c778 : VerifiedNonhalting4 := ⟨c778M,
  GhostNGram.check_neverHalts c778M c778S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c778t_closed)⟩
noncomputable def c779M : Machine 4 := unpackMachine4 15660967397
noncomputable def c779t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 14 0x30ffc3f030fcfe0c0c03f03f80f10f08c3100c00ccf0c4cfe
noncomputable def c779S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 3 2 2 0xf30), c779t⟩
theorem c779t_closed : every (GhostNGram.checkLocal c779M c779S 1) c779t.values = true := by
  decide +kernel
noncomputable def c779 : VerifiedNonhalting4 := ⟨c779M,
  GhostNGram.check_neverHalts c779M c779S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c779t_closed)⟩
noncomputable def c780M : Machine 4 := unpackMachine4 15673767397
noncomputable def c780t : GhostNGram.LocalTree 4 := unpackTree4 2 2 4 9 0x3f03f8303030c0f100c00cc30c43c2
noncomputable def c780S : GhostNGram.Certificate 4 := ⟨(unpackWindows 2 2 2 0x30), (unpackWindows 1 2 2 0x0), c780t⟩
theorem c780t_closed : every (GhostNGram.checkLocal c780M c780S 1) c780t.values = true := by
  decide +kernel
noncomputable def c780 : VerifiedNonhalting4 := ⟨c780M,
  GhostNGram.check_neverHalts c780M c780S 1
    (ghost_check_of_parts _ _ _ (by decide +kernel) c780t_closed)⟩
end SchneewolfMath.BusyBeaver.BB4.Part185
